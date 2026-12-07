module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Sudhakara, Ashutosh Nayyar, "Optimal
   Symmetric Strategies in Multi-Agent Systems with Decentralized Information",
   arXiv:2307.07150 (v1), https://arxiv.org/abs/2307.07150. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid

/-!
# Problem Formulation, Information Structures, and Symmetric Strategy Existence

This module formalizes under standard Lean axioms the two-agent decentralized stochastic team
formulation, cumulative history prefixes, behavioral and coordinator strategies, step-by-step
probability mass function rollouts, finite-horizon expected costs, specific information structures,
existence of optimal symmetric strategies on finite spaces, and the separation between randomized
and deterministic symmetric strategies.

## Main declarations

- `Papers.arxiv_2307_07150.HistoryPrefix`, `Papers.arxiv_2307_07150.prefixTo`,
  `Papers.arxiv_2307_07150.currentShared`, `Papers.arxiv_2307_07150.LocalHistory`,
  `Papers.arxiv_2307_07150.currentLocal`, `Papers.arxiv_2307_07150.PrefixTuple`:
  `ℕ`-indexed cumulative history prefixes, local state histories, and prescription history tuples.
- `Papers.arxiv_2307_07150.DecentralizedTeam`,
  `Papers.arxiv_2307_07150.DecentralizedTeam.initStatePMF`,
  `Papers.arxiv_2307_07150.DecentralizedTeam.distPMF`,
  `Papers.arxiv_2307_07150.DecentralizedTeam.nextJointState`: two-agent stochastic team dynamics.
- `Papers.arxiv_2307_07150.InfoStructure`, `Papers.arxiv_2307_07150.Comm`,
  `Papers.arxiv_2307_07150.AgentStrategy`, `Papers.arxiv_2307_07150.IsDeterministicStrategy`,
  `Papers.arxiv_2307_07150.deterministicStrategy`, `Papers.arxiv_2307_07150.Prescription`,
  `Papers.arxiv_2307_07150.PrescHistory`, `Papers.arxiv_2307_07150.CoordStrategy`:
  decentralized information structures, behavioral strategies, and coordinator strategies.
- `Papers.arxiv_2307_07150.rollout`, `Papers.arxiv_2307_07150.stageFullPMF`,
  `Papers.arxiv_2307_07150.stageStateActionPMF`, `Papers.arxiv_2307_07150.coordRollout`,
  `Papers.arxiv_2307_07150.coordStageFullPMF`,
  `Papers.arxiv_2307_07150.coordStageStateActionPMF`,
  `Papers.arxiv_2307_07150.expectedCost`, `Papers.arxiv_2307_07150.coordExpectedCost`,
  `Papers.arxiv_2307_07150.IsOptimalSymmetric`, `Papers.arxiv_2307_07150.IsOptimalCoord`,
  `Papers.arxiv_2307_07150.ennrealExpectedCost`,
  `Papers.arxiv_2307_07150.IsENNRealOptimalSymmetric`: monadic `PMF` rollouts and finite/discrete
  expected cost objectives and optimality predicates.
- `Papers.arxiv_2307_07150.infoP1a`, `Papers.arxiv_2307_07150.infoP1b`,
  `Papers.arxiv_2307_07150.infoP1c`, `Papers.arxiv_2307_07150.AggregateTeam`,
  `Papers.arxiv_2307_07150.AggregateTeam.toTeam`, `Papers.arxiv_2307_07150.infoP1d`: specific
  information structures and rollout support invariants.
- `Papers.arxiv_2307_07150.SimplexStrategy`,
  `Papers.arxiv_2307_07150.compactSpace_simplexStrategy`,
  `Papers.arxiv_2307_07150.stdSimplexEquivPMF`,
  `Papers.arxiv_2307_07150.simplexStrategyEquiv`,
  `Papers.arxiv_2307_07150.continuous_expectedCost_sym`,
  `Papers.arxiv_2307_07150.exists_isOptimalSymmetric`: compactness, continuity, and existence of
  an optimal symmetric strategy.
- `Papers.arxiv_2307_07150.example1Team`,
  `Papers.arxiv_2307_07150.example1_expectedCost_of_isDeterministic`,
  `Papers.arxiv_2307_07150.example1RandStrategy`,
  `Papers.arxiv_2307_07150.example1_expectedCost_rand`,
  `Papers.arxiv_2307_07150.example1_expectedCost_half`,
  `Papers.arxiv_2307_07150.example1_rand_strictly_beats_deterministic`,
  `Papers.arxiv_2307_07150.example1_isOptimalSymmetric_half`: strict benefit of randomization
  among symmetric strategies.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.07150v1`):

- Section II, Equations (1)–(5) & Remarks 1–2 (`main.tex:221-286`): `DecentralizedTeam`,
  `HistoryPrefix`, `InfoStructure`, `Comm`, `AgentStrategy`, `IsDeterministicStrategy`,
  `deterministicStrategy`, `rollout`, `stageFullPMF`, `stageStateActionPMF`, `expectedCost`,
  `IsOptimalSymmetric`, `ennrealExpectedCost`, `IsENNRealOptimalSymmetric`, `SimplexStrategy`,
  `compactSpace_simplexStrategy`, `simplexStrategyEquiv`, `continuous_expectedCost_sym`,
  `exists_isOptimalSymmetric`.
- Section II-B, Equations (6)–(9) (`main.tex:300-349`): `infoP1a`, `infoP1b`, `infoP1c`,
  `AggregateTeam`, `AggregateTeam.toTeam`, `infoP1d`, `mem_support_rollout_infoP1a_eq`,
  `mem_support_rollout_infoP1b_currentLocal`, `mem_support_rollout_infoP1c_eq`,
  `mem_support_rollout_infoP1d_eq`.
- Section II-C, Example 1 (`main.tex:398-438`): `example1Team`, `example1_expectedCost_sym`,
  `example1_expectedCost_of_isDeterministic`, `example1RandStrategy`,
  `example1_expectedCost_rand`, `example1_expectedCost_half`,
  `example1_rand_strictly_beats_deterministic`, `example1_isOptimalSymmetric_half`.
- Section III, Equations (10)–(11) (`main.tex:440-452`): `Prescription`, `PrescHistory`,
  `CoordStrategy`, `coordRollout`, `coordStageFullPMF`, `coordStageStateActionPMF`,
  `coordExpectedCost`, `IsOptimalCoord`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u v

/-! ### Prefix and History Carriers -/

/-- Cumulative history prefix up to discrete step $t$, starting from an initial value in `Init` at
$t = 0$ and appending a step increment in `Step s` at each transition $s \to s + 1$. -/
abbrev HistoryPrefix (Init : Type u) (Step : ℕ → Type u) : ℕ → Type u
  | 0 => Init
  | t + 1 => HistoryPrefix Init Step t × Step t

instance instFintypeHistoryPrefix {Init : Type u} {Step : ℕ → Type u}
    [Fintype Init] [∀ n, Fintype (Step n)] : (t : ℕ) → Fintype (HistoryPrefix Init Step t)
  | 0 => inferInstanceAs (Fintype Init)
  | t + 1 => by
      have h : Fintype (HistoryPrefix Init Step t) := instFintypeHistoryPrefix t
      exact inferInstanceAs (Fintype (HistoryPrefix Init Step t × Step t))

instance instFiniteHistoryPrefix {Init : Type u} {Step : ℕ → Type u}
    [Finite Init] [∀ n, Finite (Step n)] : (t : ℕ) → Finite (HistoryPrefix Init Step t)
  | 0 => inferInstanceAs (Finite Init)
  | t + 1 => by
      have h : Finite (HistoryPrefix Init Step t) := instFiniteHistoryPrefix t
      exact inferInstanceAs (Finite (HistoryPrefix Init Step t × Step t))

instance instDecidableEqHistoryPrefix {Init : Type u} {Step : ℕ → Type u}
    [DecidableEq Init] [∀ n, DecidableEq (Step n)] :
    (t : ℕ) → DecidableEq (HistoryPrefix Init Step t)
  | 0 => inferInstanceAs (DecidableEq Init)
  | t + 1 => by
      have h : DecidableEq (HistoryPrefix Init Step t) := instDecidableEqHistoryPrefix t
      exact inferInstanceAs (DecidableEq (HistoryPrefix Init Step t × Step t))

instance instNonemptyHistoryPrefix {Init : Type u} {Step : ℕ → Type u}
    [Nonempty Init] [∀ n, Nonempty (Step n)] : (t : ℕ) → Nonempty (HistoryPrefix Init Step t)
  | 0 => inferInstanceAs (Nonempty Init)
  | t + 1 => by
      have h : Nonempty (HistoryPrefix Init Step t) := instNonemptyHistoryPrefix t
      exact inferInstanceAs (Nonempty (HistoryPrefix Init Step t × Step t))

/-- Truncates a cumulative history prefix from step $t$ to an earlier step $m \le t$. -/
def prefixTo {Init : Type u} {Step : ℕ → Type u} {m : ℕ} :
    {t : ℕ} → m ≤ t → HistoryPrefix Init Step t → HistoryPrefix Init Step m
  | 0, h, c => by
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
      exact c
  | t + 1, h, c =>
      if hmt : m = t + 1 then hmt ▸ c
      else prefixTo (Nat.le_of_lt_succ (lt_of_le_of_ne h hmt)) c.1

@[simp, grind =]
lemma prefixTo_rfl {Init : Type u} {Step : ℕ → Type u} {m : ℕ} (h : m ≤ m)
    (c : HistoryPrefix Init Step m) : prefixTo h c = c := by
  cases m with
  | zero => rfl
  | succ t => simp [prefixTo]

lemma prefixTo_zero {Init : Type u} {Step : ℕ → Type u} (h : 0 ≤ 0)
    (c : HistoryPrefix Init Step 0) : prefixTo h c = c := rfl

@[simp, grind =]
lemma prefixTo_succ_of_le {Init : Type u} {Step : ℕ → Type u} {m t : ℕ}
    (h : m ≤ t + 1) (h' : m ≤ t) (c : HistoryPrefix Init Step t) (z : Step t) :
    prefixTo h (c, z) = prefixTo h' c := by
  have hne : m ≠ t + 1 := by omega
  simp [prefixTo, hne]

@[simp, grind =]
lemma prefixTo_trans {Init : Type u} {Step : ℕ → Type u} {k m t : ℕ}
    (hkm : k ≤ m) (hmt : m ≤ t) (c : HistoryPrefix Init Step t) :
    prefixTo hkm (prefixTo hmt c) = prefixTo (hkm.trans hmt) c := by
  induction t generalizing m with
  | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmt
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
      rfl
  | succ s ih =>
      by_cases hms : m = s + 1
      · subst hms; rw [prefixTo_rfl]
      · have hms' : m ≤ s := Nat.le_of_lt_succ (lt_of_le_of_ne hmt hms)
        rcases c with ⟨c₀, z⟩
        rw [prefixTo_succ_of_le hmt hms', ih hkm hms',
          prefixTo_succ_of_le (hkm.trans hmt) (hkm.trans hms')]

/-- Extracts the most recent shared state $X^0_t$ from a common history prefix whose initial entry
lies in `X₀` and whose step increments record the updated `X₀` in their first coordinate. -/
def currentShared {X₀ : Type u} {R : ℕ → Type u} :
    {t : ℕ} → HistoryPrefix X₀ (fun s ↦ X₀ × R s) t → X₀
  | 0, c => c
  | _ + 1, c => c.2.1

@[simp, grind =]
lemma currentShared_zero {X₀ : Type u} {R : ℕ → Type u}
    (x₀ : HistoryPrefix X₀ (fun s ↦ X₀ × R s) 0) : currentShared (t := 0) x₀ = x₀ := rfl

@[simp, grind =]
lemma currentShared_succ {X₀ : Type u} {R : ℕ → Type u} {t : ℕ}
    (c : HistoryPrefix X₀ (fun s ↦ X₀ × R s) t) (z : X₀ × R t) :
    currentShared (t := t + 1) (c, z) = z.1 := rfl

/-- Local state history $X^i_{1:t}$ of an agent up to discrete step $t$, starting with $X^i_1 \in X$
at $t = 0$ and appending the new local state at each transition. -/
abbrev LocalHistory (X : Type u) : ℕ → Type u
  | 0 => X
  | t + 1 => LocalHistory X t × X

instance instFintypeLocalHistory {X : Type u} [Fintype X] :
    (t : ℕ) → Fintype (LocalHistory X t)
  | 0 => inferInstanceAs (Fintype X)
  | t + 1 => by
      have h : Fintype (LocalHistory X t) := instFintypeLocalHistory t
      exact inferInstanceAs (Fintype (LocalHistory X t × X))

instance instFiniteLocalHistory {X : Type u} [Finite X] :
    (t : ℕ) → Finite (LocalHistory X t)
  | 0 => inferInstanceAs (Finite X)
  | t + 1 => by
      have h : Finite (LocalHistory X t) := instFiniteLocalHistory t
      exact inferInstanceAs (Finite (LocalHistory X t × X))

instance instDecidableEqLocalHistory {X : Type u} [DecidableEq X] :
    (t : ℕ) → DecidableEq (LocalHistory X t)
  | 0 => inferInstanceAs (DecidableEq X)
  | t + 1 => by
      have h : DecidableEq (LocalHistory X t) := instDecidableEqLocalHistory t
      exact inferInstanceAs (DecidableEq (LocalHistory X t × X))

instance instNonemptyLocalHistory {X : Type u} [Nonempty X] :
    (t : ℕ) → Nonempty (LocalHistory X t)
  | 0 => inferInstanceAs (Nonempty X)
  | t + 1 => by
      have h : Nonempty (LocalHistory X t) := instNonemptyLocalHistory t
      exact inferInstanceAs (Nonempty (LocalHistory X t × X))

/-- Extracts the current local state $X^i_t$ from a local state history `LocalHistory X t`. -/
def currentLocal {X : Type u} : {t : ℕ} → LocalHistory X t → X
  | 0, x => x
  | _ + 1, h => h.2

@[simp, grind =]
lemma currentLocal_zero {X : Type u} (x : LocalHistory X 0) :
    currentLocal (t := 0) x = x := rfl

@[simp, grind =]
lemma currentLocal_succ {X : Type u} {t : ℕ} (h : LocalHistory X t) (x : X) :
    currentLocal (t := t + 1) (h, x) = x := rfl

/-- Prefix tuple $(v_0, \ldots, v_{t-1})$ of values from a time-indexed family `F : ℕ → Type u`,
empty (`PUnit`) at $t = 0$ and appending $v_t \in F(t)$ at step $t + 1$. -/
abbrev PrefixTuple (F : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | t + 1 => PrefixTuple F t × F t

instance instFintypePrefixTuple {F : ℕ → Type u} [∀ n, Fintype (F n)] :
    (t : ℕ) → Fintype (PrefixTuple F t)
  | 0 => inferInstanceAs (Fintype PUnit)
  | t + 1 => by
      have h : Fintype (PrefixTuple F t) := instFintypePrefixTuple t
      exact inferInstanceAs (Fintype (PrefixTuple F t × F t))

instance instDecidableEqPrefixTuple {F : ℕ → Type u} [∀ n, DecidableEq (F n)] :
    (t : ℕ) → DecidableEq (PrefixTuple F t)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | t + 1 => by
      have h : DecidableEq (PrefixTuple F t) := instDecidableEqPrefixTuple t
      exact inferInstanceAs (DecidableEq (PrefixTuple F t × F t))

instance instNonemptyPrefixTuple {F : ℕ → Type u} [∀ n, Nonempty (F n)] :
    (t : ℕ) → Nonempty (PrefixTuple F t)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | t + 1 => by
      have h : Nonempty (PrefixTuple F t) := instNonemptyPrefixTuple t
      exact inferInstanceAs (Nonempty (PrefixTuple F t × F t))

/-! ### Two-Agent Controlled Stochastic Team Dynamics -/

/-- Two-agent discrete-time controlled stochastic team with shared state in `X₀`, identical local
state space `X` and local dynamics for both agents, control action space `U`, primitive shared and
local disturbance spaces `W₀` and `W`, and real-valued stage costs. -/
@[ext]
structure DecentralizedTeam (X₀ X U W₀ W : Type*) where
  /-- Initial probability mass function $\alpha^0$ of the shared state $X^0_1$. -/
  initShared : PMF X₀
  /-- Initial probability mass function $\alpha$ of each agent's local state $X^i_1$. -/
  initLocal : PMF X
  /-- Probability mass function $p^0_W$ of the shared disturbance $W^0_t$. -/
  distShared : PMF W₀
  /-- Probability mass function $p_W$ of each agent's local disturbance $W^i_t$. -/
  distLocal : PMF W
  /-- Shared state transition function $f^0_t(x^0_t, u_t, w^0_t)$. -/
  stepShared : ℕ → X₀ → U × U → W₀ → X₀
  /-- Local state transition function $f_t(x^i_t, x^0_t, u_t, w^i_t)$, shared by both agents. -/
  stepLocal : ℕ → X → X₀ → U × U → W → X
  /-- Stage cost function $k_t(x_t, u_t)$ taking values in $\mathbb{R}$. -/
  stageCost : ℕ → (X₀ × X × X) → U × U → ℝ

private lemma tripleBindMap_apply {α β γ δ : Type*} (pα : PMF α) (pβ : α → PMF β)
    (pγ : α → β → PMF γ) (e : α × β × γ ≃ δ) (a₀ : α) (b₀ : β) (c₀ : γ) :
    (pα.bind fun a ↦ (pβ a).bind fun b ↦ (pγ a b).map fun c ↦ e (a, b, c)) (e (a₀, b₀, c₀)) =
      pα a₀ * pβ a₀ b₀ * pγ a₀ b₀ c₀ := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a₀]
  · rw [PMF.bind_apply, tsum_eq_single b₀]
    · rw [PMF.map_apply, tsum_eq_single c₀]
      · simp [mul_assoc]
      · intro c hc; simp [e.injective.eq_iff, hc.symm]
    · intro b hb; simp [PMF.map_apply, e.injective.eq_iff, hb.symm]
  · intro a ha
    have hinner : ∀ b, (pγ a b).map (fun c ↦ e (a, b, c)) (e (a₀, b₀, c₀)) = 0 := fun b ↦ by
      simp [PMF.map_apply, e.injective.eq_iff, ha.symm]
    simp [PMF.bind_apply, hinner]

section TeamHelpers

variable {X₀ X U W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Joint initial state distribution of $(X^0_1, X^1_1, X^2_1)$ obtained by independent sampling
from `M.initShared`, `M.initLocal`, and `M.initLocal`. -/
noncomputable def DecentralizedTeam.initStatePMF : PMF (X₀ × X × X) :=
  M.initShared.bind fun x₀ ↦ M.initLocal.bind fun x₁ ↦ M.initLocal.map fun x₂ ↦ (x₀, x₁, x₂)

/-- Joint per-stage disturbance distribution of $(W^0_t, W^1_t, W^2_t)$ obtained by independent
sampling from `M.distShared`, `M.distLocal`, and `M.distLocal`. -/
noncomputable def DecentralizedTeam.distPMF : PMF (W₀ × W × W) :=
  M.distShared.bind fun w₀ ↦ M.distLocal.bind fun w₁ ↦ M.distLocal.map fun w₂ ↦ (w₀, w₁, w₂)

/-- Deterministic one-step state transition $(X^0_{t+1}, X^1_{t+1}, X^2_{t+1})$ given current joint
state `x`, joint control action `u`, and joint disturbance `w`. -/
def DecentralizedTeam.nextJointState (t : ℕ) (x : X₀ × X × X) (u : U × U)
    (w : W₀ × W × W) : X₀ × X × X :=
  (M.stepShared t x.1 u w.1, M.stepLocal t x.2.1 x.1 u w.2.1, M.stepLocal t x.2.2 x.1 u w.2.2)

lemma DecentralizedTeam.initStatePMF_def :
    M.initStatePMF =
      M.initShared.bind fun x₀ ↦ M.initLocal.bind fun x₁ ↦ M.initLocal.map fun x₂ ↦ (x₀, x₁, x₂) :=
  rfl

@[simp, grind =]
lemma DecentralizedTeam.initStatePMF_apply (x : X₀ × X × X) :
    M.initStatePMF x = M.initShared x.1 * M.initLocal x.2.1 * M.initLocal x.2.2 := by
  rcases x with ⟨x₀, x₁, x₂⟩
  exact tripleBindMap_apply M.initShared (fun _ ↦ M.initLocal) (fun _ _ ↦ M.initLocal)
    (Equiv.refl _) x₀ x₁ x₂

@[grind =]
lemma DecentralizedTeam.mem_support_initStatePMF (x : X₀ × X × X) :
    x ∈ M.initStatePMF.support ↔
      x.1 ∈ M.initShared.support ∧ x.2.1 ∈ M.initLocal.support ∧ x.2.2 ∈ M.initLocal.support := by
  simp [PMF.mem_support_iff, mul_assoc]

lemma DecentralizedTeam.distPMF_def :
    M.distPMF =
      M.distShared.bind fun w₀ ↦ M.distLocal.bind fun w₁ ↦ M.distLocal.map fun w₂ ↦ (w₀, w₁, w₂) :=
  rfl

@[simp, grind =]
lemma DecentralizedTeam.distPMF_apply (w : W₀ × W × W) :
    M.distPMF w = M.distShared w.1 * M.distLocal w.2.1 * M.distLocal w.2.2 := by
  rcases w with ⟨w₀, w₁, w₂⟩
  exact tripleBindMap_apply M.distShared (fun _ ↦ M.distLocal) (fun _ _ ↦ M.distLocal)
    (Equiv.refl _) w₀ w₁ w₂

@[grind =]
lemma DecentralizedTeam.mem_support_distPMF (w : W₀ × W × W) :
    w ∈ M.distPMF.support ↔
      w.1 ∈ M.distShared.support ∧ w.2.1 ∈ M.distLocal.support ∧ w.2.2 ∈ M.distLocal.support := by
  simp [PMF.mem_support_iff, mul_assoc]

lemma DecentralizedTeam.nextJointState_def (t : ℕ) (x : X₀ × X × X) (u : U × U)
    (w : W₀ × W × W) :
    M.nextJointState t x u w =
      (M.stepShared t x.1 u w.1, M.stepLocal t x.2.1 x.1 u w.2.1,
       M.stepLocal t x.2.2 x.1 u w.2.2) := rfl

@[simp, grind =]
lemma DecentralizedTeam.nextJointState_fst (t : ℕ) (x : X₀ × X × X) (u : U × U)
    (w : W₀ × W × W) : (M.nextJointState t x u w).1 = M.stepShared t x.1 u w.1 := rfl

@[simp, grind =]
lemma DecentralizedTeam.nextJointState_snd_fst (t : ℕ) (x : X₀ × X × X) (u : U × U)
    (w : W₀ × W × W) : (M.nextJointState t x u w).2.1 = M.stepLocal t x.2.1 x.1 u w.2.1 := rfl

@[simp, grind =]
lemma DecentralizedTeam.nextJointState_snd_snd (t : ℕ) (x : X₀ × X × X) (u : U × U)
    (w : W₀ × W × W) : (M.nextJointState t x u w).2.2 = M.stepLocal t x.2.2 x.1 u w.2.2 := rfl

end TeamHelpers

export DecentralizedTeam (initStatePMF distPMF nextJointState)

/-! ### General Information Structure, Strategies, Rollouts, and Expected Cost -/

/-- Decentralized information structure specifying initial common and private observations together
with one-step evolution maps $\zeta_t$ for common information increments and $\xi^1_t, \xi^2_t$ for
the two agents' private information. -/
@[ext]
structure InfoStructure (X₀ X U W₀ W : Type*) (Priv : ℕ → Type*)
    (InitComm : Type u) (Incr : ℕ → Type u) where
  /-- Initial common information $C_1$ as a function of the initial joint state $X_1$. -/
  initComm : (X₀ × X × X) → InitComm
  /-- Initial private information $P^1_1$ of agent $1$. -/
  initPriv₁ : (X₀ × X × X) → Priv 0
  /-- Initial private information $P^2_1$ of agent $2$. -/
  initPriv₂ : (X₀ × X × X) → Priv 0
  /-- Common information increment map $\zeta_t(X_t, P_t, U_t, W_t)$. -/
  stepIncr : (t : ℕ) → (X₀ × X × X) → (Priv t × Priv t) → (U × U) → (W₀ × W × W) → Incr t
  /-- Private information transition map $\xi^1_t(X_t, P_t, U_t, W_t)$ for agent $1$. -/
  stepPriv₁ : (t : ℕ) → (X₀ × X × X) → (Priv t × Priv t) → (U × U) → (W₀ × W × W) → Priv (t + 1)
  /-- Private information transition map $\xi^2_t(X_t, P_t, U_t, W_t)$ for agent $2$. -/
  stepPriv₂ : (t : ℕ) → (X₀ × X × X) → (Priv t × Priv t) → (U × U) → (W₀ × W × W) → Priv (t + 1)

/-- Common information space $\mathcal{C}_t$ at step $t$, equal to `HistoryPrefix InitComm Incr t`.
-/
abbrev Comm (InitComm : Type u) (Incr : ℕ → Type u) (t : ℕ) : Type u :=
  HistoryPrefix InitComm Incr t

/-- Behavioral control strategy $g = (g_0, \ldots, g_{T-1})$ over horizon $T$, mapping step
$t \in \mathrm{Fin}\,T$, private information $p_t \in \mathcal{P}_t$, and common information
$c_t \in \mathcal{C}_t$ to an action distribution in `PMF U`. -/
abbrev AgentStrategy (Priv : ℕ → Type*) (InitComm : Type u) (Incr : ℕ → Type u)
    (U : Type*) (T : ℕ) : Type _ :=
  (t : Fin T) → Priv t.val → HistoryPrefix InitComm Incr t.val → PMF U

/-- Predicate stating that a behavioral strategy assigns a Dirac point mass `PMF.pure u` at every
time step, private observation, and common history. -/
def IsDeterministicStrategy {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    {U : Type*} {T : ℕ} (g : AgentStrategy Priv InitComm Incr U T) : Prop :=
  ∀ (t : Fin T) (p : Priv t.val) (c : HistoryPrefix InitComm Incr t.val),
    ∃ u : U, g t p c = PMF.pure u

lemma isDeterministicStrategy_def {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    {U : Type*} {T : ℕ} (g : AgentStrategy Priv InitComm Incr U T) :
    IsDeterministicStrategy g =
      (∀ (t : Fin T) (p : Priv t.val) (c : HistoryPrefix InitComm Incr t.val),
        ∃ u : U, g t p c = PMF.pure u) := rfl

@[simp, grind =]
lemma isDeterministicStrategy_iff {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    {U : Type*} {T : ℕ} {g : AgentStrategy Priv InitComm Incr U T} :
    IsDeterministicStrategy g ↔
      ∀ (t : Fin T) (p : Priv t.val) (c : HistoryPrefix InitComm Incr t.val),
        ∃ u : U, g t p c = PMF.pure u := Iff.rfl

/-- Embeds a pure action-selection policy `f` into `AgentStrategy` via `PMF.pure`. -/
noncomputable def deterministicStrategy {Priv : ℕ → Type*} {InitComm : Type u}
    {Incr : ℕ → Type u} {U : Type*} {T : ℕ}
    (f : (t : Fin T) → Priv t.val → HistoryPrefix InitComm Incr t.val → U) :
    AgentStrategy Priv InitComm Incr U T :=
  fun t p c ↦ PMF.pure (f t p c)

lemma deterministicStrategy_def {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    {U : Type*} {T : ℕ}
    (f : (t : Fin T) → Priv t.val → HistoryPrefix InitComm Incr t.val → U) :
    deterministicStrategy f = fun t p c ↦ PMF.pure (f t p c) := rfl

@[simp, grind =]
lemma deterministicStrategy_apply {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    {U : Type*} {T : ℕ}
    (f : (t : Fin T) → Priv t.val → HistoryPrefix InitComm Incr t.val → U)
    (t : Fin T) (p : Priv t.val) (c : HistoryPrefix InitComm Incr t.val) :
    deterministicStrategy f t p c = PMF.pure (f t p c) := rfl

lemma isDeterministicStrategy_deterministicStrategy {Priv : ℕ → Type*} {InitComm : Type u}
    {Incr : ℕ → Type u} {U : Type*} {T : ℕ}
    (f : (t : Fin T) → Priv t.val → HistoryPrefix InitComm Incr t.val → U) :
    IsDeterministicStrategy (deterministicStrategy f) :=
  fun t p c ↦ ⟨f t p c, rfl⟩

/-- Coordinator prescription space $\mathcal{B}_t = (\mathcal{P}_t \to \Delta(\mathcal{U}))$ at
discrete step $t$. -/
abbrev Prescription (Priv : ℕ → Type*) (U : Type*) (t : ℕ) : Type _ := Priv t → PMF U

/-- Prefix tuple $\Gamma_{0:t-1}$ of coordinator prescriptions selected before step $t$. -/
abbrev PrescHistory (Priv : ℕ → Type*) (U : Type*) (t : ℕ) : Type _ :=
  PrefixTuple (Prescription Priv U) t

/-- Coordination strategy $d = (d_0, \ldots, d_{T-1})$ mapping common information $C_t$ and past
prescriptions $\Gamma_{0:t-1}$ to an identical prescription $\Gamma_t \in \mathcal{B}_t$ for both
agents. -/
abbrev CoordStrategy (Priv : ℕ → Type*) (InitComm : Type u) (Incr : ℕ → Type u)
    (U : Type*) (T : ℕ) : Type _ :=
  (t : Fin T) → HistoryPrefix InitComm Incr t.val → PrescHistory Priv U t.val →
    Prescription Priv U t.val

private lemma pmf_map_equiv_fst_apply {κ β δ : Type*} (μ : PMF δ) (e : κ × β ≃ δ)
    (g : δ → κ) (hg : ∀ kb : κ × β, g (e kb) = kb.1) (k₀ : κ) :
    (μ.map g) k₀ = ∑' b : β, μ (e (k₀, b)) := by
  classical
  rw [PMF.map_apply, ← Equiv.tsum_eq e]
  simp_rw [hg]
  rw [tsum_prod', tsum_eq_single k₀]
  · simp
  · intro k hk; simp [hk.symm]

section Rollouts

variable {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
  (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)

/-- Joint probability mass function of $(X_t, P_t, C_t)$ at step $t \le T$ under behavioral strategy
pair $(g_1, g_2)$, with independent action randomization across agents and across time. -/
noncomputable def rollout {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) :
    (t : ℕ) → t ≤ T →
      PMF ((X₀ × X × X) × (Priv t × Priv t) × HistoryPrefix InitComm Incr t)
  | 0, _ => M.initStatePMF.map fun x ↦ (x, (I.initPriv₁ x, I.initPriv₂ x), I.initComm x)
  | t + 1, ht =>
      (rollout g₁ g₂ t (Nat.le_of_succ_le ht)).bind fun ⟨x, p, c⟩ ↦
        (g₁ ⟨t, ht⟩ p.1 c).bind fun u₁ ↦
          (g₂ ⟨t, ht⟩ p.2 c).bind fun u₂ ↦
            M.distPMF.map fun w ↦
              (M.nextJointState t x (u₁, u₂) w,
               (I.stepPriv₁ t x p (u₁, u₂) w, I.stepPriv₂ t x p (u₁, u₂) w),
               (c, I.stepIncr t x p (u₁, u₂) w))

@[simp, grind =]
lemma rollout_zero {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (h0 : 0 ≤ T) :
    rollout M I g₁ g₂ 0 h0 =
      M.initStatePMF.map fun x ↦ (x, (I.initPriv₁ x, I.initPriv₂ x), I.initComm x) := rfl

@[simp, grind =]
lemma rollout_succ {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t + 1 ≤ T) :
    rollout M I g₁ g₂ (t + 1) ht =
      (rollout M I g₁ g₂ t (Nat.le_of_succ_le ht)).bind fun ⟨x, p, c⟩ ↦
        (g₁ ⟨t, ht⟩ p.1 c).bind fun u₁ ↦
          (g₂ ⟨t, ht⟩ p.2 c).bind fun u₂ ↦
            M.distPMF.map fun w ↦
              (M.nextJointState t x (u₁, u₂) w,
               (I.stepPriv₁ t x p (u₁, u₂) w, I.stepPriv₂ t x p (u₁, u₂) w),
               (c, I.stepIncr t x p (u₁, u₂) w)) := rfl

/-- Joint probability mass function of $(X_t, P_t, C_t, U_t)$ at stage $t \in \mathrm{Fin}\,T$ under
strategy pair $(g_1, g_2)$. -/
noncomputable def stageFullPMF {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : Fin T) :
    PMF ((X₀ × X × X) × (Priv t.val × Priv t.val) ×
      HistoryPrefix InitComm Incr t.val × (U × U)) :=
  (rollout M I g₁ g₂ t.val (Nat.le_of_lt t.isLt)).bind fun ⟨x, p, c⟩ ↦
    (g₁ t p.1 c).bind fun u₁ ↦ (g₂ t p.2 c).map fun u₂ ↦ (x, p, c, (u₁, u₂))

lemma stageFullPMF_def {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (t : Fin T) :
    stageFullPMF M I g₁ g₂ t =
      (rollout M I g₁ g₂ t.val (Nat.le_of_lt t.isLt)).bind fun ⟨x, p, c⟩ ↦
        (g₁ t p.1 c).bind fun u₁ ↦ (g₂ t p.2 c).map fun u₂ ↦ (x, p, c, (u₁, u₂)) := rfl

@[simp, grind =]
lemma stageFullPMF_apply {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (t : Fin T)
    (q : (X₀ × X × X) × (Priv t.val × Priv t.val) ×
      HistoryPrefix InitComm Incr t.val × (U × U)) :
    stageFullPMF M I g₁ g₂ t q =
      rollout M I g₁ g₂ t.val (Nat.le_of_lt t.isLt) (q.1, q.2.1, q.2.2.1) *
        g₁ t q.2.1.1 q.2.2.1 q.2.2.2.1 * g₂ t q.2.1.2 q.2.2.1 q.2.2.2.2 := by
  rcases q with ⟨x, p, c, u₁, u₂⟩
  exact tripleBindMap_apply (rollout M I g₁ g₂ t.val (Nat.le_of_lt t.isLt))
    (fun xpc ↦ g₁ t xpc.2.1.1 xpc.2.2) (fun xpc _ ↦ g₂ t xpc.2.1.2 xpc.2.2)
    { toFun := fun ⟨⟨x', p', c'⟩, u₁', u₂'⟩ ↦ (x', p', c', (u₁', u₂'))
      invFun := fun ⟨x', p', c', u₁', u₂'⟩ ↦ ((x', p', c'), u₁', u₂')
      left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl } (x, p, c) u₁ u₂

@[grind =]
lemma mem_support_stageFullPMF {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : Fin T)
    (q : (X₀ × X × X) × (Priv t.val × Priv t.val) ×
      HistoryPrefix InitComm Incr t.val × (U × U)) :
    q ∈ (stageFullPMF M I g₁ g₂ t).support ↔
      (q.1, q.2.1, q.2.2.1) ∈ (rollout M I g₁ g₂ t.val (Nat.le_of_lt t.isLt)).support ∧
        q.2.2.2.1 ∈ (g₁ t q.2.1.1 q.2.2.1).support ∧
        q.2.2.2.2 ∈ (g₂ t q.2.1.2 q.2.2.1).support := by
  simp [PMF.mem_support_iff, mul_assoc]

lemma rollout_succ_eq_stageFullPMF_bind {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t + 1 ≤ T) :
    rollout M I g₁ g₂ (t + 1) ht =
      (stageFullPMF M I g₁ g₂ ⟨t, ht⟩).bind fun ⟨x, p, c, u⟩ ↦
        M.distPMF.map fun w ↦
          (M.nextJointState t x u w,
           (I.stepPriv₁ t x p u w, I.stepPriv₂ t x p u w),
           (c, I.stepIncr t x p u w)) := by
  simp [stageFullPMF_def, PMF.bind_bind, Function.comp_def]

/-- Marginal joint distribution of $(X_t, U_t)$ at stage $t \in \mathrm{Fin}\,T$ under strategy pair
$(g_1, g_2)$. -/
noncomputable def stageStateActionPMF {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : Fin T) : PMF ((X₀ × X × X) × (U × U)) :=
  (stageFullPMF M I g₁ g₂ t).map fun ⟨x, _, _, u⟩ ↦ (x, u)

lemma stageStateActionPMF_def {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : Fin T) :
    stageStateActionPMF M I g₁ g₂ t =
      (stageFullPMF M I g₁ g₂ t).map fun ⟨x, _, _, u⟩ ↦ (x, u) := rfl

lemma stageStateActionPMF_eq_rollout_bind {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : Fin T) :
    stageStateActionPMF M I g₁ g₂ t =
      (rollout M I g₁ g₂ t.val (Nat.le_of_lt t.isLt)).bind fun ⟨x, p, c⟩ ↦
        (g₁ t p.1 c).bind fun u₁ ↦ (g₂ t p.2 c).map fun u₂ ↦ (x, (u₁, u₂)) := by
  simp [stageStateActionPMF_def, stageFullPMF_def, PMF.map_bind, PMF.map_comp, Function.comp_def]

lemma stageStateActionPMF_apply {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : Fin T) (xu : (X₀ × X × X) × (U × U)) :
    stageStateActionPMF M I g₁ g₂ t xu =
      ∑' pc : (Priv t.val × Priv t.val) × HistoryPrefix InitComm Incr t.val,
        stageFullPMF M I g₁ g₂ t (xu.1, pc.1, pc.2, xu.2) :=
  pmf_map_equiv_fst_apply (stageFullPMF M I g₁ g₂ t)
    { toFun := fun q ↦ (q.1.1, q.2.1, q.2.2, q.1.2)
      invFun := fun q ↦ ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    (fun ⟨x, _, _, u⟩ ↦ (x, u)) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl) xu

lemma stageStateActionPMF_apply_fintype [∀ s, Fintype (Priv s)] [Fintype InitComm]
    [∀ s, Fintype (Incr s)] {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : Fin T) (xu : (X₀ × X × X) × (U × U)) :
    stageStateActionPMF M I g₁ g₂ t xu =
      ∑ p : Priv t.val × Priv t.val, ∑ c : HistoryPrefix InitComm Incr t.val,
        stageFullPMF M I g₁ g₂ t (xu.1, p, c, xu.2) := by
  rw [stageStateActionPMF_apply, tsum_fintype, Fintype.sum_prod_type]

lemma toReal_stageStateActionPMF_apply_fintype [∀ s, Fintype (Priv s)] [Fintype InitComm]
    [∀ s, Fintype (Incr s)] {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : Fin T) (xu : (X₀ × X × X) × (U × U)) :
    (stageStateActionPMF M I g₁ g₂ t xu).toReal =
      ∑ p : Priv t.val × Priv t.val, ∑ c : HistoryPrefix InitComm Incr t.val,
        (stageFullPMF M I g₁ g₂ t (xu.1, p, c, xu.2)).toReal := by
  rw [stageStateActionPMF_apply_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun p _ ↦
      ENNReal.toReal_sum fun c _ ↦ (stageFullPMF M I g₁ g₂ t).apply_ne_top _
  · intro p _
    exact ENNReal.sum_ne_top.mpr fun c _ ↦ (stageFullPMF M I g₁ g₂ t).apply_ne_top _

/-- Coordinator step-by-step rollout `PMF` of $(X_t, P_t, C_t, \Gamma_{0:t-1})$ under coordination
strategy `d` for $t \le T$. -/
noncomputable def coordRollout {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) :
    (t : ℕ) → t ≤ T →
      PMF ((X₀ × X × X) × (Priv t × Priv t) ×
        HistoryPrefix InitComm Incr t × PrescHistory Priv U t)
  | 0, _ => M.initStatePMF.map fun x ↦ (x, (I.initPriv₁ x, I.initPriv₂ x), I.initComm x, PUnit.unit)
  | t + 1, ht =>
      (coordRollout d t (Nat.le_of_succ_le ht)).bind fun ⟨x, p, c, γs⟩ ↦
        let γ := d ⟨t, ht⟩ c γs
        (γ p.1).bind fun u₁ ↦
          (γ p.2).bind fun u₂ ↦
            M.distPMF.map fun w ↦
              (M.nextJointState t x (u₁, u₂) w,
               (I.stepPriv₁ t x p (u₁, u₂) w, I.stepPriv₂ t x p (u₁, u₂) w),
               (c, I.stepIncr t x p (u₁, u₂) w),
               (γs, γ))

@[simp, grind =]
lemma coordRollout_zero {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) (h0 : 0 ≤ T) :
    coordRollout M I d 0 h0 =
      M.initStatePMF.map fun x ↦ (x, (I.initPriv₁ x, I.initPriv₂ x), I.initComm x, PUnit.unit) :=
  rfl

@[simp, grind =]
lemma coordRollout_succ {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t + 1 ≤ T) :
    coordRollout M I d (t + 1) ht =
      (coordRollout M I d t (Nat.le_of_succ_le ht)).bind fun ⟨x, p, c, γs⟩ ↦
        let γ := d ⟨t, ht⟩ c γs
        (γ p.1).bind fun u₁ ↦
          (γ p.2).bind fun u₂ ↦
            M.distPMF.map fun w ↦
              (M.nextJointState t x (u₁, u₂) w,
               (I.stepPriv₁ t x p (u₁, u₂) w, I.stepPriv₂ t x p (u₁, u₂) w),
               (c, I.stepIncr t x p (u₁, u₂) w),
               (γs, γ)) := rfl

/-- Coordinator full stage distribution of $(X_t, P_t, C_t, \Gamma_{0:t-1}, U_t)$ at stage
$t \in \mathrm{Fin}\,T$. -/
noncomputable def coordStageFullPMF {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (t : Fin T) :
    PMF ((X₀ × X × X) × (Priv t.val × Priv t.val) ×
      HistoryPrefix InitComm Incr t.val × PrescHistory Priv U t.val × (U × U)) :=
  (coordRollout M I d t.val (Nat.le_of_lt t.isLt)).bind fun ⟨x, p, c, γs⟩ ↦
    let γ := d t c γs
    (γ p.1).bind fun u₁ ↦ (γ p.2).map fun u₂ ↦ (x, p, c, γs, (u₁, u₂))

lemma coordStageFullPMF_def {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) (t : Fin T) :
    coordStageFullPMF M I d t =
      (coordRollout M I d t.val (Nat.le_of_lt t.isLt)).bind fun ⟨x, p, c, γs⟩ ↦
        let γ := d t c γs
        (γ p.1).bind fun u₁ ↦ (γ p.2).map fun u₂ ↦ (x, p, c, γs, (u₁, u₂)) := rfl

@[simp, grind =]
lemma coordStageFullPMF_apply {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) (t : Fin T)
    (q : (X₀ × X × X) × (Priv t.val × Priv t.val) ×
      HistoryPrefix InitComm Incr t.val × PrescHistory Priv U t.val × (U × U)) :
    coordStageFullPMF M I d t q =
      coordRollout M I d t.val (Nat.le_of_lt t.isLt) (q.1, q.2.1, q.2.2.1, q.2.2.2.1) *
        d t q.2.2.1 q.2.2.2.1 q.2.1.1 q.2.2.2.2.1 *
        d t q.2.2.1 q.2.2.2.1 q.2.1.2 q.2.2.2.2.2 := by
  rcases q with ⟨x, p, c, γs, u₁, u₂⟩
  exact tripleBindMap_apply (coordRollout M I d t.val (Nat.le_of_lt t.isLt))
    (fun xpcγ ↦ d t xpcγ.2.2.1 xpcγ.2.2.2 xpcγ.2.1.1)
    (fun xpcγ _ ↦ d t xpcγ.2.2.1 xpcγ.2.2.2 xpcγ.2.1.2)
    { toFun := fun ⟨⟨x', p', c', γs'⟩, u₁', u₂'⟩ ↦ (x', p', c', γs', (u₁', u₂'))
      invFun := fun ⟨x', p', c', γs', u₁', u₂'⟩ ↦ ((x', p', c', γs'), u₁', u₂')
      left_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl } (x, p, c, γs) u₁ u₂

@[grind =]
lemma mem_support_coordStageFullPMF {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (t : Fin T)
    (q : (X₀ × X × X) × (Priv t.val × Priv t.val) ×
      HistoryPrefix InitComm Incr t.val × PrescHistory Priv U t.val × (U × U)) :
    q ∈ (coordStageFullPMF M I d t).support ↔
      (q.1, q.2.1, q.2.2.1, q.2.2.2.1) ∈
          (coordRollout M I d t.val (Nat.le_of_lt t.isLt)).support ∧
        q.2.2.2.2.1 ∈ (d t q.2.2.1 q.2.2.2.1 q.2.1.1).support ∧
        q.2.2.2.2.2 ∈ (d t q.2.2.1 q.2.2.2.1 q.2.1.2).support := by
  simp [PMF.mem_support_iff, mul_assoc]

lemma coordRollout_succ_eq_coordStageFullPMF_bind {T : ℕ}
    (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t + 1 ≤ T) :
    coordRollout M I d (t + 1) ht =
      (coordStageFullPMF M I d ⟨t, ht⟩).bind fun ⟨x, p, c, γs, u⟩ ↦
        M.distPMF.map fun w ↦
          (M.nextJointState t x u w,
           (I.stepPriv₁ t x p u w, I.stepPriv₂ t x p u w),
           (c, I.stepIncr t x p u w),
           (γs, d ⟨t, ht⟩ c γs)) := by
  simp [coordStageFullPMF_def, PMF.bind_bind, Function.comp_def]

/-- Marginal joint distribution of $(X_t, U_t)$ at stage $t \in \mathrm{Fin}\,T$ under coordination
strategy `d`. -/
noncomputable def coordStageStateActionPMF {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (t : Fin T) : PMF ((X₀ × X × X) × (U × U)) :=
  (coordStageFullPMF M I d t).map fun ⟨x, _, _, _, u⟩ ↦ (x, u)

lemma coordStageStateActionPMF_def {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (t : Fin T) :
    coordStageStateActionPMF M I d t =
      (coordStageFullPMF M I d t).map fun ⟨x, _, _, _, u⟩ ↦ (x, u) := rfl

lemma coordStageStateActionPMF_eq_coordRollout_bind {T : ℕ}
    (d : CoordStrategy Priv InitComm Incr U T) (t : Fin T) :
    coordStageStateActionPMF M I d t =
      (coordRollout M I d t.val (Nat.le_of_lt t.isLt)).bind fun ⟨x, p, c, γs⟩ ↦
        let γ := d t c γs
        (γ p.1).bind fun u₁ ↦ (γ p.2).map fun u₂ ↦ (x, (u₁, u₂)) := by
  simp [coordStageStateActionPMF_def, coordStageFullPMF_def, PMF.map_bind, PMF.map_comp,
    Function.comp_def]

lemma coordStageStateActionPMF_apply {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (t : Fin T) (xu : (X₀ × X × X) × (U × U)) :
    coordStageStateActionPMF M I d t xu =
      ∑' pcγ : (Priv t.val × Priv t.val) ×
          HistoryPrefix InitComm Incr t.val × PrescHistory Priv U t.val,
        coordStageFullPMF M I d t (xu.1, pcγ.1, pcγ.2.1, pcγ.2.2, xu.2) :=
  pmf_map_equiv_fst_apply (coordStageFullPMF M I d t)
    { toFun := fun q ↦ (q.1.1, q.2.1, q.2.2.1, q.2.2.2, q.1.2)
      invFun := fun q ↦ ((q.1, q.2.2.2.2), (q.2.1, q.2.2.1, q.2.2.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
    (fun ⟨x, _, _, _, u⟩ ↦ (x, u)) (fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl) xu

/-- Inductive support-invariant principle along `rollout`. -/
lemma rollout_support_invariant {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (Inv : (t : ℕ) → (X₀ × X × X) → (Priv t × Priv t) → HistoryPrefix InitComm Incr t → Prop)
    (h0 : ∀ x ∈ M.initStatePMF.support, Inv 0 x (I.initPriv₁ x, I.initPriv₂ x) (I.initComm x))
    (hstep : ∀ t x p c u w, Inv t x p c →
      Inv (t + 1) (M.nextJointState t x u w)
        (I.stepPriv₁ t x p u w, I.stepPriv₂ t x p u w)
        (c, I.stepIncr t x p u w))
    {t : ℕ} (ht : t ≤ T)
    {q : (X₀ × X × X) × (Priv t × Priv t) × HistoryPrefix InitComm Incr t}
    (hq : q ∈ (rollout M I g₁ g₂ t ht).support) :
    Inv t q.1 q.2.1 q.2.2 := by
  induction t with
  | zero =>
      rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨x, hx, rfl⟩
      exact h0 x hx
  | succ s ih =>
      rw [rollout_succ_eq_stageFullPMF_bind, PMF.mem_support_bind_iff] at hq
      rcases hq with ⟨⟨x, p, c, u⟩, hxpcu, hq⟩
      rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨w, -, rfl⟩
      have hxpc := ((mem_support_stageFullPMF M I g₁ g₂ ⟨s, ht⟩ (x, p, c, u)).mp hxpcu).1
      exact hstep s x p c u w (ih (Nat.le_of_succ_le ht) hxpc)

/-- Inductive support-invariant principle along `coordRollout`. -/
lemma coordRollout_support_invariant {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (Inv : (t : ℕ) → (X₀ × X × X) → (Priv t × Priv t) → HistoryPrefix InitComm Incr t → Prop)
    (h0 : ∀ x ∈ M.initStatePMF.support, Inv 0 x (I.initPriv₁ x, I.initPriv₂ x) (I.initComm x))
    (hstep : ∀ t x p c u w, Inv t x p c →
      Inv (t + 1) (M.nextJointState t x u w)
        (I.stepPriv₁ t x p u w, I.stepPriv₂ t x p u w)
        (c, I.stepIncr t x p u w))
    {t : ℕ} (ht : t ≤ T)
    {q : (X₀ × X × X) × (Priv t × Priv t) ×
      HistoryPrefix InitComm Incr t × PrescHistory Priv U t}
    (hq : q ∈ (coordRollout M I d t ht).support) :
    Inv t q.1 q.2.1 q.2.2.1 := by
  induction t with
  | zero =>
      rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨x, hx, rfl⟩
      exact h0 x hx
  | succ s ih =>
      rw [coordRollout_succ_eq_coordStageFullPMF_bind, PMF.mem_support_bind_iff] at hq
      rcases hq with ⟨⟨x, p, c, γs, u⟩, hxpc, hq⟩
      rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨w, -, rfl⟩
      have hprev := ((mem_support_coordStageFullPMF M I d ⟨s, ht⟩ (x, p, c, γs, u)).mp hxpc).1
      exact hstep s x p c u w (ih (Nat.le_of_succ_le ht) hprev)

/-! ### Finite-Horizon Real and Extended-Nonnegative Expected Costs -/

/-- Finite-horizon total expected cost $J(g_1, g_2)$ on finite state and action spaces. -/
noncomputable def expectedCost [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) : ℝ :=
  ∑ t : Fin T, ∑ xu : (X₀ × X × X) × (U × U),
    (stageStateActionPMF M I g₁ g₂ t xu).toReal * M.stageCost t.val xu.1 xu.2

lemma expectedCost_def [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) :
    expectedCost M I g₁ g₂ =
      ∑ t : Fin T, ∑ xu : (X₀ × X × X) × (U × U),
        (stageStateActionPMF M I g₁ g₂ t xu).toReal * M.stageCost t.val xu.1 xu.2 := rfl

/-- Finite-horizon total expected cost $\mathcal{J}(d)$ of a coordination strategy `d` on finite
state and action spaces. -/
noncomputable def coordExpectedCost [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (d : CoordStrategy Priv InitComm Incr U T) : ℝ :=
  ∑ t : Fin T, ∑ xu : (X₀ × X × X) × (U × U),
    (coordStageStateActionPMF M I d t xu).toReal * M.stageCost t.val xu.1 xu.2

lemma coordExpectedCost_def [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (d : CoordStrategy Priv InitComm Incr U T) :
    coordExpectedCost M I d =
      ∑ t : Fin T, ∑ xu : (X₀ × X × X) × (U × U),
        (coordStageStateActionPMF M I d t xu).toReal * M.stageCost t.val xu.1 xu.2 := rfl

lemma expectedCost_eq_of_stageStateActionPMF_eq [Fintype X₀] [Fintype X] [Fintype U]
    {Priv' : ℕ → Type*} {InitComm' : Type v} {Incr' : ℕ → Type v}
    (I' : InfoStructure X₀ X U W₀ W Priv' InitComm' Incr') {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (g₁' g₂' : AgentStrategy Priv' InitComm' Incr' U T)
    (h : ∀ t : Fin T, stageStateActionPMF M I g₁ g₂ t = stageStateActionPMF M I' g₁' g₂' t) :
    expectedCost M I g₁ g₂ = expectedCost M I' g₁' g₂' := by
  simp only [expectedCost_def, h]

lemma expectedCost_eq_coordExpectedCost_of_stageStateActionPMF_eq
    [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (d : CoordStrategy Priv InitComm Incr U T)
    (h : ∀ t : Fin T, stageStateActionPMF M I g₁ g₂ t = coordStageStateActionPMF M I d t) :
    expectedCost M I g₁ g₂ = coordExpectedCost M I d := by
  simp only [expectedCost_def, coordExpectedCost_def, h]

lemma expectedCost_nonneg [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (hcost : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u) :
    0 ≤ expectedCost M I g₁ g₂ :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun xu _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hcost t xu.1 xu.2)

lemma coordExpectedCost_nonneg [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (d : CoordStrategy Priv InitComm Incr U T)
    (hcost : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u) :
    0 ≤ coordExpectedCost M I d :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun xu _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hcost t xu.1 xu.2)

/-- Optimality predicate for symmetric behavioral strategies: $J(g, g) \le J(h, h)$ for every
behavioral strategy $h$. -/
def IsOptimalSymmetric [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (g : AgentStrategy Priv InitComm Incr U T) : Prop :=
  ∀ h : AgentStrategy Priv InitComm Incr U T, expectedCost M I g g ≤ expectedCost M I h h

lemma isOptimalSymmetric_def [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (g : AgentStrategy Priv InitComm Incr U T) :
    IsOptimalSymmetric M I g =
      (∀ h : AgentStrategy Priv InitComm Incr U T, expectedCost M I g g ≤ expectedCost M I h h) :=
  rfl

@[simp, grind =]
lemma isOptimalSymmetric_iff [Fintype X₀] [Fintype X] [Fintype U]
    {M : DecentralizedTeam X₀ X U W₀ W} {I : InfoStructure X₀ X U W₀ W Priv InitComm Incr}
    {T : ℕ} {g : AgentStrategy Priv InitComm Incr U T} :
    IsOptimalSymmetric M I g ↔
      ∀ h : AgentStrategy Priv InitComm Incr U T, expectedCost M I g g ≤ expectedCost M I h h :=
  Iff.rfl

lemma IsOptimalSymmetric.expectedCost_eq [Fintype X₀] [Fintype X] [Fintype U]
    {M : DecentralizedTeam X₀ X U W₀ W} {I : InfoStructure X₀ X U W₀ W Priv InitComm Incr}
    {T : ℕ} {g₁ g₂ : AgentStrategy Priv InitComm Incr U T}
    (hg₁ : IsOptimalSymmetric M I g₁) (hg₂ : IsOptimalSymmetric M I g₂) :
    expectedCost M I g₁ g₁ = expectedCost M I g₂ g₂ :=
  le_antisymm (hg₁ g₂) (hg₂ g₁)

/-- Optimality predicate for coordination strategies: $\mathcal{J}(d) \le \mathcal{J}(d')$ for every
coordination strategy $d'$. -/
def IsOptimalCoord [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (d : CoordStrategy Priv InitComm Incr U T) : Prop :=
  ∀ d' : CoordStrategy Priv InitComm Incr U T, coordExpectedCost M I d ≤ coordExpectedCost M I d'

lemma isOptimalCoord_def [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (d : CoordStrategy Priv InitComm Incr U T) :
    IsOptimalCoord M I d =
      (∀ d' : CoordStrategy Priv InitComm Incr U T,
        coordExpectedCost M I d ≤ coordExpectedCost M I d') := rfl

@[simp, grind =]
lemma isOptimalCoord_iff [Fintype X₀] [Fintype X] [Fintype U]
    {M : DecentralizedTeam X₀ X U W₀ W} {I : InfoStructure X₀ X U W₀ W Priv InitComm Incr}
    {T : ℕ} {d : CoordStrategy Priv InitComm Incr U T} :
    IsOptimalCoord M I d ↔
      ∀ d' : CoordStrategy Priv InitComm Incr U T,
        coordExpectedCost M I d ≤ coordExpectedCost M I d' := Iff.rfl

lemma IsOptimalCoord.coordExpectedCost_eq [Fintype X₀] [Fintype X] [Fintype U]
    {M : DecentralizedTeam X₀ X U W₀ W} {I : InfoStructure X₀ X U W₀ W Priv InitComm Incr}
    {T : ℕ} {d₁ d₂ : CoordStrategy Priv InitComm Incr U T}
    (hd₁ : IsOptimalCoord M I d₁) (hd₂ : IsOptimalCoord M I d₂) :
    coordExpectedCost M I d₁ = coordExpectedCost M I d₂ :=
  le_antisymm (hd₁ d₂) (hd₂ d₁)

/-- General discrete-space expected cost in `ℝ≥0∞`, defined without finiteness assumptions via
countable summation against `ENNReal.ofReal` stage costs. -/
noncomputable def ennrealExpectedCost {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) : ℝ≥0∞ :=
  ∑ t : Fin T, ∑' xu : (X₀ × X × X) × (U × U),
    stageStateActionPMF M I g₁ g₂ t xu * ENNReal.ofReal (M.stageCost t.val xu.1 xu.2)

lemma ennrealExpectedCost_def {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) :
    ennrealExpectedCost M I g₁ g₂ =
      ∑ t : Fin T, ∑' xu : (X₀ × X × X) × (U × U),
        stageStateActionPMF M I g₁ g₂ t xu * ENNReal.ofReal (M.stageCost t.val xu.1 xu.2) := rfl

/-- Optimality predicate for symmetric behavioral strategies on general discrete spaces with respect
to `ennrealExpectedCost`. -/
def IsENNRealOptimalSymmetric {T : ℕ} (g : AgentStrategy Priv InitComm Incr U T) : Prop :=
  ∀ h : AgentStrategy Priv InitComm Incr U T,
    ennrealExpectedCost M I g g ≤ ennrealExpectedCost M I h h

lemma isENNRealOptimalSymmetric_def {T : ℕ} (g : AgentStrategy Priv InitComm Incr U T) :
    IsENNRealOptimalSymmetric M I g =
      (∀ h : AgentStrategy Priv InitComm Incr U T,
        ennrealExpectedCost M I g g ≤ ennrealExpectedCost M I h h) := rfl

@[simp, grind =]
lemma isENNRealOptimalSymmetric_iff {M : DecentralizedTeam X₀ X U W₀ W}
    {I : InfoStructure X₀ X U W₀ W Priv InitComm Incr} {T : ℕ}
    {g : AgentStrategy Priv InitComm Incr U T} :
    IsENNRealOptimalSymmetric M I g ↔
      ∀ h : AgentStrategy Priv InitComm Incr U T,
        ennrealExpectedCost M I g g ≤ ennrealExpectedCost M I h h := Iff.rfl

private lemma tsum_pmf_map_mul {α β : Type*} (μ : PMF α) (f : α → β) (k : β → ℝ≥0∞) :
    (∑' b : β, μ.map f b * k b) = ∑' a : α, μ a * k (f a) := by
  classical
  have h1 : ∀ b : β, μ.map f b * k b = ∑' a : α, if b = f a then μ a * k (f a) else 0 := by
    intro b
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hb; simp [hb]

lemma ennrealExpectedCost_eq_sum_tsum_stageFullPMF {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) :
    ennrealExpectedCost M I g₁ g₂ =
      ∑ t : Fin T, ∑' q : (X₀ × X × X) × (Priv t.val × Priv t.val) ×
          HistoryPrefix InitComm Incr t.val × (U × U),
        stageFullPMF M I g₁ g₂ t q * ENNReal.ofReal (M.stageCost t.val q.1 q.2.2.2) := by
  rw [ennrealExpectedCost_def]
  exact Finset.sum_congr rfl fun t _ ↦
    tsum_pmf_map_mul (stageFullPMF M I g₁ g₂ t) (fun ⟨x, _, _, u⟩ ↦ (x, u))
      (fun xu ↦ ENNReal.ofReal (M.stageCost t.val xu.1 xu.2))

/-- On finite state and action spaces with nonnegative stage costs, `ennrealExpectedCost` equals
`ENNReal.ofReal` of `expectedCost`. -/
lemma ennrealExpectedCost_eq_ofReal [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (hcost : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u) :
    ennrealExpectedCost M I g₁ g₂ = ENNReal.ofReal (expectedCost M I g₁ g₂) := by
  rw [ennrealExpectedCost_def, expectedCost_def, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun xu _ ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((stageStateActionPMF M I g₁ g₂ t).apply_ne_top xu)]
    · intro xu _; exact mul_nonneg ENNReal.toReal_nonneg (hcost t xu.1 xu.2)
  · intro t _
    exact Finset.sum_nonneg fun xu _ ↦ mul_nonneg ENNReal.toReal_nonneg (hcost t xu.1 xu.2)

/-- On finite state and action spaces with nonnegative stage costs, `IsENNRealOptimalSymmetric`
is equivalent to `IsOptimalSymmetric`. -/
lemma isENNRealOptimalSymmetric_iff_isOptimalSymmetric [Fintype X₀] [Fintype X] [Fintype U]
    {T : ℕ} (g : AgentStrategy Priv InitComm Incr U T)
    (hcost : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u) :
    IsENNRealOptimalSymmetric M I g ↔ IsOptimalSymmetric M I g := by
  rw [isENNRealOptimalSymmetric_iff, isOptimalSymmetric_iff]
  refine forall_congr' fun h ↦ ?_
  rw [ennrealExpectedCost_eq_ofReal M I g g hcost, ennrealExpectedCost_eq_ofReal M I h h hcost,
    ENNReal.ofReal_le_ofReal_iff (expectedCost_nonneg M I h h hcost)]

end Rollouts

/-! ### Specific Information Structures (One-Step Delayed, Full Local, Reduced, Aggregate) -/

/-- One-step delayed sharing information structure (`infoP1a`): common information records
$(X^0_{1:t}, U_{1:t-1}, X^{1,2}_{1:t-1})$ and private information is the current local state
$P^i_t = X^i_t$. -/
@[simps]
def infoP1a {X₀ X U : Type u} {W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W) :
    InfoStructure X₀ X U W₀ W (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) where
  initComm x := x.1
  initPriv₁ x := x.2.1
  initPriv₂ x := x.2.2
  stepIncr t x _ u w := (M.stepShared t x.1 u w.1, u, (x.2.1, x.2.2))
  stepPriv₁ t x _ u w := M.stepLocal t x.2.1 x.1 u w.2.1
  stepPriv₂ t x _ u w := M.stepLocal t x.2.2 x.1 u w.2.2

/-- Full local history information structure (`infoP1b`): common information records
$(X^0_{1:t}, U_{1:t-1})$ and private information is the full local state history
$P^i_t = X^i_{1:t}$. -/
@[simps]
def infoP1b {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W) :
    InfoStructure X₀ X U W₀ W (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) where
  initComm x := x.1
  initPriv₁ x := x.2.1
  initPriv₂ x := x.2.2
  stepIncr t x _ u w := (M.stepShared t x.1 u w.1, u)
  stepPriv₁ t x p u w := (p.1, M.stepLocal t x.2.1 x.1 u w.2.1)
  stepPriv₂ t x p u w := (p.2, M.stepLocal t x.2.2 x.1 u w.2.2)

/-- Reduced local history information structure (`infoP1c`): common information records
$(X^0_{1:t}, U_{1:t-1})$ and private information is only the current local state $P^i_t = X^i_t$. -/
@[simps]
def infoP1c {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W) :
    InfoStructure X₀ X U W₀ W (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) where
  initComm x := x.1
  initPriv₁ x := x.2.1
  initPriv₂ x := x.2.2
  stepIncr t x _ u w := (M.stepShared t x.1 u w.1, u)
  stepPriv₁ t x _ u w := M.stepLocal t x.2.1 x.1 u w.2.1
  stepPriv₂ t x _ u w := M.stepLocal t x.2.2 x.1 u w.2.2

/-- Two-agent stochastic team whose shared and local state transitions depend on individual control
actions solely through an aggregation map $a : U \times U \to A$. -/
@[ext]
structure AggregateTeam (X₀ X U A W₀ W : Type*) where
  /-- Initial probability mass function $\alpha^0$ of the shared state. -/
  initShared : PMF X₀
  /-- Initial probability mass function $\alpha$ of each agent's local state. -/
  initLocal : PMF X
  /-- Probability mass function $p^0_W$ of the shared disturbance. -/
  distShared : PMF W₀
  /-- Probability mass function $p_W$ of each agent's local disturbance. -/
  distLocal : PMF W
  /-- Action aggregation function $a(u^1_t, u^2_t)$. -/
  agg : U × U → A
  /-- Shared state transition function governed by the aggregate action $A_t$. -/
  stepShared : ℕ → X₀ → A → W₀ → X₀
  /-- Local state transition function governed by the aggregate action $A_t$. -/
  stepLocal : ℕ → X → X₀ → A → W → X
  /-- Stage cost function $k_t(x_t, u_t)$. -/
  stageCost : ℕ → (X₀ × X × X) → U × U → ℝ

/-- Views an `AggregateTeam` as a `DecentralizedTeam` by composing state dynamics with `M.agg`. -/
@[simps]
def AggregateTeam.toTeam {X₀ X U A W₀ W : Type*} (M : AggregateTeam X₀ X U A W₀ W) :
    DecentralizedTeam X₀ X U W₀ W where
  initShared := M.initShared
  initLocal := M.initLocal
  distShared := M.distShared
  distLocal := M.distLocal
  stepShared t x₀ u w₀ := M.stepShared t x₀ (M.agg u) w₀
  stepLocal t x x₀ u w := M.stepLocal t x x₀ (M.agg u) w
  stageCost := M.stageCost

/-- Aggregate action sharing information structure (`infoP1d`): common information records
$(X^0_{1:t}, A_{1:t-1})$ and private information is the current local state $P^i_t = X^i_t$. -/
@[simps]
def infoP1d {X₀ A : Type u} {X U W₀ W : Type*} (M : AggregateTeam X₀ X U A W₀ W) :
    InfoStructure X₀ X U W₀ W (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) where
  initComm x := x.1
  initPriv₁ x := x.2.1
  initPriv₂ x := x.2.2
  stepIncr t x _ u w := (M.stepShared t x.1 (M.agg u) w.1, M.agg u)
  stepPriv₁ t x _ u w := M.stepLocal t x.2.1 x.1 (M.agg u) w.2.1
  stepPriv₂ t x _ u w := M.stepLocal t x.2.2 x.1 (M.agg u) w.2.2

/-- Along the `rollout` support of `infoP1a`, private observations equal current local states and
`currentShared` equals the current shared state. -/
lemma mem_support_rollout_infoP1a_eq {X₀ X U : Type u} {W₀ W : Type*}
    (M : DecentralizedTeam X₀ X U W₀ W) {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    {t : ℕ} (ht : t ≤ T)
    {q : (X₀ × X × X) × (X × X) × HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t}
    (hq : q ∈ (rollout M (infoP1a M) g₁ g₂ t ht).support) :
    q.2.1.1 = q.1.2.1 ∧ q.2.1.2 = q.1.2.2 ∧ currentShared q.2.2 = q.1.1 :=
  rollout_support_invariant M (infoP1a M) g₁ g₂
    (fun _ x p c ↦ p.1 = x.2.1 ∧ p.2 = x.2.2 ∧ currentShared c = x.1)
    (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) ht hq

/-- Along the `rollout` support of `infoP1b`, `currentLocal` of each agent's private local history
equals its current local state and `currentShared` equals the current shared state. -/
lemma mem_support_rollout_infoP1b_currentLocal {X₀ U : Type u} {X W₀ W : Type*}
    (M : DecentralizedTeam X₀ X U W₀ W) {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    {t : ℕ} (ht : t ≤ T)
    {q : (X₀ × X × X) × (LocalHistory X t × LocalHistory X t) ×
      HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t}
    (hq : q ∈ (rollout M (infoP1b M) g₁ g₂ t ht).support) :
    currentLocal q.2.1.1 = q.1.2.1 ∧
      currentLocal q.2.1.2 = q.1.2.2 ∧
      currentShared q.2.2 = q.1.1 :=
  rollout_support_invariant M (infoP1b M) g₁ g₂
    (fun _ x p c ↦ currentLocal p.1 = x.2.1 ∧ currentLocal p.2 = x.2.2 ∧ currentShared c = x.1)
    (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) ht hq

/-- Along the `rollout` support of `infoP1c`, private observations equal current local states and
`currentShared` equals the current shared state. -/
lemma mem_support_rollout_infoP1c_eq {X₀ U : Type u} {X W₀ W : Type*}
    (M : DecentralizedTeam X₀ X U W₀ W) {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    {t : ℕ} (ht : t ≤ T)
    {q : (X₀ × X × X) × (X × X) × HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t}
    (hq : q ∈ (rollout M (infoP1c M) g₁ g₂ t ht).support) :
    q.2.1.1 = q.1.2.1 ∧ q.2.1.2 = q.1.2.2 ∧ currentShared q.2.2 = q.1.1 :=
  rollout_support_invariant M (infoP1c M) g₁ g₂
    (fun _ x p c ↦ p.1 = x.2.1 ∧ p.2 = x.2.2 ∧ currentShared c = x.1)
    (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) ht hq

/-- Along the `rollout` support of `M.toTeam` under `infoP1d M`, private observations equal current
local states and `currentShared` equals the current shared state. -/
lemma mem_support_rollout_infoP1d_eq {X₀ A : Type u} {X U W₀ W : Type*}
    (M : AggregateTeam X₀ X U A W₀ W) {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × A) U T)
    {t : ℕ} (ht : t ≤ T)
    {q : (X₀ × X × X) × (X × X) × HistoryPrefix X₀ (fun _ ↦ X₀ × A) t}
    (hq : q ∈ (rollout M.toTeam (infoP1d M) g₁ g₂ t ht).support) :
    q.2.1.1 = q.1.2.1 ∧ q.2.1.2 = q.1.2.2 ∧ currentShared q.2.2 = q.1.1 :=
  rollout_support_invariant M.toTeam (infoP1d M) g₁ g₂
    (fun _ x p c ↦ p.1 = x.2.1 ∧ p.2 = x.2.2 ∧ currentShared c = x.1)
    (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) ht hq

/-! ### Compactness, Continuity, and Existence of Optimal Symmetric Strategies -/

/-- Behavioral strategy valued in the standard simplex `Convexity.StdSimplex ℝ U`, equipping the
strategy space with its product topology. -/
abbrev SimplexStrategy (Priv : ℕ → Type*) (InitComm : Type u) (Incr : ℕ → Type u)
    (U : Type*) (T : ℕ) : Type _ :=
  (t : Fin T) → Priv t.val → HistoryPrefix InitComm Incr t.val → Convexity.StdSimplex ℝ U

/-- When the action space `U` is finite, `SimplexStrategy` is a compact topological space. -/
theorem compactSpace_simplexStrategy (Priv : ℕ → Type*) (InitComm : Type u)
    (Incr : ℕ → Type u) (U : Type*) [Finite U] (T : ℕ) :
    CompactSpace (SimplexStrategy Priv InitComm Incr U T) :=
  inferInstance

/-- Canonical equivalence between `Convexity.StdSimplex ℝ U` and `PMF U` on a finite type `U`. -/
noncomputable def stdSimplexEquivPMF (U : Type*) [Fintype U] :
    Convexity.StdSimplex ℝ U ≃ PMF U where
  toFun s :=
    ProbabilityTheory.probDistEquivPMF U ⟨⇑s.weights, ProbabilityTheory.isProbDist_weights s⟩
  invFun P :=
    { weights := Finsupp.equivFunOnFinite.symm P.toProbDist
      nonneg := fun u ↦ by simp
      total := by simp [Finsupp.sum_fintype] }
  left_inv s := by
    ext u
    simp
  right_inv P := by
    have hsub :
        (⟨⇑(Finsupp.equivFunOnFinite.symm P.toProbDist),
          ProbabilityTheory.isProbDist_weights
            { weights := Finsupp.equivFunOnFinite.symm P.toProbDist
              nonneg := fun u ↦ by simp
              total := by simp [Finsupp.sum_fintype] }⟩ :
          {p : U → ℝ // ProbabilityTheory.IsProbDist p}) =
        (ProbabilityTheory.probDistEquivPMF U).symm P := by
      ext u; simp
    exact (congrArg (ProbabilityTheory.probDistEquivPMF U) hsub).trans
      ((ProbabilityTheory.probDistEquivPMF U).apply_symm_apply P)

/-- Canonical equivalence between `SimplexStrategy` and `AgentStrategy` on a finite action space
`U`. -/
noncomputable def simplexStrategyEquiv {Priv : ℕ → Type*} {InitComm : Type u}
    {Incr : ℕ → Type u} {U : Type*} [Fintype U] {T : ℕ} :
    SimplexStrategy Priv InitComm Incr U T ≃ AgentStrategy Priv InitComm Incr U T :=
  Equiv.piCongrRight fun _ ↦
    Equiv.piCongrRight fun _ ↦
      Equiv.piCongrRight fun _ ↦ stdSimplexEquivPMF U

@[simp, grind =]
lemma simplexStrategyEquiv_apply {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    {U : Type*} [Fintype U] {T : ℕ} (σ : SimplexStrategy Priv InitComm Incr U T)
    (t : Fin T) (p : Priv t.val) (c : HistoryPrefix InitComm Incr t.val) (u : U) :
    simplexStrategyEquiv σ t p c u = ENNReal.ofReal ((σ t p c).weights u) := by
  simp [simplexStrategyEquiv, stdSimplexEquivPMF]

@[grind =]
lemma toReal_simplexStrategyEquiv_apply {Priv : ℕ → Type*} {InitComm : Type u}
    {Incr : ℕ → Type u} {U : Type*} [Fintype U] {T : ℕ}
    (σ : SimplexStrategy Priv InitComm Incr U T)
    (t : Fin T) (p : Priv t.val) (c : HistoryPrefix InitComm Incr t.val) (u : U) :
    (simplexStrategyEquiv σ t p c u).toReal = (σ t p c).weights u := by
  rw [simplexStrategyEquiv_apply, ENNReal.toReal_ofReal ((σ t p c).weights_nonneg u)]

@[simp, grind =]
lemma weights_simplexStrategyEquiv_symm_apply {Priv : ℕ → Type*} {InitComm : Type u}
    {Incr : ℕ → Type u} {U : Type*} [Fintype U] {T : ℕ}
    (g : AgentStrategy Priv InitComm Incr U T)
    (t : Fin T) (p : Priv t.val) (c : HistoryPrefix InitComm Incr t.val) (u : U) :
    ((simplexStrategyEquiv.symm g) t p c).weights u = (g t p c u).toReal := by
  simp [simplexStrategyEquiv, stdSimplexEquivPMF]

private lemma continuous_simplexStrategy_weights {Priv : ℕ → Type*} {InitComm : Type u}
    {Incr : ℕ → Type u} {U : Type*} {T : ℕ}
    (t : Fin T) (p : Priv t.val) (c : HistoryPrefix InitComm Incr t.val) (u : U) :
    Continuous (fun σ : SimplexStrategy Priv InitComm Incr U T ↦ (σ t p c).weights u) :=
  (Convexity.StdSimplex.continuous_weights_apply ℝ u).comp
    ((continuous_apply c).comp ((continuous_apply p).comp (continuous_apply t)))

private lemma toReal_pmf_bind_fintype {α β : Type*} [Fintype α] (μ : PMF α) (f : α → PMF β)
    (b : β) :
    ((μ.bind f) b).toReal = ∑ a : α, (μ a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _; exact ENNReal.mul_ne_top (μ.apply_ne_top a) ((f a).apply_ne_top b)

private lemma continuous_toReal_rollout_sym {X₀ X U W₀ W : Type*} [Finite X₀] [Finite X]
    [Fintype U] {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    [∀ t, Finite (Priv t)] [Finite InitComm] [∀ t, Finite (Incr t)]
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    {T : ℕ} (t : ℕ) (ht : t ≤ T)
    (y : (X₀ × X × X) × (Priv t × Priv t) × HistoryPrefix InitComm Incr t) :
    Continuous (fun σ : SimplexStrategy Priv InitComm Incr U T ↦
      (rollout M I (simplexStrategyEquiv σ) (simplexStrategyEquiv σ) t ht y).toReal) := by
  classical
  have hX₀ : Fintype X₀ := Fintype.ofFinite X₀
  have hX : Fintype X := Fintype.ofFinite X
  have hPriv : ∀ s, Fintype (Priv s) := fun s ↦ Fintype.ofFinite (Priv s)
  have hInit : Fintype InitComm := Fintype.ofFinite InitComm
  have hIncr : ∀ s, Fintype (Incr s) := fun s ↦ Fintype.ofFinite (Incr s)
  induction t with
  | zero =>
      simpa only [rollout_zero] using continuous_const
  | succ s ih =>
      have hrewrite :
          (fun σ : SimplexStrategy Priv InitComm Incr U T ↦
            (rollout M I (simplexStrategyEquiv σ) (simplexStrategyEquiv σ) (s + 1) ht y).toReal) =
          fun σ ↦
            ∑ xpc : (X₀ × X × X) × (Priv s × Priv s) × HistoryPrefix InitComm Incr s,
              (rollout M I (simplexStrategyEquiv σ) (simplexStrategyEquiv σ) s
                (Nat.le_of_succ_le ht) xpc).toReal *
                ∑ u₁ : U, ((σ ⟨s, ht⟩ xpc.2.1.1 xpc.2.2).weights u₁) *
                  ∑ u₂ : U, ((σ ⟨s, ht⟩ xpc.2.1.2 xpc.2.2).weights u₂) *
                    ((M.distPMF.map fun w ↦
                      (M.nextJointState s xpc.1 (u₁, u₂) w,
                       (I.stepPriv₁ s xpc.1 xpc.2.1 (u₁, u₂) w,
                        I.stepPriv₂ s xpc.1 xpc.2.1 (u₁, u₂) w),
                       (xpc.2.2, I.stepIncr s xpc.1 xpc.2.1 (u₁, u₂) w))) y).toReal := by
        ext σ
        rw [rollout_succ, toReal_pmf_bind_fintype]
        refine Finset.sum_congr rfl fun ⟨x, p, c⟩ _ ↦ ?_
        rw [toReal_pmf_bind_fintype]
        congr 1
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [toReal_simplexStrategyEquiv_apply, toReal_pmf_bind_fintype]
        congr 1
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [toReal_simplexStrategyEquiv_apply]
      rw [hrewrite]
      refine continuous_finsetSum (M := ℝ) _ fun xpc _ ↦ (ih (Nat.le_of_succ_le ht) xpc).mul ?_
      refine continuous_finsetSum (M := ℝ) _ fun u₁ _ ↦
        (continuous_simplexStrategy_weights ⟨s, ht⟩ xpc.2.1.1 xpc.2.2 u₁).mul ?_
      refine continuous_finsetSum (M := ℝ) _ fun u₂ _ ↦
        (continuous_simplexStrategy_weights ⟨s, ht⟩ xpc.2.1.2 xpc.2.2 u₂).mul continuous_const

/-- On finite state, action, private-information, and common-information spaces, the symmetric
expected cost $J(g, g)$ is continuous on `SimplexStrategy`. -/
theorem continuous_expectedCost_sym {X₀ X U W₀ W : Type*} [Fintype X₀] [Fintype X] [Fintype U]
    {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    [∀ t, Finite (Priv t)] [Finite InitComm] [∀ t, Finite (Incr t)]
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    {T : ℕ} :
    Continuous (fun σ : SimplexStrategy Priv InitComm Incr U T ↦
      expectedCost M I (simplexStrategyEquiv σ) (simplexStrategyEquiv σ)) := by
  classical
  have hPriv : ∀ s, Fintype (Priv s) := fun s ↦ Fintype.ofFinite (Priv s)
  have hInit : Fintype InitComm := Fintype.ofFinite InitComm
  have hIncr : ∀ s, Fintype (Incr s) := fun s ↦ Fintype.ofFinite (Incr s)
  simp only [expectedCost_def, toReal_stageStateActionPMF_apply_fintype, stageFullPMF_apply,
    ENNReal.toReal_mul, toReal_simplexStrategyEquiv_apply]
  refine continuous_finsetSum (M := ℝ) _ fun t _ ↦
    continuous_finsetSum (M := ℝ) _ fun xu _ ↦ ?_
  refine (continuous_finsetSum (M := ℝ) _ fun p _ ↦
    continuous_finsetSum (M := ℝ) _ fun c _ ↦ ?_).mul continuous_const
  exact ((continuous_toReal_rollout_sym M I t.val (Nat.le_of_lt t.isLt) (xu.1, p, c)).mul
    (continuous_simplexStrategy_weights t p.1 c xu.2.1)).mul
    (continuous_simplexStrategy_weights t p.2 c xu.2.2)

/-- Existence of an optimal symmetric strategy when the state, action, private-information, and
common-information spaces are finite and the action space is nonempty. -/
theorem exists_isOptimalSymmetric {X₀ X U W₀ W : Type*} [Fintype X₀] [Fintype X] [Fintype U]
    [Nonempty U] {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    [∀ t, Finite (Priv t)] [Finite InitComm] [∀ t, Finite (Incr t)]
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    {T : ℕ} :
    ∃ g : AgentStrategy Priv InitComm Incr U T, IsOptimalSymmetric M I g := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hne : (Set.univ : Set (SimplexStrategy Priv InitComm Incr U T)).Nonempty :=
    ⟨fun _ _ _ ↦ Convexity.StdSimplex.single u₀, Set.mem_univ _⟩
  obtain ⟨σ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn hne
    (continuous_expectedCost_sym M I).continuousOn
  refine ⟨simplexStrategyEquiv σ₀, fun h ↦ ?_⟩
  simpa using hmin (Set.mem_univ (simplexStrategyEquiv.symm h))

/-! ### Benefit of Randomization in Symmetric Team Strategies -/

/-- One-stage two-agent binary-action team with deterministic singleton states and collision cost
$\mathbf{1}_{\{U^1_1 = U^2_1\}}$. -/
@[simps]
noncomputable def example1Team : DecentralizedTeam Unit Unit (Fin 2) Unit Unit where
  initShared := PMF.pure ()
  initLocal := PMF.pure ()
  distShared := PMF.pure ()
  distLocal := PMF.pure ()
  stepShared _ _ _ _ := ()
  stepLocal _ _ _ _ _ := ()
  stageCost _ _ u := if u.1 = u.2 then 1 else 0

/-- Closed-form symmetric expected cost in `example1Team` under `infoP1c` for any behavioral
strategy `g`. -/
lemma example1_expectedCost_sym
    (g : AgentStrategy (fun _ ↦ Unit) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 1) :
    expectedCost example1Team (infoP1c example1Team) g g =
      (g 0 () () 0).toReal ^ 2 + (g 0 () () 1).toReal ^ 2 := by
  have hroll :
      (rollout example1Team (infoP1c example1Team) g g 0 (Nat.zero_le 1)
        (((), (), ()), ((), ()), ())).toReal = 1 := by
    rw [rollout_zero, PMF.map_apply, tsum_fintype]
    simp
  rw [expectedCost_def, Fin.sum_univ_one]
  simp only [toReal_stageStateActionPMF_apply_fintype, stageFullPMF_apply, ENNReal.toReal_mul,
    example1Team_stageCost]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two]
  change
    (rollout example1Team (infoP1c example1Team) g g 0 (Nat.zero_le 1)
          (((), (), ()), ((), ()), ())).toReal *
        (g 0 () () 0).toReal * (g 0 () () 0).toReal * (if (0 : Fin 2) = 0 then 1 else 0) +
      (rollout example1Team (infoP1c example1Team) g g 0 (Nat.zero_le 1)
          (((), (), ()), ((), ()), ())).toReal *
        (g 0 () () 0).toReal * (g 0 () () 1).toReal * (if (0 : Fin 2) = 1 then 1 else 0) +
      ((rollout example1Team (infoP1c example1Team) g g 0 (Nat.zero_le 1)
          (((), (), ()), ((), ()), ())).toReal *
        (g 0 () () 1).toReal * (g 0 () () 0).toReal * (if (1 : Fin 2) = 0 then 1 else 0) +
      (rollout example1Team (infoP1c example1Team) g g 0 (Nat.zero_le 1)
          (((), (), ()), ((), ()), ())).toReal *
        (g 0 () () 1).toReal * (g 0 () () 1).toReal * (if (1 : Fin 2) = 1 then 1 else 0)) =
      (g 0 () () 0).toReal ^ 2 + (g 0 () () 1).toReal ^ 2
  rw [hroll]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  ring

/-- Every deterministic symmetric strategy in `example1Team` under `infoP1c` incurs expected cost
$1$. -/
theorem example1_expectedCost_of_isDeterministic
    {g : AgentStrategy (fun _ ↦ Unit) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 1}
    (hg : IsDeterministicStrategy g) :
    expectedCost example1Team (infoP1c example1Team) g g = 1 := by
  obtain ⟨u, hu⟩ := hg 0 () ()
  rw [example1_expectedCost_sym, hu]
  fin_cases u <;> simp

/-- Randomized strategy in `example1Team` selecting action $1$ with probability $p$ and action $0$
with probability $1 - p$. -/
noncomputable def example1RandStrategy (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    AgentStrategy (fun _ ↦ Unit) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 1 :=
  fun _ _ _ ↦
    (ProbabilityTheory.isProbDist_binaryPrior (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)).toPMF

lemma example1RandStrategy_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    example1RandStrategy p hp0 hp1 =
      fun _ _ _ ↦
        (ProbabilityTheory.isProbDist_binaryPrior (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)).toPMF :=
  rfl

@[simp, grind =]
lemma toReal_example1RandStrategy_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : Fin 1) (x : Unit) (c : HistoryPrefix Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) t.val) :
    (example1RandStrategy p hp0 hp1 t x c 0).toReal = 1 - p := by
  rw [example1RandStrategy_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply,
    ProbabilityTheory.binaryPrior_zero]

@[simp, grind =]
lemma toReal_example1RandStrategy_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : Fin 1) (x : Unit) (c : HistoryPrefix Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) t.val) :
    (example1RandStrategy p hp0 hp1 t x c 1).toReal = p := by
  rw [example1RandStrategy_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply,
    ProbabilityTheory.binaryPrior_one]
  ring

/-- Under the symmetric randomized strategy with parameter $p \in [0, 1]$, the expected cost in
`example1Team` equals $p^2 + (1 - p)^2$. -/
theorem example1_expectedCost_rand (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedCost example1Team (infoP1c example1Team)
      (example1RandStrategy p hp0 hp1) (example1RandStrategy p hp0 hp1) =
      p ^ 2 + (1 - p) ^ 2 := by
  rw [example1_expectedCost_sym, toReal_example1RandStrategy_zero, toReal_example1RandStrategy_one]
  ring

/-- Uniform randomization ($p = 1/2$) achieves expected cost $1/2$ in `example1Team`. -/
theorem example1_expectedCost_half :
    expectedCost example1Team (infoP1c example1Team)
      (example1RandStrategy (1 / 2) (by norm_num) (by norm_num))
      (example1RandStrategy (1 / 2) (by norm_num) (by norm_num)) = 1 / 2 := by
  rw [example1_expectedCost_rand]
  norm_num

/-- Uniform randomization strictly outperforms every deterministic symmetric strategy in
`example1Team`. -/
theorem example1_rand_strictly_beats_deterministic
    {g : AgentStrategy (fun _ ↦ Unit) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 1}
    (hg : IsDeterministicStrategy g) :
    expectedCost example1Team (infoP1c example1Team)
      (example1RandStrategy (1 / 2) (by norm_num) (by norm_num))
      (example1RandStrategy (1 / 2) (by norm_num) (by norm_num)) <
      expectedCost example1Team (infoP1c example1Team) g g := by
  rw [example1_expectedCost_half, example1_expectedCost_of_isDeterministic hg]
  norm_num

/-- Uniform randomization ($p = 1/2$) is an optimal symmetric strategy in `example1Team` among all
behavioral strategies. -/
theorem example1_isOptimalSymmetric_half :
    IsOptimalSymmetric example1Team (infoP1c example1Team)
      (example1RandStrategy (1 / 2) (by norm_num) (by norm_num)) := by
  intro h
  rw [example1_expectedCost_half, example1_expectedCost_sym]
  have hsum : (h 0 () () 0).toReal + (h 0 () () 1).toReal = 1 := by
    rw [← Fin.sum_univ_two fun u ↦ (h 0 () () u).toReal]
    exact (h 0 () ()).sum_toReal_eq_one
  nlinarith [sq_nonneg ((h 0 () () 0).toReal - 1 / 2)]

end Papers.arxiv_2307_07150
