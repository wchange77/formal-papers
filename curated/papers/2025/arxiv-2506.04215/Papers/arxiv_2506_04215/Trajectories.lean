module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex DeWeese, Guannan Qu, "Thinking Beyond
   Visibility: A Near-Optimal Policy Framework for Locally Interdependent Multi-Agent MDPs",
   arXiv:2506.04215 (v1), https://arxiv.org/abs/2506.04215. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04215.Defs
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Trajectories, Communication Histories, Decentralized Policies, and Infinite-Horizon Values

Execution trajectory prefixes $\tau^t$, local movement trajectories, transitive communication
histories $I(\tau^t, z)$, stationary and non-Markovian group-decentralized policies, infinite
horizon discounted values $V^\pi(s)$, and canonical equivalence with Banach fixed-point MDP values
(`ProbabilityTheory.randPolicyValue` and `ProbabilityTheory.optValue`) for `arXiv:2506.04215v1`
(Section 2.1) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04215.IsLocalMovementTraj`, `TrajectoryPrefix`, `IsCommChain`,
  `infoHistory`: unit-speed movement trajectories, execution prefixes $\tau^t$, and transitive
  communication history $I(\tau^t, z)$.
- `Papers.arxiv_2506_04215.StationaryPolicy`, `NonMarkovPolicy`, `NonMarkovPolicy.ofStationary`,
  `IsGroupDecentralizedStationary`, `IsGroupDecentralizedNonMarkov`: stationary and history-based
  group-decentralized policy classes.
- `Papers.arxiv_2506_04215.GeneralizedLIMDP.trajPrefixPMF`, `expectedStepReward`,
  `nonMarkovValue`, `stationaryValue`, `optJointValue`, `optJointPolicy`,
  `nonMarkovValue_ofStationary`: rollout distributions, infinite-horizon discounted values, and
  canonical equivalence with `ProbabilityTheory.randPolicyValue` and `ProbabilityTheory.optValue`.

## Source correspondence

- Section 2.1 (`main.tex:157-169`): `TrajectoryPrefix`, `IsCommChain`, `infoHistory`,
  `IsGroupDecentralizedStationary`, `IsGroupDecentralizedNonMarkov`,
  `GeneralizedLIMDP.nonMarkovValue`, `GeneralizedLIMDP.optJointValue`.
- Appendix F.1 (`appendix.tex:454, 563`): `IsLocalMovementTraj`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_04215

/-! ### Local Movement Trajectories and Execution Prefixes -/

section PrefixCarriers

variable {N X : Type*} {Y A : N → Type*}

/-- Local movement trajectory $(s(0), \dots, s(\mathcal T))$ obeying the unit-speed constraint
$d(s_i(t), s_i(t + 1)) \le 1$ for all $t < \mathcal T$ and $i \in \mathcal N$
(`appendix.tex:454, 563`). -/
def IsLocalMovementTraj [PseudoMetricSpace X] (T : ℕ) (s : ℕ → JointState X Y) : Prop :=
  ∀ t < T, ∀ i : N, stateDist (s t i) (s (t + 1) i) ≤ 1

lemma isLocalMovementTraj_iff [PseudoMetricSpace X] {T : ℕ} {s : ℕ → JointState X Y} :
    IsLocalMovementTraj T s ↔ ∀ t < T, ∀ i : N, stateDist (s t i) (s (t + 1) i) ≤ 1 := Iff.rfl

/-- Finite execution trajectory prefix $\tau^t = (s(0), a(0), \dots, a(t-1), s(t))$ up to time $t$
(`main.tex:160`). -/
@[ext]
structure TrajectoryPrefix (N : Type*) (X : Type*) (Y A : N → Type*) (t : ℕ) where
  /-- Visited joint states $s(0), \dots, s(t)$. -/
  states : Fin (t + 1) → JointState X Y
  /-- Executed joint actions $a(0), \dots, a(t - 1)$. -/
  actions : Fin t → JointAction A

instance [Fintype N] [Fintype X] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] (t : ℕ) :
    Fintype (TrajectoryPrefix N X Y A t) := by
  let _ := Classical.typeDecidableEq N
  exact Fintype.ofEquiv ((Fin (t + 1) → JointState X Y) × (Fin t → JointAction A))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun τ ↦ (τ.states, τ.actions)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Initial prefix $\tau^0$ at $s_0$. -/
def TrajectoryPrefix.initial (s₀ : JointState X Y) : TrajectoryPrefix N X Y A 0 where
  states _ := s₀
  actions i := Fin.elim0 i

@[simp]
lemma TrajectoryPrefix.states_initial (s₀ : JointState X Y) (i : Fin 1) :
    (TrajectoryPrefix.initial (A := A) s₀).states i = s₀ := by rfl

/-- Current state $s(t)$ at the end of $\tau^t$. -/
def TrajectoryPrefix.currentState {t : ℕ} (τ : TrajectoryPrefix N X Y A t) : JointState X Y :=
  τ.states (Fin.last t)

lemma TrajectoryPrefix.currentState_def {t : ℕ} (τ : TrajectoryPrefix N X Y A t) :
    τ.currentState = τ.states (Fin.last t) := by rfl

@[simp]
lemma TrajectoryPrefix.currentState_initial (s₀ : JointState X Y) :
    (TrajectoryPrefix.initial (A := A) s₀).currentState = s₀ := by rfl

/-- Appending $(a, s')$ to $\tau^t$ to form $\tau^{t+1}$. -/
def TrajectoryPrefix.snoc {t : ℕ} (τ : TrajectoryPrefix N X Y A t)
    (a : JointAction A) (s' : JointState X Y) : TrajectoryPrefix N X Y A (t + 1) where
  states := Fin.snoc τ.states s'
  actions := Fin.snoc τ.actions a

@[simp]
lemma TrajectoryPrefix.states_snoc_castSucc {t : ℕ} (τ : TrajectoryPrefix N X Y A t)
    (a : JointAction A) (s' : JointState X Y) (i : Fin (t + 1)) :
    (τ.snoc a s').states i.castSucc = τ.states i := by
  simp [TrajectoryPrefix.snoc]

@[simp]
lemma TrajectoryPrefix.states_snoc_last {t : ℕ} (τ : TrajectoryPrefix N X Y A t)
    (a : JointAction A) (s' : JointState X Y) :
    (τ.snoc a s').states (Fin.last (t + 1)) = s' := by
  simp [TrajectoryPrefix.snoc]

@[simp]
lemma TrajectoryPrefix.actions_snoc_castSucc {t : ℕ} (τ : TrajectoryPrefix N X Y A t)
    (a : JointAction A) (s' : JointState X Y) (i : Fin t) :
    (τ.snoc a s').actions i.castSucc = τ.actions i := by
  simp [TrajectoryPrefix.snoc]

@[simp]
lemma TrajectoryPrefix.actions_snoc_last {t : ℕ} (τ : TrajectoryPrefix N X Y A t)
    (a : JointAction A) (s' : JointState X Y) :
    (τ.snoc a s').actions (Fin.last t) = a := by
  simp [TrajectoryPrefix.snoc]

@[simp]
lemma TrajectoryPrefix.currentState_snoc {t : ℕ} (τ : TrajectoryPrefix N X Y A t)
    (a : JointAction A) (s' : JointState X Y) :
    (τ.snoc a s').currentState = s' := by
  simp [TrajectoryPrefix.currentState, TrajectoryPrefix.snoc]

/-- Truncating $\tau^t$ to an earlier horizon $t' \le t$. -/
def TrajectoryPrefix.truncate {t t' : ℕ} (h : t' ≤ t) (τ : TrajectoryPrefix N X Y A t) :
    TrajectoryPrefix N X Y A t' where
  states i := τ.states ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩
  actions i := τ.actions ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩

@[simp]
lemma TrajectoryPrefix.states_truncate {t t' : ℕ} (h : t' ≤ t)
    (τ : TrajectoryPrefix N X Y A t) (i : Fin (t' + 1)) :
    (τ.truncate h).states i = τ.states ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩ := by
  rfl

@[simp]
lemma TrajectoryPrefix.actions_truncate {t t' : ℕ} (h : t' ≤ t)
    (τ : TrajectoryPrefix N X Y A t) (i : Fin t') :
    (τ.truncate h).actions i = τ.actions ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ := by
  rfl

/-- Observed communication-group state $(z', s_{z'})$ (`main.tex:160`). -/
abbrev GroupObs (N : Type*) (X : Type*) (Y : N → Type*) : Type _ :=
  Σ z : Finset N, GroupState X Y z

/-- Stationary randomized policy $\pi : \mathcal S \to \Delta(\mathcal A)$. -/
abbrev StationaryPolicy (N : Type*) (X : Type*) (Y A : N → Type*) : Type _ :=
  JointState X Y → PMF (JointAction A)

/-- Non-Markovian randomized policy $\pi_t(\cdot \mid \tau^t)$. -/
abbrev NonMarkovPolicy (N : Type*) (X : Type*) (Y A : N → Type*) : Type _ :=
  ∀ t : ℕ, TrajectoryPrefix N X Y A t → PMF (JointAction A)

/-- Embedding a stationary policy as a memoryless `NonMarkovPolicy`. -/
def NonMarkovPolicy.ofStationary (π : StationaryPolicy N X Y A) : NonMarkovPolicy N X Y A :=
  fun _ τ ↦ π τ.currentState

@[simp]
lemma NonMarkovPolicy.ofStationary_apply (π : StationaryPolicy N X Y A) (t : ℕ)
    (τ : TrajectoryPrefix N X Y A t) :
    NonMarkovPolicy.ofStationary π t τ = π τ.currentState := by rfl

end PrefixCarriers

/-! ### Transitive Communication Histories $I(\tau^t, z)$ and Group Decentralized Policies -/

section CommunicationHistory

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}

/-- Overlapping communication chain from $(t', z')$ to $(t, z)$ along $\tau^t$ at visibility $V$
(`main.tex:160`). -/
def IsCommChain (V : ℝ) {t : ℕ} (τ : TrajectoryPrefix N X Y A t)
    (t' : ℕ) (ht' : t' ≤ t) (z' z : Finset N) : Prop :=
  ∃ chain : ∀ u : ℕ, t' ≤ u → u ≤ t → Finset N,
    chain t' le_rfl ht' = z' ∧
    chain t ht' le_rfl = z ∧
    (∀ (u : ℕ) (hu₁ : t' ≤ u) (hu₂ : u ≤ t),
      chain u hu₁ hu₂ ∈
        (distPartition V (τ.states ⟨u, Nat.lt_succ_of_le hu₂⟩)).parts) ∧
    (∀ (u : ℕ) (hu₁ : t' ≤ u) (hu₂ : u < t),
      (chain u hu₁ hu₂.le ∩ chain (u + 1) (Nat.le_succ_of_le hu₁) hu₂).Nonempty)

lemma isCommChain_iff (V : ℝ) {t : ℕ} (τ : TrajectoryPrefix N X Y A t)
    (t' : ℕ) (ht' : t' ≤ t) (z' z : Finset N) :
    IsCommChain V τ t' ht' z' z ↔
      ∃ chain : ∀ u : ℕ, t' ≤ u → u ≤ t → Finset N,
        chain t' le_rfl ht' = z' ∧
        chain t ht' le_rfl = z ∧
        (∀ (u : ℕ) (hu₁ : t' ≤ u) (hu₂ : u ≤ t),
          chain u hu₁ hu₂ ∈
            (distPartition V (τ.states ⟨u, Nat.lt_succ_of_le hu₂⟩)).parts) ∧
        (∀ (u : ℕ) (hu₁ : t' ≤ u) (hu₂ : u < t),
          (chain u hu₁ hu₂.le ∩ chain (u + 1) (Nat.le_succ_of_le hu₁) hu₂).Nonempty) := Iff.rfl

/-- Transitive past observation set $I(\tau^t, z)$ available to group $z$ at step $t$
(`main.tex:160`). -/
def infoHistory (V : ℝ) {t : ℕ} (τ : TrajectoryPrefix N X Y A t) (z : Finset N) :
    Set (GroupObs N X Y × ℕ) :=
  { obs | ∃ (t' : ℕ) (ht' : t' ≤ t) (z' : Finset N),
      IsCommChain V τ t' ht' z' z ∧
      obs = (⟨z', restrictState z' (τ.states ⟨t', Nat.lt_succ_of_le ht'⟩)⟩, t') }

lemma mem_infoHistory_iff {V : ℝ} {t : ℕ} {τ : TrajectoryPrefix N X Y A t} {z : Finset N}
    {obs : GroupObs N X Y × ℕ} :
    obs ∈ infoHistory V τ z ↔
      ∃ (t' : ℕ) (ht' : t' ≤ t) (z' : Finset N),
        IsCommChain V τ t' ht' z' z ∧
        obs = (⟨z', restrictState z' (τ.states ⟨t', Nat.lt_succ_of_le ht'⟩)⟩, t') := Iff.rfl

lemma mem_infoHistory_self {V : ℝ} {t : ℕ} (τ : TrajectoryPrefix N X Y A t)
    {z : Finset N} (hz : z ∈ (distPartition V τ.currentState).parts) :
    (⟨z, restrictState z τ.currentState⟩, t) ∈ infoHistory V τ z := by
  refine ⟨t, le_rfl, z, ⟨fun _ _ _ ↦ z, rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro u hu₁ hu₂
    have hu : u = t := le_antisymm hu₂ hu₁
    subst hu
    exact hz
  · intro u hu₁ hu₂
    omega
  · rfl

/-- Stationary group-decentralized policy decomposing across $Z_V(s)$ (`main.tex:160`). -/
def IsGroupDecentralizedStationary [∀ i, Finite (A i)] (V : ℝ)
    (π : StationaryPolicy N X Y A) : Prop :=
  ∃ sub : ∀ z : Finset N, GroupState X Y z → PMF (GroupAction A z),
    ∀ s : JointState X Y,
      π s = (partProdPMF (Θ := A) (distPartition V s) fun z _ ↦ sub z (restrictState z s)).map
        (univPiEquiv A)

lemma isGroupDecentralizedStationary_iff [∀ i, Finite (A i)] {V : ℝ}
    {π : StationaryPolicy N X Y A} :
    IsGroupDecentralizedStationary V π ↔
      ∃ sub : ∀ z : Finset N, GroupState X Y z → PMF (GroupAction A z),
        ∀ s : JointState X Y,
          π s = (partProdPMF (Θ := A) (distPartition V s) fun z _ ↦
            sub z (restrictState z s)).map (univPiEquiv A) := Iff.rfl

/-- Non-Markovian group-decentralized policy decomposing across $Z_V(s(t))$ as a function of
$(I(\tau^t, z), s_z(t))$ (`main.tex:160`). -/
def IsGroupDecentralizedNonMarkov [∀ i, Finite (A i)] (V : ℝ)
    (π : NonMarkovPolicy N X Y A) : Prop :=
  ∃ sub : ∀ z : Finset N, Set (GroupObs N X Y × ℕ) → GroupState X Y z → PMF (GroupAction A z),
    ∀ (t : ℕ) (τ : TrajectoryPrefix N X Y A t),
      π t τ =
        (partProdPMF (Θ := A) (distPartition V τ.currentState) fun z _ ↦
          sub z (infoHistory V τ z) (restrictState z τ.currentState)).map (univPiEquiv A)

lemma isGroupDecentralizedNonMarkov_iff [∀ i, Finite (A i)] {V : ℝ}
    {π : NonMarkovPolicy N X Y A} :
    IsGroupDecentralizedNonMarkov V π ↔
      ∃ sub : ∀ z : Finset N, Set (GroupObs N X Y × ℕ) → GroupState X Y z → PMF (GroupAction A z),
        ∀ (t : ℕ) (τ : TrajectoryPrefix N X Y A t),
          π t τ =
            (partProdPMF (Θ := A) (distPartition V τ.currentState) fun z _ ↦
              sub z (infoHistory V τ z) (restrictState z τ.currentState)).map
                (univPiEquiv A) := Iff.rfl

end CommunicationHistory

/-! ### Rollout Distributions and Infinite-Horizon Discounted Values -/

private lemma exists_ne_zero_of_tsum {α : Type*} {f : α → ℝ≥0∞} (h : ∑' x, f x ≠ 0) :
    ∃ x, f x ≠ 0 := by
  by_contra hall
  push Not at hall
  exact h (by simp [hall])

section PrefixRollout

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Finite X]
  {Y A : N → Type*} [∀ i, Finite (Y i)]

/-- Distribution of trajectory prefixes $\tau^t$ under policy `π` starting from `s₀`. -/
def GeneralizedLIMDP.trajPrefixPMF (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) :
    ∀ t : ℕ, PMF (TrajectoryPrefix N X Y A t)
  | 0 => PMF.pure (TrajectoryPrefix.initial s₀)
  | t + 1 =>
      (M.trajPrefixPMF π s₀ t).bind fun τ ↦
        (π t τ).bind fun a ↦
          (M.jointTransition τ.currentState a).map fun s' ↦ τ.snoc a s'

@[simp]
lemma GeneralizedLIMDP.trajPrefixPMF_zero (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) :
    M.trajPrefixPMF π s₀ 0 = PMF.pure (TrajectoryPrefix.initial s₀) := by rfl

@[simp]
lemma GeneralizedLIMDP.trajPrefixPMF_succ (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) (t : ℕ) :
    M.trajPrefixPMF π s₀ (t + 1) =
      (M.trajPrefixPMF π s₀ t).bind fun τ ↦
        (π t τ).bind fun a ↦
          (M.jointTransition τ.currentState a).map fun s' ↦ τ.snoc a s' := by rfl

/-- Pushing a prefix distribution onto `currentState` for a stationary policy obeys the one-step
Markov transition recursion. -/
private lemma map_currentState_trajPrefixPMF_ofStationary (M : GeneralizedLIMDP N X Y A)
    (π : StationaryPolicy N X Y A) (s₀ : JointState X Y) (t : ℕ) :
    (M.trajPrefixPMF (NonMarkovPolicy.ofStationary π) s₀ (t + 1)).map
        TrajectoryPrefix.currentState =
      ((M.trajPrefixPMF (NonMarkovPolicy.ofStationary π) s₀ t).map
        TrajectoryPrefix.currentState).bind fun s ↦
          (π s).bind fun a ↦ M.jointTransition s a := by
  rw [GeneralizedLIMDP.trajPrefixPMF_succ, PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind (M.trajPrefixPMF (NonMarkovPolicy.ofStationary π) s₀ t)) ?_
  ext τ
  rw [NonMarkovPolicy.ofStationary_apply, PMF.map_bind]
  change ((π τ.currentState).bind fun a ↦
    PMF.map TrajectoryPrefix.currentState
      (PMF.map (fun s' ↦ τ.snoc a s') (M.jointTransition τ.currentState a))) _ =
    ((π τ.currentState).bind fun a ↦ M.jointTransition τ.currentState a) _
  refine congrFun (congrArg DFunLike.coe (congrArg (PMF.bind (π τ.currentState)) ?_)) _
  ext a : 1
  rw [PMF.map_comp]
  have hcomp : TrajectoryPrefix.currentState ∘ (fun s' ↦ τ.snoc a s') = id := by
    funext s'
    simp
  rw [hcomp, PMF.map_id]

private lemma stateMarginal_ofStationary_succ (M : GeneralizedLIMDP N X Y A)
    (π : StationaryPolicy N X Y A) (k : ℕ) (s : JointState X Y) :
    (M.trajPrefixPMF (NonMarkovPolicy.ofStationary π) s (k + 1)).map
        TrajectoryPrefix.currentState =
      (π s).bind fun a ↦ (M.jointTransition s a).bind fun s' ↦
        (M.trajPrefixPMF (NonMarkovPolicy.ofStationary π) s' k).map
          TrajectoryPrefix.currentState := by
  induction k generalizing s with
  | zero =>
    rw [map_currentState_trajPrefixPMF_ofStationary M π s 0]
    have h0 : ∀ u, (M.trajPrefixPMF (NonMarkovPolicy.ofStationary π) u 0).map
        TrajectoryPrefix.currentState = PMF.pure u := fun u ↦ by
      rw [GeneralizedLIMDP.trajPrefixPMF_zero, PMF.pure_map, TrajectoryPrefix.currentState_initial]
    rw [h0 s, PMF.pure_bind]
    refine congrArg (PMF.bind (π s)) ?_
    funext a
    simp_rw [h0, PMF.bind_pure]
  | succ k ih =>
    rw [map_currentState_trajPrefixPMF_ofStationary M π s (k + 1)]
    rw [ih s, PMF.bind_bind]
    refine congrArg (PMF.bind (π s)) ?_
    funext a
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind (M.jointTransition s a)) ?_
    funext s'
    exact (map_currentState_trajPrefixPMF_ofStationary M π s' k).symm

/-- Every trajectory prefix in the support of `trajPrefixPMF` obeys unit-speed local movement. -/
theorem GeneralizedLIMDP.isLocalMovementTraj_of_trajPrefixPMF_ne_zero
    (M : GeneralizedLIMDP N X Y A) {π : NonMarkovPolicy N X Y A} {s₀ : JointState X Y}
    {t : ℕ} {τ : TrajectoryPrefix N X Y A t} (hτ : M.trajPrefixPMF π s₀ t τ ≠ 0) :
    ∀ u (hu : u < t) (i : N),
      stateDist (τ.states ⟨u, Nat.lt_succ_of_lt hu⟩ i)
        (τ.states ⟨u + 1, Nat.succ_lt_succ hu⟩ i) ≤ 1 := by
  induction t with
  | zero =>
    intro u hu
    omega
  | succ t ih =>
    rw [GeneralizedLIMDP.trajPrefixPMF_succ, PMF.bind_apply] at hτ
    obtain ⟨τ₀, hτ₀_mul⟩ := exists_ne_zero_of_tsum hτ
    have hτ₀ : M.trajPrefixPMF π s₀ t τ₀ ≠ 0 := left_ne_zero_of_mul hτ₀_mul
    have hbind_a := right_ne_zero_of_mul hτ₀_mul
    rw [PMF.bind_apply] at hbind_a
    obtain ⟨a, ha_mul⟩ := exists_ne_zero_of_tsum hbind_a
    have hmap_s := right_ne_zero_of_mul ha_mul
    rw [PMF.map_apply] at hmap_s
    obtain ⟨s', hs'_ite⟩ := exists_ne_zero_of_tsum hmap_s
    split_ifs at hs'_ite with hsnoc
    swap
    · exact (hs'_ite rfl).elim
    subst hsnoc
    intro u hu i
    by_cases hut : u < t
    · have h1 : (τ₀.snoc a s').states ⟨u, Nat.lt_succ_of_lt hu⟩ =
          τ₀.states ⟨u, Nat.lt_succ_of_lt hut⟩ := by
        simp [TrajectoryPrefix.snoc, Fin.snoc, Nat.lt_succ_of_lt hut]
      have h2 : (τ₀.snoc a s').states ⟨u + 1, Nat.succ_lt_succ hu⟩ =
          τ₀.states ⟨u + 1, Nat.succ_lt_succ hut⟩ := by
        simp [TrajectoryPrefix.snoc, Fin.snoc, Nat.succ_lt_succ hut]
      rw [h1, h2]
      exact ih hτ₀ u hut i
    · have hu_eq : u = t := by omega
      subst hu_eq
      have h1 : (τ₀.snoc a s').states ⟨u, Nat.lt_succ_of_lt hu⟩ = τ₀.currentState := by
        simp [TrajectoryPrefix.snoc, TrajectoryPrefix.currentState, Fin.snoc, Fin.last]
      have h2 : (τ₀.snoc a s').states ⟨u + 1, Nat.succ_lt_succ hu⟩ = s' := by
        simp [TrajectoryPrefix.snoc, Fin.snoc]
      rw [h1, h2]
      by_contra hgt
      push Not at hgt
      exact hs'_ite (M.jointTransition_eq_zero_of_lt_stateDist hgt)

end PrefixRollout

section StepRewards

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]

/-- Expected immediate reward $\mathbb E_{\tau \sim \pi|_s}[r(s(t), a(t))]$ at step $t$. -/
def GeneralizedLIMDP.expectedStepReward (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) (t : ℕ) : ℝ :=
  ∑ τ : TrajectoryPrefix N X Y A t,
    (M.trajPrefixPMF π s₀ t τ).toReal *
      ∑ a : JointAction A, (π t τ a).toReal * M.jointReward τ.currentState a

lemma GeneralizedLIMDP.expectedStepReward_def (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) (t : ℕ) :
    M.expectedStepReward π s₀ t =
      ∑ τ : TrajectoryPrefix N X Y A t,
        (M.trajPrefixPMF π s₀ t τ).toReal *
          ∑ a : JointAction A, (π t τ a).toReal * M.jointReward τ.currentState a := by rfl

@[simp]
lemma GeneralizedLIMDP.expectedStepReward_zero (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) :
    M.expectedStepReward π s₀ 0 =
      ∑ a : JointAction A,
        (π 0 (TrajectoryPrefix.initial s₀) a).toReal * M.jointReward s₀ a := by
  classical
  rw [GeneralizedLIMDP.expectedStepReward_def, GeneralizedLIMDP.trajPrefixPMF]
  rw [Fintype.sum_eq_single (TrajectoryPrefix.initial s₀)]
  · simp
  · intro τ hτ
    simp [PMF.pure_apply, hτ]

/-- Infinite-horizon discounted value $V^\pi(s) = \sum_{t=0}^\infty \gamma^t
\mathbb E_{\tau \sim \pi|_s}[r(s(t), a(t))]$ (`main.tex:168`). -/
def GeneralizedLIMDP.nonMarkovValue (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) : ℝ :=
  ∑' t : ℕ, M.γ ^ t * M.expectedStepReward π s₀ t

lemma GeneralizedLIMDP.nonMarkovValue_def (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) :
    M.nonMarkovValue π s₀ = ∑' t : ℕ, M.γ ^ t * M.expectedStepReward π s₀ t := by rfl

lemma sum_bind_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    ∑ b : β, ((p.bind f) b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (f a b).toReal * g b := by
  have hb : ∀ b : β, ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := fun b ↦ by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hb, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [mul_assoc]
  exact (Finset.mul_sum _ _ _).symm

lemma sum_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((p.map f) b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  rw [PMF.map, sum_bind_toReal_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [Fintype.sum_eq_single (f a)]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

private lemma expectedStepReward_ofStationary_eq_stateMarginal (M : GeneralizedLIMDP N X Y A)
    (π : StationaryPolicy N X Y A) (s₀ : JointState X Y) (k : ℕ) :
    M.expectedStepReward (NonMarkovPolicy.ofStationary π) s₀ k =
      ∑ u : JointState X Y,
        (((M.trajPrefixPMF (NonMarkovPolicy.ofStationary π) s₀ k).map
          TrajectoryPrefix.currentState) u).toReal *
          ∑ a : JointAction A, (π u a).toReal * M.jointReward u a := by
  rw [GeneralizedLIMDP.expectedStepReward_def]
  exact (sum_map_toReal_mul (M.trajPrefixPMF (NonMarkovPolicy.ofStationary π) s₀ k)
    TrajectoryPrefix.currentState
    (fun u ↦ ∑ a : JointAction A, (π u a).toReal * M.jointReward u a)).symm

private lemma expectedStepReward_ofStationary_succ (M : GeneralizedLIMDP N X Y A)
    (π : StationaryPolicy N X Y A) (s₀ : JointState X Y) (t : ℕ) :
    M.expectedStepReward (NonMarkovPolicy.ofStationary π) s₀ (t + 1) =
      ∑ a : JointAction A, (π s₀ a).toReal *
        ∑ s' : JointState X Y, (M.jointTransition s₀ a s').toReal *
          M.expectedStepReward (NonMarkovPolicy.ofStationary π) s' t := by
  rw [expectedStepReward_ofStationary_eq_stateMarginal M π s₀ (t + 1),
    stateMarginal_ofStationary_succ M π t s₀, sum_bind_toReal_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_bind_toReal_mul]
  refine congrArg ((π s₀ a).toReal * ·) (Finset.sum_congr rfl fun s' _ ↦ ?_)
  rw [← expectedStepReward_ofStationary_eq_stateMarginal M π s' t]

/-- Stationary policy value via canonical `ProbabilityTheory.randPolicyValue`. -/
def GeneralizedLIMDP.stationaryValue (M : GeneralizedLIMDP N X Y A)
    (π : StationaryPolicy N X Y A) : JointState X Y → ℝ :=
  ProbabilityTheory.randPolicyValue M.jointTransition M.jointReward M.γ_nonneg M.γ_lt_one π

lemma GeneralizedLIMDP.stationaryValue_def (M : GeneralizedLIMDP N X Y A)
    (π : StationaryPolicy N X Y A) :
    M.stationaryValue π =
      ProbabilityTheory.randPolicyValue M.jointTransition M.jointReward
        M.γ_nonneg M.γ_lt_one π := by rfl

end StepRewards

section OptJointValues

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Fully observable joint optimal value $V^*(s)$ via canonical `ProbabilityTheory.optValue`. -/
def GeneralizedLIMDP.optJointValue (M : GeneralizedLIMDP N X Y A) : JointState X Y → ℝ :=
  ProbabilityTheory.optValue M.jointTransition M.jointReward M.γ_nonneg M.γ_lt_one

lemma GeneralizedLIMDP.optJointValue_def (M : GeneralizedLIMDP N X Y A) :
    M.optJointValue =
      ProbabilityTheory.optValue M.jointTransition M.jointReward M.γ_nonneg M.γ_lt_one := by rfl

/-- Fully observable deterministic joint optimal policy $\pi^*$ achieving $V^*$. -/
def GeneralizedLIMDP.optJointDetPolicy (M : GeneralizedLIMDP N X Y A) :
    JointState X Y → JointAction A :=
  ProbabilityTheory.greedyPolicy M.jointTransition M.jointReward M.γ M.optJointValue

/-- Randomized stationary form of `optJointDetPolicy`. -/
def GeneralizedLIMDP.optJointPolicy (M : GeneralizedLIMDP N X Y A) :
    StationaryPolicy N X Y A :=
  fun s ↦ PMF.pure (M.optJointDetPolicy s)

lemma GeneralizedLIMDP.optJointPolicy_def (M : GeneralizedLIMDP N X Y A) :
    M.optJointPolicy = fun s ↦ PMF.pure (M.optJointDetPolicy s) := by rfl

theorem GeneralizedLIMDP.stationaryValue_optJointPolicy (M : GeneralizedLIMDP N X Y A) :
    M.stationaryValue M.optJointPolicy = M.optJointValue := by
  rw [M.stationaryValue_def, M.optJointPolicy_def, M.optJointValue_def,
    ProbabilityTheory.randPolicyValue_pure]
  exact ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy
    M.jointTransition M.jointReward M.γ_nonneg M.γ_lt_one
    (ProbabilityTheory.isGreedyPolicy_greedyPolicy M.jointTransition M.jointReward M.γ
      M.optJointValue)

end OptJointValues

section InfiniteHorizonValues

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X]
  [Fintype X] [Nonempty X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

lemma GeneralizedLIMDP.abs_expectedStepReward_le_tildeR (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) (t : ℕ) :
    |M.expectedStepReward π s₀ t| ≤ M.tildeR := by
  rw [GeneralizedLIMDP.expectedStepReward_def]
  have hinner : ∀ τ : TrajectoryPrefix N X Y A t,
      |∑ a : JointAction A, (π t τ a).toReal * M.jointReward τ.currentState a| ≤ M.tildeR := by
    intro τ
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heq : (∑ a : JointAction A, |(π t τ a).toReal * M.jointReward τ.currentState a|) =
        ∑ a : JointAction A, (π t τ a).toReal * |M.jointReward τ.currentState a| :=
      Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [heq]
    exact PMF.sum_toReal_mul_le (π t τ) Finset.univ M.tildeR_nonneg
      fun a _ ↦ M.abs_jointReward_le_tildeR _ a
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have heq : (∑ τ : TrajectoryPrefix N X Y A t, |(M.trajPrefixPMF π s₀ t τ).toReal *
      ∑ a : JointAction A, (π t τ a).toReal * M.jointReward τ.currentState a|) =
      ∑ τ : TrajectoryPrefix N X Y A t, (M.trajPrefixPMF π s₀ t τ).toReal *
        |∑ a : JointAction A, (π t τ a).toReal * M.jointReward τ.currentState a| :=
    Finset.sum_congr rfl fun τ _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [heq]
  exact PMF.sum_toReal_mul_le (M.trajPrefixPMF π s₀ t) Finset.univ M.tildeR_nonneg
    fun τ _ ↦ hinner τ

lemma GeneralizedLIMDP.summable_discounted_stepReward (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) :
    Summable fun t : ℕ ↦ M.γ ^ t * M.expectedStepReward π s₀ t := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_right M.tildeR) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg t)]
  exact mul_le_mul_of_nonneg_left (M.abs_expectedStepReward_le_tildeR π s₀ t)
    (pow_nonneg M.γ_nonneg t)

lemma GeneralizedLIMDP.abs_nonMarkovValue_le (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) :
    |M.nonMarkovValue π s₀| ≤ M.tildeR / (1 - M.γ) := by
  rw [GeneralizedLIMDP.nonMarkovValue_def, ← Real.norm_eq_abs]
  have hgeom := summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one
  calc
    ‖∑' t : ℕ, M.γ ^ t * M.expectedStepReward π s₀ t‖
      ≤ ∑' t : ℕ, M.γ ^ t * M.tildeR := by
        refine tsum_of_norm_bounded (hgeom.mul_right M.tildeR).hasSum fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg t)]
        exact mul_le_mul_of_nonneg_left (M.abs_expectedStepReward_le_tildeR π s₀ t)
          (pow_nonneg M.γ_nonneg t)
    _ = (∑' t : ℕ, M.γ ^ t) * M.tildeR := tsum_mul_right
    _ = M.tildeR / (1 - M.γ) := by
        rw [tsum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one]
        ring

/-- For any stationary policy `π`, `nonMarkovValue (ofStationary π)` coincides identically with
`ProbabilityTheory.randPolicyValue` (`stationaryValue π`). -/
theorem GeneralizedLIMDP.nonMarkovValue_ofStationary (M : GeneralizedLIMDP N X Y A)
    (π : StationaryPolicy N X Y A) :
    M.nonMarkovValue (NonMarkovPolicy.ofStationary π) = M.stationaryValue π := by
  rw [M.stationaryValue_def]
  refine ProbabilityTheory.randPolicyValue_unique M.jointTransition M.jointReward
    M.γ_nonneg M.γ_lt_one π ?_
  ext s₀
  rw [ProbabilityTheory.randPolicyBellmanOp_apply]
  simp_rw [ProbabilityTheory.bellmanActionVal_def]
  have hsum := M.summable_discounted_stepReward (NonMarkovPolicy.ofStationary π) s₀
  rw [GeneralizedLIMDP.nonMarkovValue_def, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, GeneralizedLIMDP.expectedStepReward_zero,
    NonMarkovPolicy.ofStationary_apply, TrajectoryPrefix.currentState_initial]
  have htail : (∑' t : ℕ, M.γ ^ (t + 1) *
      M.expectedStepReward (NonMarkovPolicy.ofStationary π) s₀ (t + 1)) =
      M.γ * ∑ a : JointAction A, (π s₀ a).toReal *
        ∑ s' : JointState X Y, (M.jointTransition s₀ a s').toReal *
          M.nonMarkovValue (NonMarkovPolicy.ofStationary π) s' := by
    have hstep : ∀ t : ℕ,
        M.γ ^ (t + 1) * M.expectedStepReward (NonMarkovPolicy.ofStationary π) s₀ (t + 1) =
        M.γ * ∑ a : JointAction A, (π s₀ a).toReal *
          ∑ s' : JointState X Y, (M.jointTransition s₀ a s').toReal *
            (M.γ ^ t * M.expectedStepReward (NonMarkovPolicy.ofStationary π) s' t) := by
      intro t
      rw [pow_succ', mul_assoc, expectedStepReward_ofStationary_succ M π s₀ t]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_assoc, mul_comm (M.γ ^ t) (π s₀ a).toReal, mul_assoc, Finset.mul_sum]
      refine congrArg ((π s₀ a).toReal * ·) (Finset.sum_congr rfl fun s' _ ↦ ?_)
      ring
    simp_rw [hstep]
    rw [tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [tsum_mul_left, Summable.tsum_finsetSum]
      · refine congrArg ((π s₀ a).toReal * ·) (Finset.sum_congr rfl fun s' _ ↦ ?_)
        rw [tsum_mul_left, GeneralizedLIMDP.nonMarkovValue_def]
      · intro s' _
        exact (M.summable_discounted_stepReward _ s').mul_left _
    · intro a _
      exact (summable_sum fun s' _ ↦
        (M.summable_discounted_stepReward _ s').mul_left _).mul_left _
  rw [htail]
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (π s₀ _).toReal M.γ, mul_assoc,
    ← Finset.mul_sum]

/-- Every non-Markovian policy `π` has discounted return at most the optimal fully observable joint
value `M.optJointValue`. -/
theorem GeneralizedLIMDP.nonMarkovValue_le_optJointValue (M : GeneralizedLIMDP N X Y A)
    (π : NonMarkovPolicy N X Y A) (s₀ : JointState X Y) :
    M.nonMarkovValue π s₀ ≤ M.optJointValue s₀ := by
  classical
  have hbell : ∀ (s : JointState X Y) (a : JointAction A),
      M.jointReward s a +
        M.γ * ∑ s' : JointState X Y, (M.jointTransition s a s').toReal * M.optJointValue s' ≤
        M.optJointValue s := by
    intro s a
    have h1 := ProbabilityTheory.bellmanActionVal_le_optBellmanOp
      M.jointTransition M.jointReward M.γ M.optJointValue s a
    rw [ProbabilityTheory.bellmanActionVal_def, M.optJointValue_def,
      ProbabilityTheory.optBellmanOp_optValue M.jointTransition M.jointReward M.γ_nonneg
        M.γ_lt_one] at h1
    exact h1
  let expVal : ℕ → ℝ := fun t ↦
    ∑ τ : TrajectoryPrefix N X Y A t,
      (M.trajPrefixPMF π s₀ t τ).toReal * M.optJointValue τ.currentState
  have hstep : ∀ t : ℕ,
      M.expectedStepReward π s₀ t + M.γ * expVal (t + 1) ≤ expVal t := by
    intro t
    have hexp_succ : expVal (t + 1) =
        ∑ τ : TrajectoryPrefix N X Y A t, (M.trajPrefixPMF π s₀ t τ).toReal *
          ∑ a : JointAction A, (π t τ a).toReal *
            ∑ s' : JointState X Y, (M.jointTransition τ.currentState a s').toReal *
              M.optJointValue s' := by
      dsimp [expVal]
      rw [GeneralizedLIMDP.trajPrefixPMF_succ, sum_bind_toReal_mul]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [sum_bind_toReal_mul]
      refine congrArg ((M.trajPrefixPMF π s₀ t τ).toReal * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
      rw [sum_map_toReal_mul]
      exact congrArg ((π t τ a).toReal * ·) (Finset.sum_congr rfl fun s' _ ↦ by simp)
    rw [GeneralizedLIMDP.expectedStepReward_def, hexp_succ, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    have hτ_le :
        (∑ a : JointAction A, (π t τ a).toReal * M.jointReward τ.currentState a) +
          M.γ * ∑ a : JointAction A, (π t τ a).toReal *
            ∑ s' : JointState X Y, (M.jointTransition τ.currentState a s').toReal *
              M.optJointValue s' ≤
        M.optJointValue τ.currentState := by
      have h1 : (∑ a : JointAction A, (π t τ a).toReal * M.jointReward τ.currentState a) +
          M.γ * ∑ a : JointAction A, (π t τ a).toReal *
            ∑ s' : JointState X Y, (M.jointTransition τ.currentState a s').toReal *
              M.optJointValue s' =
          ∑ a : JointAction A, (π t τ a).toReal *
            (M.jointReward τ.currentState a +
              M.γ * ∑ s' : JointState X Y, (M.jointTransition τ.currentState a s').toReal *
                M.optJointValue s') := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [h1]
      exact (Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hbell τ.currentState a) ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
    exact (by ring :
      (M.trajPrefixPMF π s₀ t τ).toReal *
          (∑ a : JointAction A, (π t τ a).toReal * M.jointReward τ.currentState a) +
        M.γ * ((M.trajPrefixPMF π s₀ t τ).toReal *
          ∑ a : JointAction A, (π t τ a).toReal *
            ∑ s' : JointState X Y, (M.jointTransition τ.currentState a s').toReal *
              M.optJointValue s') =
      (M.trajPrefixPMF π s₀ t τ).toReal *
        ((∑ a : JointAction A, (π t τ a).toReal * M.jointReward τ.currentState a) +
          M.γ * ∑ a : JointAction A, (π t τ a).toReal *
            ∑ s' : JointState X Y, (M.jointTransition τ.currentState a s').toReal *
              M.optJointValue s')).trans_le
      (mul_le_mul_of_nonneg_left hτ_le ENNReal.toReal_nonneg)
  have htele : ∀ T : ℕ,
      (∑ t ∈ Finset.range T, M.γ ^ t * M.expectedStepReward π s₀ t) + M.γ ^ T * expVal T ≤
        M.optJointValue s₀ := by
    intro T
    induction T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
      dsimp [expVal]
      rw [GeneralizedLIMDP.trajPrefixPMF_zero, Fintype.sum_eq_single (TrajectoryPrefix.initial s₀)]
      · simp
      · intro τ hτ; simp [PMF.pure_apply, hτ]
    | succ T ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hmul := mul_le_mul_of_nonneg_left (hstep T) (pow_nonneg M.γ_nonneg T)
      linarith
  have hbd : ∀ T : ℕ, |expVal T| ≤ ‖M.optJointValue‖ := by
    intro T
    dsimp [expVal]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heq : (∑ τ : TrajectoryPrefix N X Y A T,
        |(M.trajPrefixPMF π s₀ T τ).toReal * M.optJointValue τ.currentState|) =
        ∑ τ : TrajectoryPrefix N X Y A T,
          (M.trajPrefixPMF π s₀ T τ).toReal * |M.optJointValue τ.currentState| :=
      Finset.sum_congr rfl fun τ _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [heq]
    exact PMF.sum_toReal_mul_le (M.trajPrefixPMF π s₀ T) Finset.univ (norm_nonneg _)
      fun τ _ ↦ by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm M.optJointValue τ.currentState
  have htend_sum : Filter.Tendsto
      (fun T ↦ ∑ t ∈ Finset.range T, M.γ ^ t * M.expectedStepReward π s₀ t)
      Filter.atTop (nhds (M.nonMarkovValue π s₀)) := by
    rw [GeneralizedLIMDP.nonMarkovValue_def]
    exact (M.summable_discounted_stepReward π s₀).hasSum.tendsto_sum_nat
  have htend_rem : Filter.Tendsto (fun T ↦ M.γ ^ T * expVal T) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun T ↦ M.γ ^ T * ‖M.optJointValue‖) (fun T ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg T)]
      exact mul_le_mul_of_nonneg_left (hbd T) (pow_nonneg M.γ_nonneg T)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).mul_const
        ‖M.optJointValue‖
  have htend := htend_sum.add htend_rem
  rw [add_zero] at htend
  exact le_of_tendsto htend (Filter.Eventually.of_forall htele)

end InfiniteHorizonValues

end Papers.arxiv_2506_04215
