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

public import Papers.arxiv_2506_04215.Cutoff
public import Papers.arxiv_2506_04215.DependenceTime
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Extended Cutoff Policy Class and Extraction Methods

Computation-phase belief group states $\mathcal S_{\mathrm{comp}}$, valid and disjoint-belief
extraction strategies $\rho(I(\tau^t, z))$, extracted non-Markovian group-decentralized policies
$\pi^{\xi, \eta}_{\mathrm{exec}}$, the Extended Cutoff Policy Class (Definition 3), Trivial and
Aggregate Extraction examples, and the immediate-reward factorization along extracted policies for
`arXiv:2506.04215v1` (Section 3.1 and Appendix F) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04215.CompGroupState`: computation-phase group state $(s_p, \{p\}) \in
  \mathcal S_{\mathrm{comp}}$ (`main.tex:263`).
- `Papers.arxiv_2506_04215.ExtractionStrategy`, `IsValidExtraction`,
  `IsDisjointBeliefExtraction`, `IsAggregateExtraction`, `trivialExtraction`: extraction strategies,
  validity and disjoint-belief predicates, Aggregate Extraction, and Trivial Extraction
  (`main.tex:265-282`).
- `Papers.arxiv_2506_04215.extractedSubPolicy`, `extractedPolicy`,
  `GeneralizedLIMDP.ExtendedCutoffPolicyClass`: extracted decentralized execution policy and
  Definition 3 (`main.tex:267-272`).
- `Papers.arxiv_2506_04215.GeneralizedLIMDP.expectedImmediateReward_extractedPolicy`: shared
  step-reward decomposition (`appendix.tex:682-685, 697`).

## Source correspondence

- Section 3.1 (`main.tex:263-294`, Definition 3 & Figure 2): `CompGroupState`,
  `ExtractionStrategy`, `IsValidExtraction`, `extractedPolicy`,
  `GeneralizedLIMDP.ExtendedCutoffPolicyClass`, `trivialExtraction`, `IsAggregateExtraction`.
- Appendix F.1 (`appendix.tex:682-685, 697`): `expectedImmediateReward_extractedPolicy`.

## Formalization Notes

- `IsDisjointBeliefExtraction` isolates pairwise-disjoint belief groups across $z \in
  Z_{\mathrm{exec}}(s(t))$ (including `trivialExtraction`) for the $n$-independent Standard LIMDP
  constant in Theorems 1 and 2 (see `## Formalization Notes` Item 2).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Finset

namespace Papers.arxiv_2506_04215

/-! ### Computation Group States and Extraction Strategies -/

/-- Computation-phase belief group state $(s_p, \{p\}) \in \mathcal S_{\mathrm{comp}}$ at extended
visibility $V_{\mathrm{comp}}$, satisfying $\{p\} \le Z_{\mathrm{comp}}(s_p)$
(`main.tex:219, 263`). -/
@[ext]
structure CompGroupState (N X : Type*) [DecidableEq N] [PseudoMetricSpace X]
    (Y : N → Type*) (V_comp : ℝ) where
  /-- Belief agent subset $p \subseteq \mathcal N$. -/
  p : Finset N
  /-- Belief subgroup state $s_p \in \mathcal S_p$. -/
  state : GroupState X Y p
  /-- Single-block Cutoff validity: $\{p\}$ refines $Z_{\mathrm{comp}}(s_p)$. -/
  valid : (⊤ : Finpartition p) ≤ groupDistPartition V_comp p state

instance instDecidableEqCompGroupState {N X : Type*} [DecidableEq N] [PseudoMetricSpace X]
    {Y : N → Type*} [DecidableEq X] [∀ i, DecidableEq (Y i)] {V_comp : ℝ} :
    DecidableEq (CompGroupState N X Y V_comp)
  | ⟨p₁, s₁, hv₁⟩, ⟨p₂, s₂, hv₂⟩ =>
    if hp : p₁ = p₂ then
      by
        subst hp
        exact if hs : s₁ = s₂ then isTrue (by subst hs; rfl)
          else isFalse fun h ↦ hs (by injection h)
    else isFalse fun h ↦ hp (by injection h)

instance instFintypeCompGroupState {N X : Type*} [Fintype N] [DecidableEq N] [PseudoMetricSpace X]
    {Y : N → Type*} [Fintype X] [∀ i, Fintype (Y i)] (V_comp : ℝ) :
    Fintype (CompGroupState N X Y V_comp) := by
  classical
  exact Fintype.ofEquiv
    { x : Σ p : Finset N, GroupState X Y p //
        (⊤ : Finpartition x.1) ≤ groupDistPartition V_comp x.1 x.2 }
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun b ↦ ⟨⟨b.p, b.state⟩, b.valid⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Extraction strategy $\rho(I(\tau^t, z))$ mapping each active visibility group $z$, its
transitive observation history $I(\tau^t, z)$, and its current group state $s_z(t)$ to a
distribution over computation group states $\mathcal S_{\mathrm{comp}}$ (`main.tex:265`). -/
abbrev ExtractionStrategy (N X : Type*) [DecidableEq N] [PseudoMetricSpace X]
    (Y : N → Type*) (V_comp : ℝ) : Type _ :=
  ∀ z : Finset N, Set (GroupObs N X Y × ℕ) → GroupState X Y z →
    PMF (CompGroupState N X Y V_comp)

section TrivialAndAggregate

variable {N : Type*} [DecidableEq N] {X : Type*} [MetricSpace X] {Y : N → Type*}

/-- Aggregate Extraction (`main.tex:278, 282`): distribution of $\rho(I(\tau^t, z))$ depends only
on $(z, s_z(t))$ and is independent of past history. -/
def IsAggregateExtraction {V_comp : ℝ} (ρ : ExtractionStrategy N X Y V_comp) : Prop :=
  ∀ (z : Finset N) (H₁ H₂ : Set (GroupObs N X Y × ℕ)) (s_z : GroupState X Y z),
    ρ z H₁ s_z = ρ z H₂ s_z

lemma isAggregateExtraction_iff {V_comp : ℝ} {ρ : ExtractionStrategy N X Y V_comp} :
    IsAggregateExtraction ρ ↔
      ∀ (z : Finset N) (H₁ H₂ : Set (GroupObs N X Y × ℕ)) (s_z : GroupState X Y z),
        ρ z H₁ s_z = ρ z H₂ s_z :=
  Iff.rfl

/-- Trivial Extraction (`main.tex:277`): $\rho(I(\tau^t, z)) = (s_z(t), \{z\})$ whenever $\{z\} \le
Z_{\mathrm{comp}}(s_z)$ (with fallback to `∅` off the reachable execution domain). -/
def trivialExtraction (V_comp : ℝ) : ExtractionStrategy N X Y V_comp :=
  fun z _ s_z ↦ by
    classical
    exact if h : (⊤ : Finpartition z) ≤ groupDistPartition V_comp z s_z then
      PMF.pure ⟨z, s_z, h⟩
    else
      PMF.pure ⟨∅, fun i ↦ (notMem_empty i.1 i.2).elim, bot_le⟩

lemma trivialExtraction_apply_of_valid {V_comp : ℝ} {z : Finset N}
    (H : Set (GroupObs N X Y × ℕ)) (s_z : GroupState X Y z)
    (h : (⊤ : Finpartition z) ≤ groupDistPartition V_comp z s_z) :
    trivialExtraction V_comp z H s_z = PMF.pure ⟨z, s_z, h⟩ := by
  simp [trivialExtraction, h]

theorem isAggregateExtraction_trivialExtraction (V_comp : ℝ) :
    IsAggregateExtraction (trivialExtraction (N := N) (X := X) (Y := Y) V_comp) :=
  fun _ _ _ _ ↦ rfl

end TrivialAndAggregate

section ExtractionPredicates

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X]
  {Y : N → Type*}

/-- Valid extraction strategy (`main.tex:265-266`): every outcome $(s_p, \{p\})$ in the support of
$\rho(I(\tau^t, z))$ for $z \in Z_{\mathrm{exec}}(s(t))$ satisfies $z \subseteq p$,
$z \in Z_{\mathrm{exec}}(s_p)$, and $[s_p]_z = s_z(t)$. -/
def IsValidExtraction (V_exec V_comp : ℝ) (A : N → Type*)
    (ρ : ExtractionStrategy N X Y V_comp) : Prop :=
  ∀ (t : ℕ) (τ : TrajectoryPrefix N X Y A t) {z : Finset N},
    z ∈ (distPartition V_exec τ.currentState).parts →
    ∀ b ∈ (ρ z (infoHistory V_exec τ z) (restrictState z τ.currentState)).support,
      ∃ hz : z ⊆ b.p,
        z ∈ (groupDistPartition V_exec b.p b.state).parts ∧
        restrictGroupState hz b.state = restrictState z τ.currentState

lemma isValidExtraction_iff {V_exec V_comp : ℝ} {A : N → Type*}
    {ρ : ExtractionStrategy N X Y V_comp} :
    IsValidExtraction V_exec V_comp A ρ ↔
      ∀ (t : ℕ) (τ : TrajectoryPrefix N X Y A t) {z : Finset N},
        z ∈ (distPartition V_exec τ.currentState).parts →
        ∀ b ∈ (ρ z (infoHistory V_exec τ z) (restrictState z τ.currentState)).support,
          ∃ hz : z ⊆ b.p,
            z ∈ (groupDistPartition V_exec b.p b.state).parts ∧
            restrictGroupState hz b.state = restrictState z τ.currentState := Iff.rfl

/-- Pairwise-disjoint belief extraction: distinct execution visibility groups $z_1 \ne z_2$ in
$Z_{\mathrm{exec}}(s(t))$ produce disjoint imagined agent sets $p_1 \cap p_2 = \varnothing$
(`## Formalization Notes` Item 2). -/
def IsDisjointBeliefExtraction (V_exec V_comp : ℝ) (A : N → Type*)
    (ρ : ExtractionStrategy N X Y V_comp) : Prop :=
  ∀ (t : ℕ) (τ : TrajectoryPrefix N X Y A t) {z₁ z₂ : Finset N},
    z₁ ∈ (distPartition V_exec τ.currentState).parts →
    z₂ ∈ (distPartition V_exec τ.currentState).parts →
    z₁ ≠ z₂ →
    ∀ b₁ ∈ (ρ z₁ (infoHistory V_exec τ z₁) (restrictState z₁ τ.currentState)).support,
    ∀ b₂ ∈ (ρ z₂ (infoHistory V_exec τ z₂) (restrictState z₂ τ.currentState)).support,
      Disjoint b₁.p b₂.p

lemma isDisjointBeliefExtraction_iff {V_exec V_comp : ℝ} {A : N → Type*}
    {ρ : ExtractionStrategy N X Y V_comp} :
    IsDisjointBeliefExtraction V_exec V_comp A ρ ↔
      ∀ (t : ℕ) (τ : TrajectoryPrefix N X Y A t) {z₁ z₂ : Finset N},
        z₁ ∈ (distPartition V_exec τ.currentState).parts →
        z₂ ∈ (distPartition V_exec τ.currentState).parts →
        z₁ ≠ z₂ →
        ∀ b₁ ∈ (ρ z₁ (infoHistory V_exec τ z₁) (restrictState z₁ τ.currentState)).support,
        ∀ b₂ ∈ (ρ z₂ (infoHistory V_exec τ z₂) (restrictState z₂ τ.currentState)).support,
          Disjoint b₁.p b₂.p := Iff.rfl

/-- Helper: when $z \in Z_{\mathrm{exec}}(s)$ and $V_{\mathrm{exec}} \le V_{\mathrm{comp}}$,
$(s_z, \{z\})$ satisfies $\{z\} \le Z_{\mathrm{comp}}(s_z)$. -/
lemma top_le_groupDistPartition_of_mem_distPartition {V_exec V_comp : ℝ}
    (hV : V_exec ≤ V_comp) {s : JointState X Y} {z : Finset N}
    (hz : z ∈ (distPartition V_exec s).parts) :
    (⊤ : Finpartition z) ≤ groupDistPartition V_comp z (restrictState z s) := by
  have hrest := distPartition_restrict_eq (le_rfl : distPartition V_exec s ≤ distPartition V_exec s)
    hz
  have hle_exec : (⊤ : Finpartition z) ≤
      (distPartition V_exec s).restrict ((distPartition V_exec s).subset hz) := by
    intro q hq
    have hqz : q = z := mem_singleton.1 (Finpartition.parts_top_subset z hq)
    subst hqz
    have hne : q.Nonempty := (distPartition V_exec s).nonempty_of_mem_parts hz
    refine ⟨q, ?_, Subset.refl q⟩
    simp only [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image]
    exact ⟨hne.ne_empty, q, hz, inter_self q⟩
  rw [hrest] at hle_exec
  exact hle_exec.trans (groupDistPartition_mono hV z (restrictState z s))

theorem isValidExtraction_trivialExtraction {V_exec V_comp : ℝ} (hV : V_exec ≤ V_comp)
    (A : N → Type*) :
    IsValidExtraction V_exec V_comp A
      (trivialExtraction (N := N) (X := X) (Y := Y) V_comp) := by
  intro t τ z hz b hb
  have hval := top_le_groupDistPartition_of_mem_distPartition hV hz
  rw [trivialExtraction_apply_of_valid _ _ hval, PMF.support_pure, Set.mem_singleton_iff] at hb
  subst hb
  refine ⟨Subset.refl z, ?_, restrictGroupState_refl _⟩
  have hrest := distPartition_restrict_eq (le_rfl : distPartition V_exec τ.currentState ≤ _) hz
  rw [← hrest]
  have hne : z.Nonempty := (distPartition V_exec τ.currentState).nonempty_of_mem_parts hz
  simp only [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image]
  exact ⟨hne.ne_empty, z, hz, inter_self z⟩

theorem isDisjointBeliefExtraction_trivialExtraction {V_exec V_comp : ℝ} (hV : V_exec ≤ V_comp)
    (A : N → Type*) :
    IsDisjointBeliefExtraction V_exec V_comp A
      (trivialExtraction (N := N) (X := X) (Y := Y) V_comp) := by
  intro t τ z₁ z₂ hz₁ hz₂ hne b₁ hb₁ b₂ hb₂
  have hv₁ := top_le_groupDistPartition_of_mem_distPartition hV hz₁
  have hv₂ := top_le_groupDistPartition_of_mem_distPartition hV hz₂
  rw [trivialExtraction_apply_of_valid _ _ hv₁, PMF.support_pure, Set.mem_singleton_iff] at hb₁
  rw [trivialExtraction_apply_of_valid _ _ hv₂, PMF.support_pure, Set.mem_singleton_iff] at hb₂
  subst hb₁; subst hb₂
  exact (distPartition V_exec τ.currentState).disjoint hz₁ hz₂ hne

end ExtractionPredicates

/-! ### Extracted Policies and Definition 3 (Extended Cutoff Policy Class) -/

section ExtractedSubPolicy

variable {N : Type*} [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}

/-- Marginalized subgroup policy $[\pi_0]_z(a_z \mid \rho(I(\tau^t, z)))$ (`main.tex:267`). -/
def extractedSubPolicy {V_comp : ℝ} (π₀ : ProperCutoffStationary N X Y A)
    (ρ : ExtractionStrategy N X Y V_comp) (z : Finset N)
    (H : Set (GroupObs N X Y × ℕ)) (s_z : GroupState X Y z) : PMF (GroupAction A z) :=
  (ρ z H s_z).bind fun b ↦
    if hz : z ⊆ b.p then (π₀ b.p b.state).map (restrictGroupAction hz) else π₀ z s_z

lemma extractedSubPolicy_def {V_comp : ℝ} (π₀ : ProperCutoffStationary N X Y A)
    (ρ : ExtractionStrategy N X Y V_comp) (z : Finset N)
    (H : Set (GroupObs N X Y × ℕ)) (s_z : GroupState X Y z) :
    extractedSubPolicy π₀ ρ z H s_z =
      (ρ z H s_z).bind fun b ↦
        if hz : z ⊆ b.p then (π₀ b.p b.state).map (restrictGroupAction hz) else π₀ z s_z := by rfl

end ExtractedSubPolicy

section ExtractedPolicies

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X]
  {Y A : N → Type*}

/-- Extracted non-Markovian execution policy
$\pi_{\mathrm{exec}}(a \mid \tau^t) = \prod_{z \in Z_{\mathrm{exec}}(s(t))}
[\pi_0]_z(a_z \mid \rho(I(\tau^t, z)))$ (`main.tex:267, 271`). -/
def extractedPolicy [∀ i, Finite (A i)] (V_exec : ℝ) {V_comp : ℝ}
    (π₀ : ProperCutoffStationary N X Y A) (ρ : ExtractionStrategy N X Y V_comp) :
    NonMarkovPolicy N X Y A :=
  fun _ τ ↦
    (partProdPMF (Θ := A) (distPartition V_exec τ.currentState) fun z _ ↦
      extractedSubPolicy π₀ ρ z (infoHistory V_exec τ z)
        (restrictState z τ.currentState)).map (univPiEquiv A)

lemma extractedPolicy_apply [∀ i, Finite (A i)] (V_exec : ℝ) {V_comp : ℝ}
    (π₀ : ProperCutoffStationary N X Y A) (ρ : ExtractionStrategy N X Y V_comp)
    (t : ℕ) (τ : TrajectoryPrefix N X Y A t) :
    extractedPolicy V_exec π₀ ρ t τ =
      (partProdPMF (Θ := A) (distPartition V_exec τ.currentState) fun z _ ↦
        extractedSubPolicy π₀ ρ z (infoHistory V_exec τ z)
          (restrictState z τ.currentState)).map (univPiEquiv A) := by rfl

/-- Every `extractedPolicy` belongs to the non-Markovian group-decentralized policy class at
visibility `V_exec` (`main.tex:267`). -/
theorem isGroupDecentralizedNonMarkov_extractedPolicy [∀ i, Finite (A i)] (V_exec : ℝ)
    {V_comp : ℝ} (π₀ : ProperCutoffStationary N X Y A)
    (ρ : ExtractionStrategy N X Y V_comp) :
    IsGroupDecentralizedNonMarkov V_exec (extractedPolicy V_exec π₀ ρ) := by
  rw [isGroupDecentralizedNonMarkov_iff]
  exact ⟨extractedSubPolicy π₀ ρ, fun _ _ ↦ rfl⟩

/-- Marginal distribution of `extractedPolicy` on any active group $z \in Z_{\mathrm{exec}}(s(t))$
equals `extractedSubPolicy`. -/
theorem map_restrictAction_extractedPolicy [∀ i, Finite (A i)] (V_exec : ℝ) {V_comp : ℝ}
    (π₀ : ProperCutoffStationary N X Y A) (ρ : ExtractionStrategy N X Y V_comp)
    (t : ℕ) (τ : TrajectoryPrefix N X Y A t) {z : Finset N}
    (hz : z ∈ (distPartition V_exec τ.currentState).parts) :
    (extractedPolicy V_exec π₀ ρ t τ).map (restrictAction z) =
      extractedSubPolicy π₀ ρ z (infoHistory V_exec τ z) (restrictState z τ.currentState) := by
  rw [extractedPolicy_apply, PMF.map_comp]
  have hcomp : restrictAction z ∘ univPiEquiv A =
      fun (θ : ∀ i : (univ : Finset N), A i.1) (i : z) ↦
        θ ⟨i.1, (distPartition V_exec τ.currentState).subset hz i.2⟩ := by
    funext θ i
    simp only [Function.comp_apply, restrictAction_apply, univPiEquiv_apply]
  rw [hcomp]
  exact map_restrict_partProdPMF (distPartition V_exec τ.currentState) _ hz

/-- Definition 3 (`main.tex:270-272`): the Extended Cutoff Policy Class consists of all policies
extracted from the first stage of `M.optCutoffPolicy (V_exec + ξ) (c + η)` via any valid extraction
strategy $\rho$ for $\xi \ge 0$ and $\eta \in \mathbb N$. -/
def GeneralizedLIMDP.ExtendedCutoffPolicyClass [Fintype X] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : GeneralizedLIMDP N X Y A)
    (V_exec : ℝ) : Set (NonMarkovPolicy N X Y A) :=
  { π_exec | ∃ (ξ : ℝ) (_ : 0 ≤ ξ) (η : ℕ)
      (ρ : ExtractionStrategy N X Y (V_exec + ξ)),
      IsValidExtraction V_exec (V_exec + ξ) A ρ ∧
      π_exec = extractedPolicy V_exec
        (M.optCutoffPolicy (V_exec + ξ) (visBuffer V_exec M.R + η) 0) ρ }

/-- Canonical extracted optimal Cutoff policy $\pi^{\xi, \eta}_{\mathrm{exec}}$ (`main.tex:267`). -/
def GeneralizedLIMDP.optExtractedPolicy [Fintype X] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : GeneralizedLIMDP N X Y A)
    (V_exec ξ : ℝ) (η : ℕ) (ρ : ExtractionStrategy N X Y (V_exec + ξ)) :
    NonMarkovPolicy N X Y A :=
  extractedPolicy V_exec (M.optCutoffPolicy (V_exec + ξ) (visBuffer V_exec M.R + η) 0) ρ

lemma GeneralizedLIMDP.optExtractedPolicy_def [Fintype X] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : GeneralizedLIMDP N X Y A)
    (V_exec ξ : ℝ) (η : ℕ) (ρ : ExtractionStrategy N X Y (V_exec + ξ)) :
    M.optExtractedPolicy V_exec ξ η ρ =
      extractedPolicy V_exec (M.optCutoffPolicy (V_exec + ξ) (visBuffer V_exec M.R + η) 0) ρ := by
  rfl

theorem GeneralizedLIMDP.optExtractedPolicy_mem_extendedCutoffPolicyClass
    [Fintype X] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) {V_exec ξ : ℝ} (hξ : 0 ≤ ξ) (η : ℕ)
    {ρ : ExtractionStrategy N X Y (V_exec + ξ)}
    (hρ : IsValidExtraction V_exec (V_exec + ξ) A ρ) :
    M.optExtractedPolicy V_exec ξ η ρ ∈ M.ExtendedCutoffPolicyClass V_exec :=
  ⟨ξ, hξ, η, ρ, hρ, rfl⟩

/-- Trivial-extraction Extended Cutoff policy family parameterized by $(\xi, \eta)$, encompassing
First-Step Finite-Horizon Optimal ($\xi = 0, \eta = 0$), Finite-Horizon Cutoff ($\xi = 0$), Finite
Amalgam ($\eta = 0$), and Amalgam ($\xi, \eta \to \infty$) (`main.tex:281, 291`, Figure 2). -/
def GeneralizedLIMDP.trivialExtendedPolicy [Fintype X] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : GeneralizedLIMDP N X Y A)
    (V_exec ξ : ℝ) (η : ℕ) : NonMarkovPolicy N X Y A :=
  M.optExtractedPolicy V_exec ξ η (trivialExtraction (V_exec + ξ))

lemma GeneralizedLIMDP.trivialExtendedPolicy_def [Fintype X] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : GeneralizedLIMDP N X Y A)
    (V_exec ξ : ℝ) (η : ℕ) :
    M.trivialExtendedPolicy V_exec ξ η =
      M.optExtractedPolicy V_exec ξ η (trivialExtraction (V_exec + ξ)) := by
  rfl

theorem GeneralizedLIMDP.trivialExtendedPolicy_mem_extendedCutoffPolicyClass
    [Fintype X] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) {V_exec ξ : ℝ} (hξ : 0 ≤ ξ) (η : ℕ) :
    M.trivialExtendedPolicy V_exec ξ η ∈ M.ExtendedCutoffPolicyClass V_exec :=
  M.optExtractedPolicy_mem_extendedCutoffPolicyClass hξ η
    (isValidExtraction_trivialExtraction (by linarith) A)

end ExtractedPolicies

/-! ### Immediate-Reward Factorization Under Valid Extraction (`appendix.tex:682-685, 697`) -/

section CutoffSubRewardExec

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X]
  {Y A : N → Type*}

/-- When $z \in Z_{\mathrm{exec}}(s_p)$ with $M.R \le V_{\mathrm{exec}}$, the Cutoff subgroup reward
$r^{\mathcal C}_z$ agrees under $\{p\}$ and $\mathcal P_z = \{z, p \setminus z\}$ and equals
$r_z([s_p]_z, [a_p]_z)$ (`appendix.tex:697`). -/
theorem GeneralizedLIMDP.cutoffSubReward_eq_subgroupReward_of_mem_exec
    (M : GeneralizedLIMDP N X Y A) {V_exec : ℝ} (hRV : M.R ≤ V_exec)
    {p z : Finset N} (hz : z ⊆ p) {s_p : GroupState X Y p}
    (hz_mem : z ∈ (groupDistPartition V_exec p s_p).parts)
    {P : Finpartition p} (hP : groupDistPartition M.R p s_p ≤ P)
    (a_p : GroupAction A p) :
    M.cutoffSubReward hz s_p P a_p =
      M.subgroupReward z (restrictGroupState hz s_p) (restrictGroupAction hz a_p) := by
  have hRP : groupDistPartition M.R z (restrictGroupState hz s_p) ≤ P.restrict hz := by
    have h1 : groupDistPartition M.R p s_p ≤ groupDistPartition V_exec p s_p :=
      groupDistPartition_mono hRV p s_p
    have h2 := groupDistPartition_eq_restrict h1 hz_mem
    have hsub : (groupDistPartition V_exec p s_p).subset hz_mem = hz := rfl
    rw [hsub] at h2
    rw [← h2]
    intro q hq
    simp only [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image] at hq ⊢
    obtain ⟨hq_ne, r, hr, rfl⟩ := hq
    obtain ⟨w, hw, hrw⟩ := hP hr
    refine ⟨w ∩ z, ⟨nonempty_iff_ne_empty.1 ((nonempty_iff_ne_empty.2 hq_ne).mono
      (inter_subset_inter_right hrw)), w, hw, rfl⟩, inter_subset_inter_right hrw⟩
  rw [M.subgroupReward_eq_sum_coarse hRP, M.cutoffSubReward_def]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [restrictGroupState_trans, restrictGroupAction_trans]

end CutoffSubRewardExec

section ImmediateRewardFactorization

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]

/-- Immediate expected step reward under `extractedPolicy` decomposes over active execution
groups $z \in Z_{\mathrm{exec}}(s(t))$ and belief outcomes $b \sim \rho(I(\tau^t, z))$
(`appendix.tex:682-685`). -/
theorem GeneralizedLIMDP.expectedImmediateReward_extractedPolicy
    (M : GeneralizedLIMDP N X Y A) {V_exec V_comp : ℝ} (hRV : M.R ≤ V_exec)
    (π₀ : ProperCutoffStationary N X Y A) {ρ : ExtractionStrategy N X Y V_comp}
    (hρ : IsValidExtraction V_exec V_comp A ρ)
    (t : ℕ) (τ : TrajectoryPrefix N X Y A t) :
    ∑ a : JointAction A,
        (extractedPolicy V_exec π₀ ρ t τ a).toReal * M.jointReward τ.currentState a =
      ∑ z ∈ (distPartition V_exec τ.currentState).parts.attach,
        ∑ b : CompGroupState N X Y V_comp,
          (ρ z.1 (infoHistory V_exec τ z.1) (restrictState z.1 τ.currentState) b).toReal *
            ∑ a_p : GroupAction A b.p,
              (π₀ b.p b.state a_p).toReal *
                if hz : z.1 ⊆ b.p then
                  M.cutoffSubReward hz b.state (⊤ : Finpartition b.p) a_p
                else 0 := by
  let s := τ.currentState
  have hD : distPartition M.R s ≤ distPartition V_exec s := distPartition_mono hRV s
  have hrew : ∀ a : JointAction A,
      (extractedPolicy V_exec π₀ ρ t τ a).toReal * M.jointReward s a =
        ∑ z ∈ (distPartition V_exec s).parts.attach,
          (extractedPolicy V_exec π₀ ρ t τ a).toReal *
            M.subgroupReward z.1 (restrictState z.1 s) (restrictAction z.1 a) := fun a ↦ by
    rw [M.jointReward_eq_sum_coarse hD, mul_sum]
  rw [sum_congr rfl fun a _ ↦ hrew a, sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  have hmarg := map_restrictAction_extractedPolicy V_exec π₀ ρ t τ z.2
  have hsum_z :
      ∑ a : JointAction A, (extractedPolicy V_exec π₀ ρ t τ a).toReal *
          M.subgroupReward z.1 (restrictState z.1 s) (restrictAction z.1 a) =
        ∑ a_z : GroupAction A z.1,
          (extractedSubPolicy π₀ ρ z.1 (infoHistory V_exec τ z.1)
            (restrictState z.1 s) a_z).toReal *
            M.subgroupReward z.1 (restrictState z.1 s) a_z := by
    rw [← hmarg, sum_map_toReal_mul]
  rw [hsum_z, extractedSubPolicy_def, sum_bind_toReal_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ (ρ z.1 (infoHistory V_exec τ z.1) (restrictState z.1 s)).support
  · obtain ⟨hz, hz_mem, hstate⟩ := hρ t τ z.2 b hb
    congr 1
    simp only [hz, ↓reduceDIte]
    rw [sum_map_toReal_mul]
    refine sum_congr rfl fun a_p _ ↦ congrArg _ ?_
    rw [← hstate]
    exact (M.cutoffSubReward_eq_subgroupReward_of_mem_exec hRV hz hz_mem le_top a_p).symm
  · have hb0 : ρ z.1 (infoHistory V_exec τ z.1) (restrictState z.1 s) b = 0 :=
      not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 hb)
    rw [hb0, ENNReal.toReal_zero, zero_mul, zero_mul]

end ImmediateRewardFactorization

/-! ### Horizon-Shift Monotonicity Bounds (Lemmas 8 and 14, `appendix.tex:639-665, 946-951`) -/

section HorizonMonotonicity

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X]
  [Fintype X] [Nonempty X] {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

private lemma abs_sum_pmf_le {α : Type*} [Fintype α] (ν : PMF α) (f : α → ℝ) {B : ℝ} (_ : 0 ≤ B)
    (hf : ∀ a, |f a| ≤ B) : |∑ a : α, (ν a).toReal * f a| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have heq : (∑ a : α, |(ν a).toReal * f a|) = ∑ a : α, (ν a).toReal * |f a| :=
    sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [heq]
  exact (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg).trans_eq
    (by rw [← sum_mul, PMF.sum_toReal_eq_one, one_mul])

/-- Magnitude bound $|r^{\mathcal C}_g((s, \mathcal P), a)| \le \tilde r_g$. -/
theorem GeneralizedLIMDP.abs_cutoffSubReward_le (M : GeneralizedLIMDP N X Y A)
    {m g : Finset N} (hg : g ⊆ m) (s : GroupState X Y m)
    (P : Finpartition m) (a : GroupAction A m) :
    |M.cutoffSubReward hg s P a| ≤ M.tildeRSub g := by
  rw [M.cutoffSubReward_def]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ ↦
    M.abs_subgroupReward_le_tildeRSub _ _ _).trans
      ((sum_attach _ M.tildeRSub).trans_le (M.sum_tildeRSub_parts_le (P.restrict hg))))

/-- Uniform discounted bound $|V_{h, h + k - 1}| \le \tilde r_g / (1 - \gamma)$ on
`cutoffStepsVal`. -/
theorem GeneralizedLIMDP.abs_cutoffStepsVal_le (M : GeneralizedLIMDP N X Y A)
    (V : ℝ) {m g : Finset N} (μ : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m) (h k : ℕ)
    (s : GroupState X Y m) (P P' : Finpartition m) :
    |M.cutoffStepsVal V μ hg h k s P P'| ≤ M.tildeRSub g / (1 - M.γ) := by
  have h1m : 0 < 1 - M.γ := sub_pos.2 M.γ_lt_one
  induction k generalizing h s P P' with
  | zero =>
    rw [M.cutoffStepsVal_zero, abs_zero]
    exact div_nonneg (M.tildeRSub_nonneg g) h1m.le
  | succ k ih =>
    rw [M.cutoffStepsVal_succ]
    refine abs_sum_pmf_le (μ h s P') _ (div_nonneg (M.tildeRSub_nonneg g) h1m.le) fun a ↦ ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg M.γ_nonneg]
    have hcont : |∑ s' : GroupState X Y m, (M.cutoffStateTransition s P a s').toReal *
        M.cutoffStepsVal V μ hg (h + 1) k s'
          (cutoffNextPartition V P s') (cutoffNextPartition V P' s')| ≤
        M.tildeRSub g / (1 - M.γ) :=
      abs_sum_pmf_le (M.cutoffStateTransition s P a) _
        (div_nonneg (M.tildeRSub_nonneg g) h1m.le) (ih (h + 1) · _ _)
    have h1 := M.abs_cutoffSubReward_le hg s P a
    have h2 := mul_le_mul_of_nonneg_left hcont M.γ_nonneg
    have hident : M.tildeRSub g + M.γ * (M.tildeRSub g / (1 - M.γ)) =
        M.tildeRSub g / (1 - M.γ) := by
      field_simp [h1m.ne']
      ring
    linarith

/-- Extending a `k`-step Cutoff rollout by one final step changes its value by at most
$\gamma^k \tilde r_g$. -/
theorem GeneralizedLIMDP.abs_cutoffStepsVal_succ_sub_le (M : GeneralizedLIMDP N X Y A)
    (V : ℝ) {m g : Finset N} (μ : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m) (h k : ℕ)
    (s : GroupState X Y m) (P P' : Finpartition m) :
    |M.cutoffStepsVal V μ hg h (k + 1) s P P' - M.cutoffStepsVal V μ hg h k s P P'| ≤
      M.γ ^ k * M.tildeRSub g := by
  induction k generalizing h s P P' with
  | zero =>
    rw [M.cutoffStepsVal_succ, M.cutoffStepsVal_zero, sub_zero, pow_zero, one_mul]
    refine abs_sum_pmf_le (μ h s P') _ (M.tildeRSub_nonneg g) fun a ↦ ?_
    simp only [M.cutoffStepsVal_zero, mul_zero, sum_const_zero, add_zero]
    exact M.abs_cutoffSubReward_le hg s P a
  | succ k ih =>
    rw [M.cutoffStepsVal_succ, M.cutoffStepsVal_succ, ← sum_sub_distrib]
    simp_rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib, ← mul_sub]
    refine abs_sum_pmf_le (μ h s P') _
      (mul_nonneg (pow_nonneg M.γ_nonneg _) (M.tildeRSub_nonneg g)) fun a ↦ ?_
    rw [abs_mul, abs_of_nonneg M.γ_nonneg, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_sum_pmf_le (M.cutoffStateTransition s P a) _
      (mul_nonneg (pow_nonneg M.γ_nonneg k) (M.tildeRSub_nonneg g)) (ih (h + 1) · _ _)) M.γ_nonneg

/-- Lemma 14 (`appendix.tex:946-951`): horizon-shift bound
$|[V^{\pi_{\mathrm{comp}}}_0]_p(s, \mathcal P) - [V^{\pi_{\mathrm{comp}}}_1]_p(s, \mathcal P)| \le
\gamma^H \tilde r_p$ for any Consistent Performance Policy. -/
theorem GeneralizedLIMDP.abs_cutoffGroupValue_zero_sub_one_le (M : GeneralizedLIMDP N X Y A)
    {V : ℝ} {H : ℕ} {π : ProperCutoffHorizon N X Y A}
    (hcons : M.IsConsistentPerformancePolicy V H π) {m p : Finset N} (s : GroupState X Y m)
    {P : Finpartition m} (hP : P ≤ groupDistPartition V m s) (hp : p ∈ P.parts) :
    |M.cutoffGroupValue V π H 0 (P.subset hp) s P -
        M.cutoffGroupValue V π H 1 (P.subset hp) s P| ≤ M.γ ^ H * M.tildeRSub p := by
  rw [M.isConsistentPerformancePolicy_iff] at hcons
  obtain ⟨π_last, hprops⟩ := hcons
  let π' : ProperCutoffHorizon N X Y A := Function.update π (H + 1) π_last
  let hp' := P.subset hp
  let μ := π.toGeneral m
  let μ' := ProperCutoffHorizon.toGeneral π' m
  obtain ⟨_, _, hdisp, hcontr⟩ := hprops m s P P hP le_rfl
  have hcontr_p : M.cutoffStepsVal V μ hp' 0 H s P P ≤
      M.cutoffGroupValue V π H 1 hp' s P := by
    rw [← M.cutoffContractedGroupValue_def]
    exact hcontr p hp
  have hdisp_p : M.cutoffStepsVal V μ' hp' 1 (H + 1) s P P ≤
      M.cutoffStepsVal V μ hp' 0 (H + 1) s P P := by
    have hd := hdisp p hp
    rw [M.cutoffGroupValue_def, M.cutoffGroupValue_def, M.cutoffSubValue_def,
      M.cutoffSubValue_def] at hd
    simpa [μ, μ'] using hd
  have hv1 : M.cutoffGroupValue V π H 1 hp' s P = M.cutoffStepsVal V μ hp' 1 H s P P := by
    rcases H with _ | H <;> simp [M.cutoffGroupValue_def, M.cutoffSubValue_def, μ]
  have hv1_eq : M.cutoffStepsVal V μ hp' 1 H s P P = M.cutoffStepsVal V μ' hp' 1 H s P P := by
    suffices ∀ k h s (Q Q' : Finpartition m), (∀ t, h ≤ t → t < h + k → μ t = μ' t) →
        M.cutoffStepsVal V μ hp' h k s Q Q' = M.cutoffStepsVal V μ' hp' h k s Q Q' from
      this H 1 s P P fun t _ ht ↦ by
        funext s_q Q_q
        simp only [μ, μ', ProperCutoffHorizon.toGeneral_apply, π',
          Function.update_of_ne (by omega : t ≠ H + 1)]
    intro k
    induction k with
    | zero => intros; simp
    | succ k ih =>
      intro h s Q Q' hμ
      rw [M.cutoffStepsVal_succ, M.cutoffStepsVal_succ, hμ h le_rfl (by omega)]
      exact sum_congr rfl fun _ _ ↦ congrArg _ (congrArg _ (congrArg _ (sum_congr rfl fun s' _ ↦
        congrArg _ (ih _ s' _ _ fun t _ _ ↦ hμ t (by omega) (by omega)))))
  have hv0 : M.cutoffGroupValue V π H 0 hp' s P = M.cutoffStepsVal V μ hp' 0 (H + 1) s P P := by
    simp [M.cutoffGroupValue_def, M.cutoffSubValue_def, μ]
  rw [hv1] at hcontr_p
  change |M.cutoffGroupValue V π H 0 hp' s P - M.cutoffGroupValue V π H 1 hp' s P| ≤
      M.γ ^ H * M.tildeRSub p
  rw [hv0, hv1]
  have hdiff0 := (abs_le.1 (M.abs_cutoffStepsVal_succ_sub_le V μ hp' 0 H s P P)).2
  have hdiff1 := (abs_le.1 (M.abs_cutoffStepsVal_succ_sub_le V μ' hp' 1 H s P P)).1
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Lemma 8 (`appendix.tex:639-665`): horizon-shift bound in a `StandardLIMDP`. -/
theorem StandardLIMDP.abs_cutoffGroupValue_zero_sub_one_le (S : StandardLIMDP N X Y A)
    {V : ℝ} {H : ℕ} {π : ProperCutoffHorizon N X Y A}
    (hcons : S.toGeneralizedLIMDP.IsConsistentPerformancePolicy V H π) {m p : Finset N}
    (s : GroupState X Y m) {P : Finpartition m} (hP : P ≤ groupDistPartition V m s)
    (hp : p ∈ P.parts) :
    |S.toGeneralizedLIMDP.cutoffGroupValue V π H 0 (P.subset hp) s P -
        S.toGeneralizedLIMDP.cutoffGroupValue V π H 1 (P.subset hp) s P| ≤
      S.γ ^ H * S.toGeneralizedLIMDP.tildeRSub p := by
  simpa using S.toGeneralizedLIMDP.abs_cutoffGroupValue_zero_sub_one_le hcons s hP hp

end HorizonMonotonicity

end Papers.arxiv_2506_04215
