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

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.MetricSpace.Basic
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Distance-Chain Agent Partitions and Blockwise Product Distributions

Foundational state/action carriers, metric distance-chain partitions (`Finpartition`), partition
pair-edge sets, and blockwise product probability mass functions (`PMF`) for Locally Interdependent
Multi-Agent MDPs (`arXiv:2506.04215v1`, Section 2.1, Section 2.3, and Appendix F) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04215.AgentState`, `JointState`, `GroupState`, `JointAction`, `GroupAction`,
  `stateDist`, `restrictState`, `restrictGroupState`, `restrictAction`, `restrictGroupAction`:
  joint and subgroup multi-agent state and action spaces and overloaded metric distance on states.
- `Papers.arxiv_2506_04215.DistStepRel`, `distSetoid`, `groupDistPartition`, `distPartition`:
  transitive distance-chain equivalence relation and induced `Finpartition` of any agent subset `g`
  or all agents `Finset.univ` at threshold `K`.
- `Papers.arxiv_2506_04215.groupDistPartition_mono`, `distPartition_mono`,
  `groupDistPartition_eq_restrict`, `distPartition_restrict_eq`: monotonicity in threshold `K` and
  restriction compatibility when slicing along coarser partitions.
- `Papers.arxiv_2506_04215.partEdges`, `partComplEdges`: intra-partition pair sets $E(\mathcal P)$
  and cross-partition pair sets $E^c(\mathcal P)$.
- `Papers.arxiv_2506_04215.partProdPMF`: canonical product `PMF` gluing independent block
  distributions across the parts of a `Finpartition`.

## Source correspondence

- `main.tex:135-139, 171-173`: state/action product carriers, overloaded distance `stateDist`,
  and transitive threshold-`K` partitions $D(s)$ and $Z(s)$.
- `main.tex:150, 160, 233` & `appendix.tex:392, 398-400`: blockwise product distributions over
  partitions.
- `appendix.tex:549`: intra-block and cross-block pair sets $E(\mathcal P)$ and $E^c(\mathcal P)$.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2506_04215

/-! ### Multi-Agent State and Action Carriers -/

section Carriers

variable {N : Type*}

/-- State space $\mathcal S_i = \mathcal X \times \mathcal Y_i$ of an individual agent $i$. -/
abbrev AgentState (X : Type*) (Y : N → Type*) (i : N) : Type _ := X × Y i

/-- Joint state space $\mathcal S = \prod_{i \in \mathcal N} (\mathcal X \times \mathcal Y_i)$. -/
abbrev JointState (X : Type*) (Y : N → Type*) : Type _ := ∀ i : N, X × Y i

/-- Subgroup state space $\mathcal S_g = \prod_{i \in g} (\mathcal X \times \mathcal Y_i)$. -/
abbrev GroupState (X : Type*) (Y : N → Type*) (g : Finset N) : Type _ := ∀ i : g, X × Y i

/-- Joint action space $\mathcal A = \prod_{i \in \mathcal N} \mathcal A_i$. -/
abbrev JointAction (A : N → Type*) : Type _ := ∀ i : N, A i

/-- Subgroup action space $\mathcal A_g = \prod_{i \in g} \mathcal A_i$. -/
abbrev GroupAction (A : N → Type*) (g : Finset N) : Type _ := ∀ i : g, A i

end Carriers

section Restrictions

variable {N X : Type*} {Y A : N → Type*}

/-- Overloaded environment distance $d((x_i, y_i), (x_j, y_j)) = d(x_i, x_j)$ on agent states. -/
def stateDist [Dist X] {α β : Type*} (u : X × α) (v : X × β) : ℝ :=
  dist u.1 v.1

lemma stateDist_def [Dist X] {α β : Type*} (u : X × α) (v : X × β) :
    stateDist u v = dist u.1 v.1 := by rfl

@[simp]
lemma stateDist_apply [Dist X] {α β : Type*} (u : X × α) (v : X × β) :
    stateDist u v = dist u.1 v.1 := by rfl

lemma stateDist_self [PseudoMetricSpace X] {α : Type*} (u : X × α) :
    stateDist u u = 0 := dist_self u.1

lemma stateDist_comm [PseudoMetricSpace X] {α β : Type*} (u : X × α) (v : X × β) :
    stateDist u v = stateDist v u := dist_comm u.1 v.1

lemma stateDist_nonneg [PseudoMetricSpace X] {α β : Type*} (u : X × α) (v : X × β) :
    0 ≤ stateDist u v := dist_nonneg

lemma stateDist_triangle [PseudoMetricSpace X] {α β γ : Type*}
    (u : X × α) (v : X × β) (w : X × γ) :
    stateDist u w ≤ stateDist u v + stateDist v w := dist_triangle u.1 v.1 w.1

/-- Restriction $s_g$ of a joint state $s \in \mathcal S$ to a subset of agents $g$. -/
def restrictState (g : Finset N) (s : JointState X Y) : GroupState X Y g :=
  fun (i : g) ↦ s i.1

lemma restrictState_def (g : Finset N) (s : JointState X Y) :
    restrictState g s = fun (i : g) ↦ s i.1 := by rfl

@[simp]
lemma restrictState_apply (g : Finset N) (s : JointState X Y) (i : g) :
    restrictState g s i = s i.1 := by rfl

/-- Restriction of a subgroup state $s_{g'}$ along an inclusion $g \subseteq g'$. -/
def restrictGroupState {g g' : Finset N} (h : g ⊆ g') (s : GroupState X Y g') :
    GroupState X Y g :=
  fun (i : g) ↦ s ⟨i.1, h i.2⟩

lemma restrictGroupState_def {g g' : Finset N} (h : g ⊆ g') (s : GroupState X Y g') :
    restrictGroupState h s = fun (i : g) ↦ s ⟨i.1, h i.2⟩ := by rfl

@[simp]
lemma restrictGroupState_apply {g g' : Finset N} (h : g ⊆ g') (s : GroupState X Y g') (i : g) :
    restrictGroupState h s i = s ⟨i.1, h i.2⟩ := by rfl

@[simp]
lemma restrictGroupState_refl {g : Finset N} (s : GroupState X Y g) :
    restrictGroupState (Finset.Subset.refl g) s = s := by rfl

@[simp]
lemma restrictGroupState_trans {g₁ g₂ g₃ : Finset N} (h₁₂ : g₁ ⊆ g₂) (h₂₃ : g₂ ⊆ g₃)
    (s : GroupState X Y g₃) :
    restrictGroupState h₁₂ (restrictGroupState h₂₃ s) =
      restrictGroupState (h₁₂.trans h₂₃) s := by rfl

@[simp]
lemma restrictGroupState_restrictState {g g' : Finset N} (h : g ⊆ g') (s : JointState X Y) :
    restrictGroupState h (restrictState g' s) = restrictState g s := by rfl

/-- Restriction $a_g$ of a joint action $a \in \mathcal A$ to a subset of agents $g$. -/
def restrictAction (g : Finset N) (a : JointAction A) : GroupAction A g :=
  fun (i : g) ↦ a i.1

lemma restrictAction_def (g : Finset N) (a : JointAction A) :
    restrictAction g a = fun (i : g) ↦ a i.1 := by rfl

@[simp]
lemma restrictAction_apply (g : Finset N) (a : JointAction A) (i : g) :
    restrictAction g a i = a i.1 := by rfl

/-- Restriction of a subgroup action $a_{g'}$ along an inclusion $g \subseteq g'$. -/
def restrictGroupAction {g g' : Finset N} (h : g ⊆ g') (a : GroupAction A g') :
    GroupAction A g :=
  fun (i : g) ↦ a ⟨i.1, h i.2⟩

lemma restrictGroupAction_def {g g' : Finset N} (h : g ⊆ g') (a : GroupAction A g') :
    restrictGroupAction h a = fun (i : g) ↦ a ⟨i.1, h i.2⟩ := by rfl

@[simp]
lemma restrictGroupAction_apply {g g' : Finset N} (h : g ⊆ g') (a : GroupAction A g') (i : g) :
    restrictGroupAction h a i = a ⟨i.1, h i.2⟩ := by rfl

@[simp]
lemma restrictGroupAction_refl {g : Finset N} (a : GroupAction A g) :
    restrictGroupAction (Finset.Subset.refl g) a = a := by rfl

@[simp]
lemma restrictGroupAction_trans {g₁ g₂ g₃ : Finset N} (h₁₂ : g₁ ⊆ g₂) (h₂₃ : g₂ ⊆ g₃)
    (a : GroupAction A g₃) :
    restrictGroupAction h₁₂ (restrictGroupAction h₂₃ a) =
      restrictGroupAction (h₁₂.trans h₂₃) a := by rfl

@[simp]
lemma restrictGroupAction_restrictAction {g g' : Finset N} (h : g ⊆ g') (a : JointAction A) :
    restrictGroupAction h (restrictAction g' a) = restrictAction g a := by rfl

/-- Equivalence between functions on `Finset.univ` and functions on `N`. -/
def univPiEquiv [Fintype N] (Θ : N → Type*) :
    (∀ i : (Finset.univ : Finset N), Θ i.1) ≃ (∀ i : N, Θ i) where
  toFun f i := f ⟨i, Finset.mem_univ i⟩
  invFun g i := g i.1
  left_inv f := by ext ⟨i, _⟩; rfl
  right_inv g := by ext i; rfl

@[simp]
lemma univPiEquiv_apply [Fintype N] {Θ : N → Type*}
    (f : ∀ i : (Finset.univ : Finset N), Θ i.1) (i : N) :
    univPiEquiv Θ f i = f ⟨i, Finset.mem_univ i⟩ := by rfl

@[simp]
lemma univPiEquiv_symm_apply [Fintype N] {Θ : N → Type*}
    (g : ∀ i : N, Θ i) (i : (Finset.univ : Finset N)) :
    (univPiEquiv Θ).symm g i = g i.1 := by rfl

end Restrictions

/-! ### Transitive Distance-Chain Partitions -/

section DistanceSetoid

variable {N : Type*} {X : Type*} [PseudoMetricSpace X] {Y : N → Type*}

/-- Single-hop proximity relation inside $g$: $i, j \in g$ satisfy $d(s_i, s_j) \le K$. -/
def DistStepRel (K : ℝ) {g : Finset N} (s : GroupState X Y g) (i j : N) : Prop :=
  ∃ (hi : i ∈ g) (hj : j ∈ g), stateDist (s ⟨i, hi⟩) (s ⟨j, hj⟩) ≤ K

lemma distStepRel_iff {K : ℝ} {g : Finset N} {s : GroupState X Y g} {i j : N} :
    DistStepRel K s i j ↔
      ∃ (hi : i ∈ g) (hj : j ∈ g), stateDist (s ⟨i, hi⟩) (s ⟨j, hj⟩) ≤ K := Iff.rfl

/-- Setoid generated by transitive chains of $\le K$-distant agents inside $g$. -/
def distSetoid (K : ℝ) {g : Finset N} (s : GroupState X Y g) : Setoid N where
  r := Relation.EqvGen (DistStepRel K s)
  iseqv := Relation.EqvGen.is_equivalence _

private lemma eqvGen_distStepRel_mono {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) {g : Finset N}
    {s : GroupState X Y g} {i j : N}
    (h : Relation.EqvGen (DistStepRel K₁ s) i j) :
    Relation.EqvGen (DistStepRel K₂ s) i j := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨hx, hy, hd⟩
    exact Relation.EqvGen.rel x y ⟨hx, hy, hd.trans hK⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm x y ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans x y z ih₁ ih₂

private lemma eqvGen_restrict_of_closed {K : ℝ} {g p : Finset N} (hp : p ⊆ g)
    (s : GroupState X Y g)
    (hclosed : ∀ ⦃i j : N⦄ (hi : i ∈ p) (hj : j ∈ g),
      stateDist (s ⟨i, hp hi⟩) (s ⟨j, hj⟩) ≤ K → j ∈ p)
    {x y : N} (hxy : Relation.EqvGen (DistStepRel K s) x y) :
    (x ∈ p → y ∈ p ∧ Relation.EqvGen (DistStepRel K (restrictGroupState hp s)) x y) ∧
      (y ∈ p → x ∈ p ∧ Relation.EqvGen (DistStepRel K (restrictGroupState hp s)) x y) := by
  induction hxy with
  | rel u v huv =>
    rcases huv with ⟨hu, hv, hd⟩
    constructor
    · intro hup
      have hvp : v ∈ p := hclosed hup hv hd
      exact ⟨hvp, Relation.EqvGen.rel u v ⟨hup, hvp, hd⟩⟩
    · intro hvp
      have hup : u ∈ p := hclosed hvp hu ((stateDist_comm _ _).trans_le hd)
      exact ⟨hup, Relation.EqvGen.rel u v ⟨hup, hvp, hd⟩⟩
  | refl u =>
    exact ⟨fun hup ↦ ⟨hup, Relation.EqvGen.refl u⟩,
      fun hup ↦ ⟨hup, Relation.EqvGen.refl u⟩⟩
  | symm u v _ ih =>
    exact ⟨fun hvp ↦ ⟨(ih.2 hvp).1, Relation.EqvGen.symm u v (ih.2 hvp).2⟩,
      fun hup ↦ ⟨(ih.1 hup).1, Relation.EqvGen.symm u v (ih.1 hup).2⟩⟩
  | trans u v w _ _ ih₁ ih₂ =>
    constructor
    · intro hup
      obtain ⟨hvp, r₁⟩ := ih₁.1 hup
      obtain ⟨hwp, r₂⟩ := ih₂.1 hvp
      exact ⟨hwp, Relation.EqvGen.trans u v w r₁ r₂⟩
    · intro hwp
      obtain ⟨hvp, r₂⟩ := ih₂.2 hwp
      obtain ⟨hup, r₁⟩ := ih₁.2 hvp
      exact ⟨hup, Relation.EqvGen.trans u v w r₁ r₂⟩

private lemma eqvGen_lift_subset {K : ℝ} {g p : Finset N} (hp : p ⊆ g)
    {s : GroupState X Y g} {x y : N}
    (hrel : Relation.EqvGen (DistStepRel K (restrictGroupState hp s)) x y) :
    Relation.EqvGen (DistStepRel K s) x y := by
  induction hrel with
  | rel u v huv =>
    rcases huv with ⟨hu, hv, hd⟩
    exact Relation.EqvGen.rel u v ⟨hp hu, hp hv, hd⟩
  | refl u => exact Relation.EqvGen.refl u
  | symm u v _ ih => exact Relation.EqvGen.symm u v ih
  | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans u v w ih₁ ih₂

end DistanceSetoid

section DistancePartitions

variable {N : Type*} [DecidableEq N] {X : Type*} [PseudoMetricSpace X] {Y : N → Type*}

/-- Distance-chain partition of a subgroup $g$ at threshold $K$ induced by $s_g$. -/
def groupDistPartition (K : ℝ) (g : Finset N) (s : GroupState X Y g) : Finpartition g :=
  let dec := Classical.decRel (distSetoid K s).r
  @Finpartition.ofSetSetoid N _ (distSetoid K s) g dec

/-- Distance-chain partition of all agents $\mathcal N$ at threshold $K$ induced by $s$. -/
def distPartition [Fintype N] (K : ℝ) (s : JointState X Y) :
    Finpartition (Finset.univ : Finset N) :=
  groupDistPartition K Finset.univ (restrictState Finset.univ s)

lemma distPartition_def [Fintype N] (K : ℝ) (s : JointState X Y) :
    distPartition K s = groupDistPartition K Finset.univ (restrictState Finset.univ s) := by rfl

lemma mem_part_groupDistPartition_iff {K : ℝ} {g : Finset N} {s : GroupState X Y g}
    {i j : N} :
    j ∈ (groupDistPartition K g s).part i ↔
      i ∈ g ∧ j ∈ g ∧ Relation.EqvGen (DistStepRel K s) i j := by
  classical
  change j ∈ (@Finpartition.ofSetSetoid N _ (distSetoid K s) g _).part i ↔ _
  exact Finpartition.mem_part_ofSetSetoid_iff_rel g

lemma same_part_groupDistPartition_iff {K : ℝ} {g : Finset N} {s : GroupState X Y g}
    {p : Finset N} (hp : p ∈ (groupDistPartition K g s).parts) {i : N} (hi : i ∈ p) {j : N} :
    j ∈ p ↔ j ∈ g ∧ Relation.EqvGen (DistStepRel K s) i j := by
  have hig : i ∈ g := (groupDistPartition K g s).subset hp hi
  have hpart : (groupDistPartition K g s).part i = p := by
    have hmem : i ∈ (groupDistPartition K g s).part i :=
      (Finpartition.mem_part_self _).2 hig
    have hp_mem : (groupDistPartition K g s).part i ∈ (groupDistPartition K g s).parts :=
      (Finpartition.part_mem _).2 hig
    exact (groupDistPartition K g s).eq_of_mem_parts hp_mem hp hmem hi
  rw [← hpart, mem_part_groupDistPartition_iff]
  exact ⟨fun ⟨_, hjg, hrel⟩ ↦ ⟨hjg, hrel⟩, fun ⟨hjg, hrel⟩ ↦ ⟨hig, hjg, hrel⟩⟩

lemma same_part_of_stateDist_le {K : ℝ} {g : Finset N} {s : GroupState X Y g}
    {p : Finset N} (hp : p ∈ (groupDistPartition K g s).parts)
    {i j : N} (hi : i ∈ p) (hj : j ∈ g)
    (hd : stateDist (s ⟨i, (groupDistPartition K g s).subset hp hi⟩) (s ⟨j, hj⟩) ≤ K) :
    j ∈ p := by
  rw [same_part_groupDistPartition_iff hp hi]
  exact ⟨hj, Relation.EqvGen.rel i j ⟨(groupDistPartition K g s).subset hp hi, hj, hd⟩⟩

lemma lt_stateDist_of_ne_parts {K : ℝ} {g : Finset N} {s : GroupState X Y g}
    {p q : Finset N} (hp : p ∈ (groupDistPartition K g s).parts)
    (hq : q ∈ (groupDistPartition K g s).parts) (hpq : p ≠ q)
    {i j : N} (hi : i ∈ p) (hj : j ∈ q) :
    K < stateDist (s ⟨i, (groupDistPartition K g s).subset hp hi⟩)
      (s ⟨j, (groupDistPartition K g s).subset hq hj⟩) := by
  by_contra hle
  push Not at hle
  have hj_in_p : j ∈ p :=
    same_part_of_stateDist_le hp hi ((groupDistPartition K g s).subset hq hj) hle
  exact hpq ((groupDistPartition K g s).eq_of_mem_parts hp hq hj_in_p hj)

/-- Increasing the distance threshold $K_1 \le K_2$ produces a coarser subgroup partition. -/
theorem groupDistPartition_mono {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (g : Finset N)
    (s : GroupState X Y g) :
    groupDistPartition K₁ g s ≤ groupDistPartition K₂ g s := by
  intro p hp
  obtain ⟨i, hi⟩ := (groupDistPartition K₁ g s).nonempty_of_mem_parts hp
  have hig : i ∈ g := (groupDistPartition K₁ g s).subset hp hi
  obtain ⟨q, hq, hiq⟩ := (groupDistPartition K₂ g s).exists_mem hig
  refine ⟨q, hq, fun j hj ↦ ?_⟩
  obtain ⟨hjg, hrel⟩ := (same_part_groupDistPartition_iff hp hi).1 hj
  exact (same_part_groupDistPartition_iff hq hiq).2 ⟨hjg, eqvGen_distStepRel_mono hK hrel⟩

/-- Increasing the distance threshold $K_1 \le K_2$ produces a coarser joint partition. -/
theorem distPartition_mono [Fintype N] {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (s : JointState X Y) :
    distPartition K₁ s ≤ distPartition K₂ s :=
  groupDistPartition_mono hK Finset.univ (restrictState Finset.univ s)

private lemma eqvGen_mem_coarse_part {K : ℝ} {g : Finset N} {s : GroupState X Y g}
    {P : Finpartition g} (hP : groupDistPartition K g s ≤ P)
    {p : Finset N} (hp : p ∈ P.parts) {i j : N}
    (hrel : Relation.EqvGen (DistStepRel K s) i j) :
    (i ∈ p ↔ j ∈ p) := by
  induction hrel with
  | rel x y hxy =>
    rcases hxy with ⟨hx, hy, hd⟩
    obtain ⟨qx, hqx, hxq⟩ := (groupDistPartition K g s).exists_mem hx
    have hyq : y ∈ qx := same_part_of_stateDist_le hqx hxq hy hd
    obtain ⟨px, hpx, hqx_sub⟩ := hP hqx
    have hx_px : x ∈ px := hqx_sub hxq
    have hy_px : y ∈ px := hqx_sub hyq
    constructor
    · intro hxp
      rwa [P.eq_of_mem_parts hp hpx hxp hx_px]
    · intro hyp
      rwa [P.eq_of_mem_parts hp hpx hyp hy_px]
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- When `p ⊆ g` is closed under $\le K$-steps inside `g`, restricting `groupDistPartition K g s`
to `p` agrees identically with `groupDistPartition K p` on `s_p`. -/
theorem groupDistPartition_eq_restrict_of_closed {K : ℝ} {g p : Finset N} (hp : p ⊆ g)
    (s : GroupState X Y g)
    (hclosed : ∀ ⦃i j : N⦄ (hi : i ∈ p) (hj : j ∈ g),
      stateDist (s ⟨i, hp hi⟩) (s ⟨j, hj⟩) ≤ K → j ∈ p) :
    (groupDistPartition K g s).restrict hp =
      groupDistPartition K p (restrictGroupState hp s) := by
  have hrel_iff : ∀ {i j : N}, i ∈ p →
      (j ∈ g ∧ Relation.EqvGen (DistStepRel K s) i j ↔
        j ∈ p ∧ Relation.EqvGen (DistStepRel K (restrictGroupState hp s)) i j) := by
    intro i j hip
    constructor
    · rintro ⟨_, hrel⟩
      exact (eqvGen_restrict_of_closed hp s hclosed hrel).1 hip
    · rintro ⟨hjp, hrel⟩
      exact ⟨hp hjp, eqvGen_lift_subset hp hrel⟩
  ext q
  rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hq_ne, q', hq', rfl⟩
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hq_ne
    obtain ⟨hiq', hip⟩ := Finset.mem_inter.1 hi
    obtain ⟨r, hr, hir⟩ := (groupDistPartition K p (restrictGroupState hp s)).exists_mem hip
    suffices q' ∩ p = r by rwa [this]
    ext j
    rw [Finset.mem_inter, same_part_groupDistPartition_iff hq' hiq',
      same_part_groupDistPartition_iff hr hir]
    exact ⟨fun ⟨⟨hjg, hrel⟩, _⟩ ↦ (hrel_iff hip).1 ⟨hjg, hrel⟩,
      fun ⟨hjp, hrel⟩ ↦ ⟨(hrel_iff hip).2 ⟨hjp, hrel⟩, hjp⟩⟩
  · intro hq
    refine ⟨(groupDistPartition K p (restrictGroupState hp s)).ne_empty hq, ?_⟩
    obtain ⟨i, hiq⟩ := (groupDistPartition K p (restrictGroupState hp s)).nonempty_of_mem_parts hq
    have hip : i ∈ p := (groupDistPartition K p (restrictGroupState hp s)).subset hq hiq
    obtain ⟨q', hq', hiq'⟩ := (groupDistPartition K g s).exists_mem (hp hip)
    refine ⟨q', hq', ?_⟩
    ext j
    rw [Finset.mem_inter, same_part_groupDistPartition_iff hq' hiq',
      same_part_groupDistPartition_iff hq hiq]
    exact ⟨fun ⟨⟨hjg, hrel⟩, _⟩ ↦ (hrel_iff hip).1 ⟨hjg, hrel⟩,
      fun ⟨hjp, hrel⟩ ↦ ⟨(hrel_iff hip).2 ⟨hjp, hrel⟩, hjp⟩⟩

/-- Restricting `groupDistPartition K g s` to any block `p ∈ P.parts` of a coarser partition `P`
yields `groupDistPartition K p (restrictGroupState _ s)`. -/
theorem groupDistPartition_eq_restrict {K : ℝ} {g : Finset N} {s : GroupState X Y g}
    {P : Finpartition g} (hP : groupDistPartition K g s ≤ P) {p : Finset N} (hp : p ∈ P.parts) :
    (groupDistPartition K g s).restrict (P.subset hp) =
      groupDistPartition K p (restrictGroupState (P.subset hp) s) := by
  refine groupDistPartition_eq_restrict_of_closed (P.subset hp) s ?_
  intro i j hi hj hd
  exact (eqvGen_mem_coarse_part hP hp
    (Relation.EqvGen.rel i j ⟨P.subset hp hi, hj, hd⟩)).1 hi

/-- Restricting `distPartition K s` to any block `p ∈ P.parts` of a coarser joint partition `P`
yields `groupDistPartition K p (restrictState p s)`. -/
theorem distPartition_restrict_eq [Fintype N] {K : ℝ} {s : JointState X Y}
    {P : Finpartition (Finset.univ : Finset N)} (hP : distPartition K s ≤ P)
    {p : Finset N} (hp : p ∈ P.parts) :
    (distPartition K s).restrict (P.subset hp) =
      groupDistPartition K p (restrictState p s) :=
  groupDistPartition_eq_restrict hP hp

/-- Every block of `P.restrict (Q.subset hq)` belongs to `P.parts` whenever `P ≤ Q`. -/
lemma mem_parts_of_mem_restrict {g : Finset N} {P Q : Finpartition g} (hPQ : P ≤ Q)
    {q : Finset N} (hq : q ∈ Q.parts) {p : Finset N}
    (hp : p ∈ (P.restrict (Q.subset hq)).parts) : p ∈ P.parts := by
  rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hp
  rcases hp with ⟨hp_ne, p', hp', rfl⟩
  obtain ⟨q', hq', hp'q'⟩ := hPQ hp'
  by_cases hqq' : q' = q
  · subst hqq'
    rwa [Finset.inter_eq_left.2 hp'q']
  · exfalso
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hp_ne
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.1 (Q.disjoint hq' hq hqq') (hp'q' hx.1) hx.2

/-- Whenever `P ≤ Q`, the parts of `P` decompose as the disjoint union over `q ∈ Q.parts` of the
restricted partition `P.restrict (Q.subset hq)`. -/
lemma parts_eq_biUnion_restrict {g : Finset N} {P Q : Finpartition g} (hPQ : P ≤ Q) :
    P.parts = Q.parts.attach.biUnion
      (fun q ↦ (P.restrict (Q.subset q.2)).parts) := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · intro hp
    obtain ⟨q, hq, hpq⟩ := hPQ hp
    refine ⟨q, hq, ?_⟩
    rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
    exact ⟨P.ne_empty hp, p, hp, Finset.inter_eq_left.2 hpq⟩
  · rintro ⟨q, hq, hp⟩
    exact mem_parts_of_mem_restrict hPQ hq hp

/-- Summing an additive quantity over `P.parts` equals summing over `Q.parts` and then over
`(P.restrict (Q.subset hq)).parts` whenever `P ≤ Q`. -/
lemma sum_parts_eq_sum_restrict {g : Finset N} {P Q : Finpartition g} (hPQ : P ≤ Q)
    {M : Type*} [AddCommMonoid M] (f : Finset N → M) :
    ∑ p ∈ P.parts, f p =
      ∑ q ∈ Q.parts.attach, ∑ p ∈ (P.restrict (Q.subset q.2)).parts, f p := by
  conv_lhs => rw [parts_eq_biUnion_restrict hPQ]
  refine Finset.sum_biUnion ?_
  intro q₁ _ q₂ _ hne
  change Disjoint (P.restrict (Q.subset q₁.2)).parts (P.restrict (Q.subset q₂.2)).parts
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨x, hx⟩ := (P.restrict (Q.subset q₁.2)).nonempty_of_mem_parts hp₁
  have hx₁ : x ∈ q₁.1 := (P.restrict (Q.subset q₁.2)).subset hp₁ hx
  have hx₂ : x ∈ q₂.1 := (P.restrict (Q.subset q₂.2)).subset hp₂ hx
  exact Finset.disjoint_left.1 (Q.disjoint q₁.2 q₂.2 (fun h ↦ hne (Subtype.ext h))) hx₁ hx₂

end DistancePartitions

/-! ### Partition Pair-Edge Sets $E(\mathcal P)$ and $E^c(\mathcal P)$ -/

section PartitionEdges

variable {N : Type*} [DecidableEq N]

/-- Intra-partition ordered agent pairs
$E(\mathcal P) = \bigcup_{p \in \mathcal P} (p \times p)$. -/
def partEdges {g : Finset N} (P : Finpartition g) : Finset (N × N) :=
  P.parts.biUnion fun p ↦ p ×ˢ p

lemma partEdges_def {g : Finset N} (P : Finpartition g) :
    partEdges P = P.parts.biUnion fun p ↦ p ×ˢ p := by rfl

@[simp]
lemma mem_partEdges_iff {g : Finset N} {P : Finpartition g} {e : N × N} :
    e ∈ partEdges P ↔ ∃ p ∈ P.parts, e.1 ∈ p ∧ e.2 ∈ p := by
  simp [partEdges, Finset.mem_biUnion, Finset.mem_product]

lemma partEdges_mono {g : Finset N} {P Q : Finpartition g} (hPQ : P ≤ Q) :
    partEdges P ⊆ partEdges Q := by
  intro e he
  obtain ⟨p, hp, h1, h2⟩ := mem_partEdges_iff.1 he
  obtain ⟨q, hq, hpq⟩ := hPQ hp
  exact mem_partEdges_iff.2 ⟨q, hq, hpq h1, hpq h2⟩

lemma sum_partEdges {g : Finset N} (P : Finpartition g) {M : Type*} [AddCommMonoid M]
    (f : N → N → M) :
    ∑ e ∈ partEdges P, f e.1 e.2 = ∑ p ∈ P.parts, ∑ i ∈ p, ∑ j ∈ p, f i j := by
  rw [partEdges, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_product]
  · intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (p₁ ×ˢ p₁) (p₂ ×ˢ p₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 : e.1 ∈ p₁ := (Finset.mem_product.1 he₁).1
    have h2 : e.1 ∈ p₂ := (Finset.mem_product.1 he₂).1
    exact Finset.disjoint_left.1 (P.disjoint hp₁ hp₂ hne) h1 h2

/-- Cross-partition ordered agent pairs
$E^c(\mathcal P) = (g \times g) \setminus E(\mathcal P)$. -/
def partComplEdges {g : Finset N} (P : Finpartition g) : Finset (N × N) :=
  (g ×ˢ g) \ partEdges P

lemma partComplEdges_def {g : Finset N} (P : Finpartition g) :
    partComplEdges P = (g ×ˢ g) \ partEdges P := by rfl

@[simp]
lemma mem_partComplEdges_iff {g : Finset N} {P : Finpartition g} {e : N × N} :
    e ∈ partComplEdges P ↔ e.1 ∈ g ∧ e.2 ∈ g ∧ ¬∃ p ∈ P.parts, e.1 ∈ p ∧ e.2 ∈ p := by
  rw [partComplEdges, Finset.mem_sdiff, Finset.mem_product, mem_partEdges_iff, and_assoc]

lemma partEdges_sdiff_inf_subset_compl {g : Finset N} (P Q : Finpartition g) :
    partEdges P \ partEdges (P ⊓ Q) ⊆ partComplEdges Q := by
  intro e he
  rw [Finset.mem_sdiff, mem_partEdges_iff, mem_partEdges_iff] at he
  rcases he with ⟨⟨p, hp, h1, h2⟩, hnot⟩
  rw [mem_partComplEdges_iff]
  refine ⟨P.subset hp h1, P.subset hp h2, ?_⟩
  rintro ⟨q, hq, hq1, hq2⟩
  apply hnot
  refine ⟨p ∩ q, ?_, Finset.mem_inter.2 ⟨h1, hq1⟩, Finset.mem_inter.2 ⟨h2, hq2⟩⟩
  rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
  refine ⟨Finset.nonempty_iff_ne_empty.1 ⟨e.1, Finset.mem_inter.2 ⟨h1, hq1⟩⟩,
    (p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩

end PartitionEdges

/-! ### Blockwise Product Probability Mass Functions -/

section PartProdPMF

variable {N : Type*} [DecidableEq N]

/-- Equivalence between block-indexed dependent tuples across `P : Finpartition g` and dependent
tuples on `g`. -/
def partPiEquiv {g : Finset N} (P : Finpartition g) (Θ : N → Type*) :
    (∀ p : P.parts, ∀ i : p.1, Θ i.1) ≃ (∀ i : g, Θ i.1) :=
  (Equiv.piCurry fun (p : P.parts) (i : p.1) ↦ Θ i.1).symm.trans
    (Equiv.piCongrLeft (fun i : g ↦ Θ i.1) P.equivSigmaParts.symm)

@[simp]
lemma partPiEquiv_symm_apply {g : Finset N} (P : Finpartition g) (Θ : N → Type*)
    (h : ∀ i : g, Θ i.1) (p : P.parts) (i : p.1) :
    (partPiEquiv P Θ).symm h p i = h ⟨i.1, P.subset p.2 i.2⟩ := by
  rfl

@[simp]
lemma restrict_partPiEquiv {g : Finset N} (P : Finpartition g) (Θ : N → Type*)
    (f : ∀ p : P.parts, ∀ i : p.1, Θ i.1) (p : P.parts) (i : p.1) :
    partPiEquiv P Θ f ⟨i.1, P.subset p.2 i.2⟩ = f p i := by
  have h := (partPiEquiv P Θ).symm_apply_apply f
  exact congrFun (congrFun h p) i

/-- Product `PMF` over `g` assembled from independent block distributions on `p ∈ P.parts`. -/
def partProdPMF {g : Finset N} (P : Finpartition g) {Θ : N → Type*} [∀ i, Finite (Θ i)]
    (μ : ∀ p ∈ P.parts, PMF (∀ i : p, Θ i.1)) : PMF (∀ i : g, Θ i.1) :=
  let _ : ∀ p : P.parts, Fintype (∀ i : p.1, Θ i.1) := fun _ ↦ Fintype.ofFinite _
  (ProbabilityTheory.prodPMF fun p : P.parts ↦ μ p.1 p.2).map (partPiEquiv P Θ)

lemma partProdPMF_def {g : Finset N} (P : Finpartition g) {Θ : N → Type*} [∀ i, Finite (Θ i)]
    (μ : ∀ p ∈ P.parts, PMF (∀ i : p, Θ i.1)) :
    partProdPMF P μ =
      let _ : ∀ p : P.parts, Fintype (∀ i : p.1, Θ i.1) := fun _ ↦ Fintype.ofFinite _
      (ProbabilityTheory.prodPMF fun p : P.parts ↦ μ p.1 p.2).map (partPiEquiv P Θ) := by rfl

@[simp]
lemma partProdPMF_apply {g : Finset N} (P : Finpartition g) {Θ : N → Type*} [∀ i, Finite (Θ i)]
    (μ : ∀ p ∈ P.parts, PMF (∀ i : p, Θ i.1)) (θ : ∀ i : g, Θ i.1) :
    partProdPMF P μ θ =
      ∏ p ∈ P.parts.attach, μ p.1 p.2 (fun (i : p.1) ↦ θ ⟨i.1, P.subset p.2 i.2⟩) := by
  let _ : ∀ p : P.parts, Fintype (∀ i : p.1, Θ i.1) := fun _ ↦ Fintype.ofFinite _
  rw [partProdPMF_def, PMF.map_apply, tsum_eq_single ((partPiEquiv P Θ).symm θ)]
  · simp [ProbabilityTheory.prodPMF_apply]
    rfl
  · intro f hf
    split_ifs with hθ
    · exfalso
      apply hf
      apply (partPiEquiv P Θ).injective
      simpa using hθ.symm
    · rfl

lemma toReal_partProdPMF_apply {g : Finset N} (P : Finpartition g) {Θ : N → Type*}
    [∀ i, Finite (Θ i)] (μ : ∀ p ∈ P.parts, PMF (∀ i : p, Θ i.1)) (θ : ∀ i : g, Θ i.1) :
    (partProdPMF P μ θ).toReal =
      ∏ p ∈ P.parts.attach,
        (μ p.1 p.2 (fun (i : p.1) ↦ θ ⟨i.1, P.subset p.2 i.2⟩)).toReal := by
  rw [partProdPMF_apply, ENNReal.toReal_prod]

/-- Grouping a blockwise product `PMF` over a finer partition `P` along any coarser partition `Q`
produces the identical `PMF`. -/
theorem partProdPMF_restrict_eq {g : Finset N} {P Q : Finpartition g} (hPQ : P ≤ Q)
    {Θ : N → Type*} [∀ i, Finite (Θ i)]
    (μ : ∀ p ∈ P.parts, PMF (∀ i : p, Θ i.1)) :
    partProdPMF Q (fun _ hq ↦
      partProdPMF (P.restrict (Q.subset hq)) (fun p hp ↦
        μ p (mem_parts_of_mem_restrict hPQ hq hp))) = partProdPMF P μ := by
  ext θ
  rw [partProdPMF_apply, partProdPMF_apply]
  simp_rw [partProdPMF_apply]
  let G : Finset N → ℝ≥0∞ := fun p ↦
    if hp : p ∈ P.parts then μ p hp (fun (i : p) ↦ θ ⟨i.1, P.subset hp i.2⟩) else 1
  have hRHS : (∏ p ∈ P.parts.attach, μ p.1 p.2 (fun (i : p.1) ↦ θ ⟨i.1, P.subset p.2 i.2⟩)) =
      ∏ p ∈ P.parts, G p := by
    rw [← Finset.prod_attach (s := P.parts) (f := G)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [G, p.2]
  have hLHS : (∏ q ∈ Q.parts.attach, ∏ p ∈ (P.restrict (Q.subset q.2)).parts.attach,
      μ p.1 (mem_parts_of_mem_restrict hPQ q.2 p.2)
        (fun (i : p.1) ↦ θ ⟨i.1,
          Q.subset q.2 ((P.restrict (Q.subset q.2)).subset p.2 i.2)⟩)) =
      ∏ q ∈ Q.parts.attach, ∏ p ∈ (P.restrict (Q.subset q.2)).parts, G p := by
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← Finset.prod_attach (s := (P.restrict (Q.subset q.2)).parts) (f := G)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [G, mem_parts_of_mem_restrict hPQ q.2 p.2]
  rw [hLHS, hRHS]
  conv_rhs => rw [parts_eq_biUnion_restrict hPQ]
  rw [Finset.prod_biUnion]
  intro q₁ _ q₂ _ hne
  change Disjoint (P.restrict (Q.subset q₁.2)).parts (P.restrict (Q.subset q₂.2)).parts
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨x, hx⟩ := (P.restrict (Q.subset q₁.2)).nonempty_of_mem_parts hp₁
  have hx₁ : x ∈ q₁.1 := (P.restrict (Q.subset q₁.2)).subset hp₁ hx
  have hx₂ : x ∈ q₂.1 := (P.restrict (Q.subset q₂.2)).subset hp₂ hx
  exact Finset.disjoint_left.1 (Q.disjoint q₁.2 q₂.2 (fun h ↦ hne (Subtype.ext h))) hx₁ hx₂

/-- Marginalizing `partProdPMF P μ` onto a single block `p ∈ P.parts` recovers `μ p hp`. -/
theorem map_restrict_partProdPMF {g : Finset N} (P : Finpartition g) {Θ : N → Type*}
    [∀ i, Finite (Θ i)] (μ : ∀ p ∈ P.parts, PMF (∀ i : p, Θ i.1))
    {p : Finset N} (hp : p ∈ P.parts) :
    (partProdPMF P μ).map (fun (θ : ∀ i : g, Θ i.1) (i : p) ↦ θ ⟨i.1, P.subset hp i.2⟩) =
      μ p hp := by
  let _ : ∀ q : P.parts, Fintype (∀ i : q.1, Θ i.1) := fun _ ↦ Fintype.ofFinite _
  rw [partProdPMF_def, PMF.map_comp]
  have hcomp : ((fun (θ : ∀ i : g, Θ i.1) (i : p) ↦ θ ⟨i.1, P.subset hp i.2⟩) ∘
      partPiEquiv P Θ) = fun f ↦ f ⟨p, hp⟩ := by
    ext f i
    exact restrict_partPiEquiv P Θ f ⟨p, hp⟩ i
  rw [hcomp]
  exact ProbabilityTheory.map_eval_prodPMF (fun q : P.parts ↦ μ q.1 q.2) ⟨p, hp⟩

/-- Rewriting `partProdPMF` along an equality of `Finpartition`s. -/
lemma partProdPMF_congr {g : Finset N} {P₁ P₂ : Finpartition g} (hP : P₁ = P₂)
    {Θ : N → Type*} [∀ i, Finite (Θ i)]
    (μ₁ : ∀ p ∈ P₁.parts, PMF (∀ i : p, Θ i.1))
    (μ₂ : ∀ p ∈ P₂.parts, PMF (∀ i : p, Θ i.1))
    (hμ : ∀ (p : Finset N) (hp₁ : p ∈ P₁.parts) (hp₂ : p ∈ P₂.parts), μ₁ p hp₁ = μ₂ p hp₂) :
    partProdPMF P₁ μ₁ = partProdPMF P₂ μ₂ := by
  subst hP
  ext θ
  rw [partProdPMF_apply, partProdPMF_apply]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [hμ p.1 p.2 p.2]

end PartProdPMF

end Papers.arxiv_2506_04215
