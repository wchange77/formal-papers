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

public import Papers.arxiv_2506_04215.Partitions

/-!
# Standard and Generalized Locally Interdependent Multi-Agent MDPs

Core structures, subgroup/joint reward and transition decompositions, unit-speed support bounds,
and reward-magnitude bounds $\tilde r$, $\tilde r_g$, $\tilde r_{\mathcal P}$, and
$\tilde r_{\mathcal P}^c$ for Standard and Generalized Locally Interdependent Multi-Agent MDPs
(`arXiv:2506.04215v1`, Section 2.1 Definition 1 and Appendix C Definition 4) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2506_04215.GeneralizedLIMDP`, `StandardLIMDP`,
  `StandardLIMDP.toGeneralizedLIMDP`: Generalized (Definition 4) and Standard (Definition 1)
  Locally Interdependent Multi-Agent MDPs and canonical embedding.
- `Papers.arxiv_2506_04215.GeneralizedLIMDP.subgroupReward`, `jointReward`,
  `subgroupTransition`, `jointTransition`: subgroup and joint rewards and product transitions,
  with visibility-partition decompositions and unit-speed support bounds.
- `Papers.arxiv_2506_04215.GeneralizedLIMDP.tildeR`, `tildeRSub`, `tildeRPart`, `tildeRCompl`,
  `splitPartition`, `sum_tildeRCompl_bipartition_le_two_mul_tildeR`: reward-magnitude bounds
  $\tilde r$, $\tilde r_g$, $\tilde r_{\mathcal P}$, $\tilde r_{\mathcal P}^c$, and cross-group
  sum bound.

## Source correspondence

- Definition 1 (`main.tex:145-154`): `StandardLIMDP`, `StandardLIMDP.jointReward_eq_sum_pairs`,
  `StandardLIMDP.jointTransition_eq_prodPMF`.
- Section 2.1 (`main.tex:171-173`): `GeneralizedLIMDP.jointReward_eq_sum_coarse`,
  `GeneralizedLIMDP.tildeR`.
- Definition 4 (`appendix.tex:387-399`): `GeneralizedLIMDP`,
  `GeneralizedLIMDP.jointTransition_eq_coarse`.
- Appendix F.1 (`appendix.tex:549-551, 618, 726-729`): `tildeRSub`, `tildeRPart`, `tildeRCompl`,
  `splitPartition`, `GeneralizedLIMDP.sum_tildeRCompl_bipartition_le_two_mul_tildeR`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2506_04215

/-! ### Generalized and Standard LIMDP Structures -/

/-- Generalized Locally Interdependent Multi-Agent MDP (`appendix.tex:387-396`, Definition 4),
allowing local dependence-group transitions $P_i(s'_i \mid s_g, a_g)$ and general intra-group
pairwise rewards $\overline r_{i,j}$ subject to the unit-speed limit $d(s_i, s'_i) \le 1$. -/
structure GeneralizedLIMDP (N : Type*) [Fintype N] [DecidableEq N]
    (X : Type*) [MetricSpace X] (Y A : N → Type*) where
  /-- Dependence radius $\mathcal R \ge 0$. -/
  R : ℝ
  /-- Nonnegativity of the dependence radius $\mathcal R$. -/
  R_nonneg : 0 ≤ R
  /-- Discount factor $\gamma \in [0, 1)$. -/
  γ : ℝ
  /-- Nonnegativity of the discount factor $\gamma$. -/
  γ_nonneg : 0 ≤ γ
  /-- Strict contractivity $\gamma < 1$ of the discount factor. -/
  γ_lt_one : γ < 1
  /-- Pairwise reward function $\overline r_{i,j}(s_i, a_i, s_j, a_j)$. -/
  pairReward : ∀ i j : N, (X × Y i) → A i → (X × Y j) → A j → ℝ
  /-- Group-conditioned single-agent transition $P_i(s'_i \mid s_g, a_g)$. -/
  agentKernel : ∀ (g : Finset N) (i : g),
    GroupState X Y g → GroupAction A g → PMF (X × Y i.1)
  /-- Unit-speed movement constraint: $P_i(s'_i \mid s_g, a_g) = 0$ if $d(s_i, s'_i) > 1$. -/
  speed_limit : ∀ (g : Finset N) (i : g) (s_g : GroupState X Y g)
    (a_g : GroupAction A g) (s'_i : X × Y i.1),
    1 < stateDist (s_g i) s'_i → agentKernel g i s_g a_g s'_i = 0

/-- Standard Locally Interdependent Multi-Agent MDP (`main.tex:145-154`, Definition 1), with
independent single-agent transitions $P_i(s'_i \mid s_i, a_i)$ and $\mathcal R$-local pairwise
rewards $\overline r_{i,j}(s_i, a_i, s_j, a_j) = 0$ whenever $d(s_i, s_j) > \mathcal R$. -/
structure StandardLIMDP (N : Type*) [Fintype N] [DecidableEq N]
    (X : Type*) [MetricSpace X] (Y A : N → Type*) where
  /-- Dependence radius $\mathcal R \ge 0$. -/
  R : ℝ
  /-- Nonnegativity of the dependence radius $\mathcal R$. -/
  R_nonneg : 0 ≤ R
  /-- Discount factor $\gamma \in [0, 1)$. -/
  γ : ℝ
  /-- Nonnegativity of the discount factor $\gamma$. -/
  γ_nonneg : 0 ≤ γ
  /-- Strict contractivity $\gamma < 1$ of the discount factor. -/
  γ_lt_one : γ < 1
  /-- Pairwise reward function $\overline r_{i,j}(s_i, a_i, s_j, a_j)$. -/
  pairReward : ∀ i j : N, (X × Y i) → A i → (X × Y j) → A j → ℝ
  /-- Pairwise reward locality: $\overline r_{i,j} = 0$ whenever $d(s_i, s_j) > \mathcal R$. -/
  reward_local : ∀ (i j : N) (s_i : X × Y i) (a_i : A i) (s_j : X × Y j) (a_j : A j),
    R < stateDist s_i s_j → pairReward i j s_i a_i s_j a_j = 0
  /-- Independent single-agent transition kernel $P_i(s'_i \mid s_i, a_i)$. -/
  indepKernel : ∀ i : N, (X × Y i) → A i → PMF (X × Y i)
  /-- Unit-speed movement constraint: $P_i(s'_i \mid s_i, a_i) = 0$ if $d(s_i, s'_i) > 1$. -/
  speed_limit : ∀ (i : N) (s_i : X × Y i) (a_i : A i) (s'_i : X × Y i),
    1 < stateDist s_i s'_i → indepKernel i s_i a_i s'_i = 0

/-- Canonical embedding of a `StandardLIMDP` as a `GeneralizedLIMDP`. -/
def StandardLIMDP.toGeneralizedLIMDP {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] {Y A : N → Type*} (M : StandardLIMDP N X Y A) :
    GeneralizedLIMDP N X Y A where
  R := M.R
  R_nonneg := M.R_nonneg
  γ := M.γ
  γ_nonneg := M.γ_nonneg
  γ_lt_one := M.γ_lt_one
  pairReward := M.pairReward
  agentKernel _ i s_g a_g := M.indepKernel i.1 (s_g i) (a_g i)
  speed_limit _ i s_g a_g s'_i hd := M.speed_limit i.1 (s_g i) (a_g i) s'_i hd

@[simp]
lemma StandardLIMDP.toGeneralizedLIMDP_R {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] {Y A : N → Type*} (M : StandardLIMDP N X Y A) :
    M.toGeneralizedLIMDP.R = M.R := by rfl

@[simp]
lemma StandardLIMDP.toGeneralizedLIMDP_γ {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] {Y A : N → Type*} (M : StandardLIMDP N X Y A) :
    M.toGeneralizedLIMDP.γ = M.γ := by rfl

@[simp]
lemma StandardLIMDP.toGeneralizedLIMDP_pairReward {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] {Y A : N → Type*} (M : StandardLIMDP N X Y A) :
    M.toGeneralizedLIMDP.pairReward = M.pairReward := by rfl

/-! ### Subgroup and Joint Rewards -/

section Rewards

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}

/-- Sum of pairwise rewards $\sum_{i, j \in g} \overline r_{i,j}(s_i, a_i, s_j, a_j)$ inside a
single dependence block $g$. -/
def GeneralizedLIMDP.blockPairSum (M : GeneralizedLIMDP N X Y A) (g : Finset N)
    (s_g : GroupState X Y g) (a_g : GroupAction A g) : ℝ :=
  ∑ i : g, ∑ j : g, M.pairReward i.1 j.1 (s_g i) (a_g i) (s_g j) (a_g j)

lemma GeneralizedLIMDP.blockPairSum_def (M : GeneralizedLIMDP N X Y A) (g : Finset N)
    (s_g : GroupState X Y g) (a_g : GroupAction A g) :
    M.blockPairSum g s_g a_g =
      ∑ i : g, ∑ j : g, M.pairReward i.1 j.1 (s_g i) (a_g i) (s_g j) (a_g j) := by rfl

/-- Subgroup reward $r_p(s_p, a_p) = \sum_{g \in D(s_p)} r_g(s_g, a_g)$ (`main.tex:172, 224`). -/
def GeneralizedLIMDP.subgroupReward (M : GeneralizedLIMDP N X Y A) (p : Finset N)
    (s_p : GroupState X Y p) (a_p : GroupAction A p) : ℝ :=
  let Dp := groupDistPartition M.R p s_p
  ∑ g ∈ Dp.parts.attach,
    M.blockPairSum g.1 (restrictGroupState (Dp.subset g.2) s_p)
      (restrictGroupAction (Dp.subset g.2) a_p)

lemma GeneralizedLIMDP.subgroupReward_def (M : GeneralizedLIMDP N X Y A) (p : Finset N)
    (s_p : GroupState X Y p) (a_p : GroupAction A p) :
    M.subgroupReward p s_p a_p =
      ∑ g ∈ (groupDistPartition M.R p s_p).parts.attach,
        M.blockPairSum g.1
          (restrictGroupState ((groupDistPartition M.R p s_p).subset g.2) s_p)
          (restrictGroupAction ((groupDistPartition M.R p s_p).subset g.2) a_p) := by rfl

@[simp]
lemma GeneralizedLIMDP.subgroupReward_empty (M : GeneralizedLIMDP N X Y A)
    (s_e : GroupState X Y ∅) (a_e : GroupAction A ∅) :
    M.subgroupReward ∅ s_e a_e = 0 := by
  have hempty : (groupDistPartition M.R ∅ s_e).parts = ∅ :=
    (Finpartition.parts_eq_empty_iff (P := groupDistPartition M.R ∅ s_e)).2 rfl
  rw [GeneralizedLIMDP.subgroupReward_def]
  exact Finset.sum_eq_zero fun g _ ↦ (Finset.notMem_empty g.1 (hempty ▸ g.2)).elim

/-- Joint reward $r(s, a) = \sum_{g \in D(s)} r_g(s_g, a_g)$
(`main.tex:151`, `appendix.tex:393`). -/
def GeneralizedLIMDP.jointReward (M : GeneralizedLIMDP N X Y A)
    (s : JointState X Y) (a : JointAction A) : ℝ :=
  M.subgroupReward Finset.univ (restrictState Finset.univ s) (restrictAction Finset.univ a)

lemma GeneralizedLIMDP.jointReward_def (M : GeneralizedLIMDP N X Y A)
    (s : JointState X Y) (a : JointAction A) :
    M.jointReward s a =
      M.subgroupReward Finset.univ (restrictState Finset.univ s)
        (restrictAction Finset.univ a) := by rfl

/-- Decomposing `subgroupReward` over any partition `P` of `p` coarser than $D(s_p)$. -/
theorem GeneralizedLIMDP.subgroupReward_eq_sum_coarse (M : GeneralizedLIMDP N X Y A)
    {p : Finset N} {s_p : GroupState X Y p} {a_p : GroupAction A p}
    {P : Finpartition p} (hP : groupDistPartition M.R p s_p ≤ P) :
    M.subgroupReward p s_p a_p =
      ∑ q ∈ P.parts.attach,
        M.subgroupReward q.1 (restrictGroupState (P.subset q.2) s_p)
          (restrictGroupAction (P.subset q.2) a_p) := by
  let Dp := groupDistPartition M.R p s_p
  let f : Finset N → ℝ := fun g ↦
    if hg : g ⊆ p then
      M.blockPairSum g (restrictGroupState hg s_p) (restrictGroupAction hg a_p)
    else 0
  have hLHS : M.subgroupReward p s_p a_p = ∑ g ∈ Dp.parts, f g := by
    rw [GeneralizedLIMDP.subgroupReward_def, ← Finset.sum_attach (s := Dp.parts) (f := f)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [f, Dp.subset g.2]
  rw [hLHS, sum_parts_eq_sum_restrict hP f]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hrest : Dp.restrict (P.subset q.2) =
      groupDistPartition M.R q.1 (restrictGroupState (P.subset q.2) s_p) :=
    groupDistPartition_eq_restrict hP q.2
  rw [hrest, GeneralizedLIMDP.subgroupReward_def,
    ← Finset.sum_attach (s := (groupDistPartition M.R q.1
      (restrictGroupState (P.subset q.2) s_p)).parts) (f := f)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hsub : g.1 ⊆ q.1 :=
    (groupDistPartition M.R q.1 (restrictGroupState (P.subset q.2) s_p)).subset g.2
  have hsub_p : g.1 ⊆ p := hsub.trans (P.subset q.2)
  simp [f, hsub_p]

/-- Decomposing `jointReward` over any joint partition `P` coarser than $D(s)$
(`main.tex:172`). -/
theorem GeneralizedLIMDP.jointReward_eq_sum_coarse (M : GeneralizedLIMDP N X Y A)
    {s : JointState X Y} {a : JointAction A}
    {P : Finpartition (Finset.univ : Finset N)} (hP : distPartition M.R s ≤ P) :
    M.jointReward s a =
      ∑ z ∈ P.parts.attach,
        M.subgroupReward z.1 (restrictState z.1 s) (restrictAction z.1 a) := by
  rw [distPartition_def] at hP
  rw [GeneralizedLIMDP.jointReward_def, M.subgroupReward_eq_sum_coarse hP]
  simp

/-- In a `StandardLIMDP`, `subgroupReward p s_p a_p` equals the unrestricted double sum of
$\overline r_{i,j}$ over all $i, j \in p$ (`main.tex:141`). -/
theorem StandardLIMDP.subgroupReward_eq_sum_pairs (M : StandardLIMDP N X Y A)
    (p : Finset N) (s_p : GroupState X Y p) (a_p : GroupAction A p) :
    M.toGeneralizedLIMDP.subgroupReward p s_p a_p =
      ∑ i : p, ∑ j : p, M.pairReward i.1 j.1 (s_p i) (a_p i) (s_p j) (a_p j) := by
  let Dp := groupDistPartition M.R p s_p
  let φ : N → N → ℝ := fun i j ↦
    if hi : i ∈ p then
      if hj : j ∈ p then M.pairReward i j (s_p ⟨i, hi⟩) (a_p ⟨i, hi⟩) (s_p ⟨j, hj⟩) (a_p ⟨j, hj⟩)
      else 0
    else 0
  have hLHS : M.toGeneralizedLIMDP.subgroupReward p s_p a_p =
      ∑ e ∈ partEdges Dp, φ e.1 e.2 := by
    rw [sum_partEdges, GeneralizedLIMDP.subgroupReward_def, M.toGeneralizedLIMDP_R,
      ← Finset.sum_attach (s := Dp.parts)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [GeneralizedLIMDP.blockPairSum_def, M.toGeneralizedLIMDP_pairReward,
      ← Finset.sum_coe_sort g.1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort g.1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hip : i.1 ∈ p := Dp.subset g.2 i.2
    have hjp : j.1 ∈ p := Dp.subset g.2 j.2
    simp [φ, hip, hjp]
  have hRHS : (∑ i : p, ∑ j : p, M.pairReward i.1 j.1 (s_p i) (a_p i) (s_p j) (a_p j)) =
      ∑ e ∈ p ×ˢ p, φ e.1 e.2 := by
    rw [Finset.sum_product, ← Finset.sum_coe_sort p]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [φ, i.2, j.2]
  rw [hLHS, hRHS]
  refine Finset.sum_subset (fun e he ↦ ?_) (fun e he hnot ↦ ?_)
  · obtain ⟨g, hg, h1, h2⟩ := mem_partEdges_iff.1 he
    exact Finset.mem_product.2 ⟨Dp.subset hg h1, Dp.subset hg h2⟩
  · rcases Finset.mem_product.1 he with ⟨h1, h2⟩
    obtain ⟨g₁, hg₁, hi₁⟩ := Dp.exists_mem h1
    obtain ⟨g₂, hg₂, hj₂⟩ := Dp.exists_mem h2
    have hne : g₁ ≠ g₂ := by
      intro heq
      subst heq
      exact hnot (mem_partEdges_iff.2 ⟨g₁, hg₁, hi₁, hj₂⟩)
    have hd : M.R < stateDist (s_p ⟨e.1, h1⟩) (s_p ⟨e.2, h2⟩) :=
      lt_stateDist_of_ne_parts hg₁ hg₂ hne hi₁ hj₂
    simp [φ, h1, h2, M.reward_local _ _ _ _ _ _ hd]

/-- In a `StandardLIMDP`, `jointReward s a` equals $\sum_{i, j \in \mathcal N} \overline r_{i,j}$
(`main.tex:141`). -/
theorem StandardLIMDP.jointReward_eq_sum_pairs (M : StandardLIMDP N X Y A)
    (s : JointState X Y) (a : JointAction A) :
    M.toGeneralizedLIMDP.jointReward s a =
      ∑ i : N, ∑ j : N, M.pairReward i j (s i) (a i) (s j) (a j) := by
  rw [GeneralizedLIMDP.jointReward_def, M.subgroupReward_eq_sum_pairs]
  simp only [restrictState_apply, restrictAction_apply]
  rw [← Finset.sum_coe_sort (Finset.univ : Finset N)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort (Finset.univ : Finset N)]

end Rewards

/-! ### Subgroup and Joint Transitions -/

section Transitions

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Finite X]
  {Y A : N → Type*} [∀ i, Finite (Y i)]

/-- Dependence-block transition $P_g(s'_g \mid s_g, a_g) = \prod_{i \in g} P_i(s'_i \mid s_g, a_g)$
(`appendix.tex:383`). -/
def GeneralizedLIMDP.blockTransition (M : GeneralizedLIMDP N X Y A) (g : Finset N)
    (s_g : GroupState X Y g) (a_g : GroupAction A g) : PMF (GroupState X Y g) :=
  let _ : ∀ i : g, Fintype (X × Y i.1) := fun _ ↦ Fintype.ofFinite _
  ProbabilityTheory.prodPMF fun i : g ↦ M.agentKernel g i s_g a_g

@[simp]
lemma GeneralizedLIMDP.blockTransition_apply (M : GeneralizedLIMDP N X Y A) (g : Finset N)
    (s_g s'_g : GroupState X Y g) (a_g : GroupAction A g) :
    M.blockTransition g s_g a_g s'_g =
      ∏ i : g, M.agentKernel g i s_g a_g (s'_g i) := by
  let _ : ∀ i : g, Fintype (X × Y i.1) := fun _ ↦ Fintype.ofFinite _
  exact ProbabilityTheory.prodPMF_apply (fun i : g ↦ M.agentKernel g i s_g a_g) s'_g

/-- Subgroup transition $P_p(s'_p \mid s_p, a_p) = \prod_{g \in D(s_p)} P_g(s'_g \mid s_g, a_g)$
(`appendix.tex:398, 400`). -/
def GeneralizedLIMDP.subgroupTransition (M : GeneralizedLIMDP N X Y A) (p : Finset N)
    (s_p : GroupState X Y p) (a_p : GroupAction A p) : PMF (GroupState X Y p) :=
  let Dp := groupDistPartition M.R p s_p
  partProdPMF (Θ := fun i ↦ X × Y i) Dp fun g hg ↦
    M.blockTransition g (restrictGroupState (Dp.subset hg) s_p)
      (restrictGroupAction (Dp.subset hg) a_p)

lemma GeneralizedLIMDP.subgroupTransition_apply (M : GeneralizedLIMDP N X Y A) (p : Finset N)
    (s_p s'_p : GroupState X Y p) (a_p : GroupAction A p) :
    M.subgroupTransition p s_p a_p s'_p =
      ∏ g ∈ (groupDistPartition M.R p s_p).parts.attach,
        M.blockTransition g.1
          (restrictGroupState ((groupDistPartition M.R p s_p).subset g.2) s_p)
          (restrictGroupAction ((groupDistPartition M.R p s_p).subset g.2) a_p)
          (restrictGroupState ((groupDistPartition M.R p s_p).subset g.2) s'_p) := by
  rw [GeneralizedLIMDP.subgroupTransition, partProdPMF_apply]
  refine Finset.prod_congr rfl fun g _ ↦ ?_
  congr 1
  funext i
  simp

/-- Joint transition $P(s' \mid s, a) = \prod_{g \in D(s)} P_g(s'_g \mid s_g, a_g)$
(`main.tex:150`, `appendix.tex:392`). -/
def GeneralizedLIMDP.jointTransition (M : GeneralizedLIMDP N X Y A)
    (s : JointState X Y) (a : JointAction A) : PMF (JointState X Y) :=
  (M.subgroupTransition Finset.univ (restrictState Finset.univ s)
    (restrictAction Finset.univ a)).map (univPiEquiv fun i ↦ X × Y i)

lemma GeneralizedLIMDP.jointTransition_apply (M : GeneralizedLIMDP N X Y A)
    (s s' : JointState X Y) (a : JointAction A) :
    M.jointTransition s a s' =
      M.subgroupTransition Finset.univ (restrictState Finset.univ s)
        (restrictAction Finset.univ a) (restrictState Finset.univ s') := by
  rw [GeneralizedLIMDP.jointTransition, PMF.map_apply]
  rw [tsum_eq_single (restrictState Finset.univ s')]
  · have heq : univPiEquiv (fun i ↦ X × Y i) (restrictState Finset.univ s') = s' := by
      funext i; simp
    simp [heq]
  · intro f hf
    split_ifs with hs'
    · exfalso
      apply hf
      funext ⟨i, _⟩
      have hi := congrFun hs' i
      simpa using hi.symm
    · rfl

/-- Grouping `subgroupTransition` along any partition `P` of `p` coarser than $D(s_p)$. -/
theorem GeneralizedLIMDP.subgroupTransition_eq_coarse (M : GeneralizedLIMDP N X Y A)
    {p : Finset N} {s_p : GroupState X Y p} {a_p : GroupAction A p}
    {P : Finpartition p} (hP : groupDistPartition M.R p s_p ≤ P) :
    M.subgroupTransition p s_p a_p =
      partProdPMF (Θ := fun i ↦ X × Y i) P fun q hq ↦
        M.subgroupTransition q (restrictGroupState (P.subset hq) s_p)
          (restrictGroupAction (P.subset hq) a_p) := by
  rw [GeneralizedLIMDP.subgroupTransition, ← partProdPMF_restrict_eq hP]
  refine partProdPMF_congr rfl _ _ fun q hq _ ↦ ?_
  refine partProdPMF_congr (groupDistPartition_eq_restrict hP hq) _ _ fun g hg₁ hg₂ ↦ ?_
  simp

/-- Grouping `jointTransition` along any joint partition `P` coarser than $D(s)$
(`appendix.tex:398`). -/
theorem GeneralizedLIMDP.jointTransition_eq_coarse (M : GeneralizedLIMDP N X Y A)
    {s : JointState X Y} {a : JointAction A}
    {P : Finpartition (Finset.univ : Finset N)} (hP : distPartition M.R s ≤ P) :
    M.jointTransition s a =
      (partProdPMF (Θ := fun i ↦ X × Y i) P fun z _ ↦
        M.subgroupTransition z (restrictState z s) (restrictAction z a)).map
          (univPiEquiv fun i ↦ X × Y i) := by
  rw [distPartition_def] at hP
  rw [GeneralizedLIMDP.jointTransition, M.subgroupTransition_eq_coarse hP]
  congr 1
  exact partProdPMF_congr rfl _ _ fun z _ _ ↦ by simp

/-- Unit-speed support property for `subgroupTransition`: if any agent in `p` moves farther than
$1$, the transition probability is $0$. -/
theorem GeneralizedLIMDP.subgroupTransition_eq_zero_of_lt_stateDist
    (M : GeneralizedLIMDP N X Y A) {p : Finset N} {s_p s'_p : GroupState X Y p}
    {a_p : GroupAction A p} {i : p} (hd : 1 < stateDist (s_p i) (s'_p i)) :
    M.subgroupTransition p s_p a_p s'_p = 0 := by
  let Dp := groupDistPartition M.R p s_p
  obtain ⟨g, hg, hig⟩ := Dp.exists_mem i.2
  rw [GeneralizedLIMDP.subgroupTransition_apply]
  refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨g, hg⟩) ?_
  rw [GeneralizedLIMDP.blockTransition_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨i.1, hig⟩ : g)) ?_
  refine M.speed_limit g ⟨i.1, hig⟩ _ _ _ ?_
  simpa using hd

/-- Unit-speed support property for `jointTransition`: if any agent moves farther than $1$,
$P(s' \mid s, a) = 0$. -/
theorem GeneralizedLIMDP.jointTransition_eq_zero_of_lt_stateDist
    (M : GeneralizedLIMDP N X Y A) {s s' : JointState X Y} {a : JointAction A}
    {i : N} (hd : 1 < stateDist (s i) (s' i)) :
    M.jointTransition s a s' = 0 := by
  rw [GeneralizedLIMDP.jointTransition_apply]
  refine M.subgroupTransition_eq_zero_of_lt_stateDist (i := ⟨i, Finset.mem_univ i⟩) ?_
  simpa using hd

end Transitions

section StandardTransitions

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)]

/-- In a `StandardLIMDP`, `subgroupTransition p s_p a_p` factors into independent single-agent
kernels $\prod_{i \in p} P_i(s'_i \mid s_i, a_i)$. -/
theorem StandardLIMDP.subgroupTransition_eq_prodPMF (M : StandardLIMDP N X Y A)
    (p : Finset N) (s_p : GroupState X Y p) (a_p : GroupAction A p) :
    M.toGeneralizedLIMDP.subgroupTransition p s_p a_p =
      ProbabilityTheory.prodPMF fun i : p ↦ M.indepKernel i.1 (s_p i) (a_p i) := by
  let Dp := groupDistPartition M.R p s_p
  ext s'_p
  rw [GeneralizedLIMDP.subgroupTransition_apply, ProbabilityTheory.prodPMF_apply,
    M.toGeneralizedLIMDP_R]
  simp only [GeneralizedLIMDP.blockTransition_apply]
  let f : N → ℝ≥0∞ := fun i ↦
    if hi : i ∈ p then M.indepKernel i (s_p ⟨i, hi⟩) (a_p ⟨i, hi⟩) (s'_p ⟨i, hi⟩) else 1
  have hRHS : (∏ i : p, M.indepKernel i.1 (s_p i) (a_p i) (s'_p i)) = ∏ i ∈ p, f i := by
    rw [← Finset.prod_coe_sort p]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [f, i.2]
  have hLHS : (∏ g ∈ Dp.parts.attach, ∏ i : g.1,
      M.toGeneralizedLIMDP.agentKernel g.1 i
        (restrictGroupState (Dp.subset g.2) s_p)
        (restrictGroupAction (Dp.subset g.2) a_p)
        (restrictGroupState (Dp.subset g.2) s'_p i)) =
      ∏ g ∈ Dp.parts, ∏ i ∈ g, f i := by
    rw [← Finset.prod_attach (s := Dp.parts) (f := fun g ↦ ∏ i ∈ g, f i)]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    rw [← Finset.prod_coe_sort g.1]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hip : i.1 ∈ p := Dp.subset g.2 i.2
    simp [f, hip, StandardLIMDP.toGeneralizedLIMDP]
  rw [hLHS, hRHS]
  conv_rhs => rw [← Dp.biUnion_parts]
  rw [Finset.prod_biUnion Dp.disjoint]
  rfl

/-- In a `StandardLIMDP`, `jointTransition s a` equals $\prod_{i \in \mathcal N} P_i(s'_i \mid
s_i, a_i)$ (`main.tex:150`). -/
theorem StandardLIMDP.jointTransition_eq_prodPMF (M : StandardLIMDP N X Y A)
    (s : JointState X Y) (a : JointAction A) :
    M.toGeneralizedLIMDP.jointTransition s a =
      ProbabilityTheory.prodPMF fun i : N ↦ M.indepKernel i (s i) (a i) := by
  ext s'
  rw [GeneralizedLIMDP.jointTransition_apply, M.subgroupTransition_eq_prodPMF,
    ProbabilityTheory.prodPMF_apply, ProbabilityTheory.prodPMF_apply]
  simp only [restrictState_apply, restrictAction_apply]
  rw [← Finset.prod_coe_sort (Finset.univ : Finset N)]

end StandardTransitions

/-! ### Bipartition Helper $\mathcal P_z = \{z, p \setminus z\}$ -/

section SplitPartition

variable {N : Type*} [DecidableEq N]

/-- Two-block partition $\mathcal P_z = \{z, p \setminus z\} \setminus \{\varnothing\}$ of `p`
isolating `z ⊆ p` from `p \ z` (`appendix.tex:618, 689`). -/
def splitPartition {p z : Finset N} (hz : z ⊆ p) : Finpartition p :=
  Finpartition.ofErase ({z, p \ z} : Finset (Finset N))
    (by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact disjoint_sdiff_self_right
      · exact disjoint_sdiff_self_left
      · exact (hab rfl).elim)
    (by
      ext x
      simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl | rfl, hx⟩
        · exact hz hx
        · exact (Finset.mem_sdiff.1 hx).1
      · intro hxp
        by_cases hxz : x ∈ z
        · exact ⟨z, Or.inl rfl, hxz⟩
        · exact ⟨p \ z, Or.inr rfl, Finset.mem_sdiff.2 ⟨hxp, hxz⟩⟩)

lemma mem_parts_splitPartition_of_nonempty {p z : Finset N} (hz : z ⊆ p) (hne : z.Nonempty) :
    z ∈ (splitPartition hz).parts := by
  change z ∈ ({z, p \ z} : Finset (Finset N)).erase ∅
  exact Finset.mem_erase.2 ⟨hne.ne_empty, Finset.mem_insert_self _ _⟩

lemma sdiff_mem_parts_splitPartition_of_nonempty {p z : Finset N} (hz : z ⊆ p)
    (hne : (p \ z).Nonempty) : p \ z ∈ (splitPartition hz).parts := by
  change p \ z ∈ ({z, p \ z} : Finset (Finset N)).erase ∅
  exact Finset.mem_erase.2 ⟨hne.ne_empty, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

lemma splitPartition_coarser {p z : Finset N} {P : Finpartition p} (hzP : z ∈ P.parts) :
    P ≤ splitPartition (P.subset hzP) := by
  intro q hq
  by_cases hqz : q = z
  · subst hqz
    exact ⟨q, mem_parts_splitPartition_of_nonempty (P.subset hzP) (P.nonempty_of_mem_parts hzP),
      Finset.Subset.refl q⟩
  · have hdisj : Disjoint q z := P.disjoint hq hzP hqz
    have hsub : q ⊆ p \ z := fun x hxq ↦
      Finset.mem_sdiff.2 ⟨P.subset hq hxq, Finset.disjoint_left.1 hdisj hxq⟩
    have hne : (p \ z).Nonempty := (P.nonempty_of_mem_parts hq).mono hsub
    exact ⟨p \ z, sdiff_mem_parts_splitPartition_of_nonempty (P.subset hzP) hne, hsub⟩

end SplitPartition

/-! ### Reward-Magnitude Bounds $\tilde r$, $\tilde r_g$, $\tilde r_{\mathcal P}^c$ -/

section RewardBounds

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X]
  [Fintype X] [Nonempty X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Maximum pairwise reward magnitude $\max_{s_i, a_i, s_j, a_j} |\overline r_{i,j}|$. -/
def GeneralizedLIMDP.pairRewardMax (M : GeneralizedLIMDP N X Y A) (i j : N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun q : (X × Y i) × A i × (X × Y j) × A j ↦ |M.pairReward i j q.1 q.2.1 q.2.2.1 q.2.2.2|

lemma GeneralizedLIMDP.pairRewardMax_def (M : GeneralizedLIMDP N X Y A) (i j : N) :
    M.pairRewardMax i j = Finset.univ.sup' Finset.univ_nonempty
      fun q : (X × Y i) × A i × (X × Y j) × A j ↦ |M.pairReward i j q.1 q.2.1 q.2.2.1 q.2.2.2| := by
  rfl

lemma GeneralizedLIMDP.abs_pairReward_le (M : GeneralizedLIMDP N X Y A) (i j : N)
    (s_i : X × Y i) (a_i : A i) (s_j : X × Y j) (a_j : A j) :
    |M.pairReward i j s_i a_i s_j a_j| ≤ M.pairRewardMax i j :=
  Finset.le_sup'
    (f := fun q : (X × Y i) × A i × (X × Y j) × A j ↦
      |M.pairReward i j q.1 q.2.1 q.2.2.1 q.2.2.2|)
    (Finset.mem_univ (s_i, a_i, s_j, a_j))

lemma GeneralizedLIMDP.pairRewardMax_nonneg (M : GeneralizedLIMDP N X Y A) (i j : N) :
    0 ≤ M.pairRewardMax i j := by
  obtain ⟨s_i⟩ := (inferInstance : Nonempty (X × Y i))
  obtain ⟨a_i⟩ := (inferInstance : Nonempty (A i))
  obtain ⟨s_j⟩ := (inferInstance : Nonempty (X × Y j))
  obtain ⟨a_j⟩ := (inferInstance : Nonempty (A j))
  exact (abs_nonneg _).trans (M.abs_pairReward_le i j s_i a_i s_j a_j)

/-- Global per-step reward magnitude bound $\tilde r = \sum_{i,j \in \mathcal N}
\max |\overline r_{i,j}|$ (`main.tex:172`). -/
def GeneralizedLIMDP.tildeR (M : GeneralizedLIMDP N X Y A) : ℝ :=
  ∑ i : N, ∑ j : N, M.pairRewardMax i j

lemma GeneralizedLIMDP.tildeR_def (M : GeneralizedLIMDP N X Y A) :
    M.tildeR = ∑ i : N, ∑ j : N, M.pairRewardMax i j := by rfl

/-- Subgroup reward magnitude bound $\tilde r_g = \sum_{i,j \in g} \max |\overline r_{i,j}|$
(`appendix.tex:551`). -/
def GeneralizedLIMDP.tildeRSub (M : GeneralizedLIMDP N X Y A) (g : Finset N) : ℝ :=
  ∑ i ∈ g, ∑ j ∈ g, M.pairRewardMax i j

lemma GeneralizedLIMDP.tildeRSub_def (M : GeneralizedLIMDP N X Y A) (g : Finset N) :
    M.tildeRSub g = ∑ i ∈ g, ∑ j ∈ g, M.pairRewardMax i j := by rfl

/-- Intra-partition reward bound $\tilde r_{\mathcal P} = \sum_{(i,j) \in E(\mathcal P)}
\max |\overline r_{i,j}|$ (`appendix.tex:551`). -/
def GeneralizedLIMDP.tildeRPart (M : GeneralizedLIMDP N X Y A) {g : Finset N}
    (P : Finpartition g) : ℝ :=
  ∑ e ∈ partEdges P, M.pairRewardMax e.1 e.2

lemma GeneralizedLIMDP.tildeRPart_def (M : GeneralizedLIMDP N X Y A) {g : Finset N}
    (P : Finpartition g) :
    M.tildeRPart P = ∑ e ∈ partEdges P, M.pairRewardMax e.1 e.2 := by rfl

/-- Cross-partition reward bound $\tilde r_{\mathcal P}^c = \sum_{(i,j) \in E^c(\mathcal P)}
\max |\overline r_{i,j}|$ (`appendix.tex:551`). -/
def GeneralizedLIMDP.tildeRCompl (M : GeneralizedLIMDP N X Y A) {g : Finset N}
    (P : Finpartition g) : ℝ :=
  ∑ e ∈ partComplEdges P, M.pairRewardMax e.1 e.2

lemma GeneralizedLIMDP.tildeRCompl_def (M : GeneralizedLIMDP N X Y A) {g : Finset N}
    (P : Finpartition g) :
    M.tildeRCompl P = ∑ e ∈ partComplEdges P, M.pairRewardMax e.1 e.2 := by rfl

lemma GeneralizedLIMDP.tildeRSub_nonneg (M : GeneralizedLIMDP N X Y A) (g : Finset N) :
    0 ≤ M.tildeRSub g :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ M.pairRewardMax_nonneg i j

lemma GeneralizedLIMDP.tildeR_nonneg (M : GeneralizedLIMDP N X Y A) :
    0 ≤ M.tildeR :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ M.pairRewardMax_nonneg i j

lemma GeneralizedLIMDP.tildeRCompl_nonneg (M : GeneralizedLIMDP N X Y A) {g : Finset N}
    (P : Finpartition g) : 0 ≤ M.tildeRCompl P :=
  Finset.sum_nonneg fun e _ ↦ M.pairRewardMax_nonneg e.1 e.2

lemma GeneralizedLIMDP.sum_tildeRSub_parts_le (M : GeneralizedLIMDP N X Y A) {g : Finset N}
    (P : Finpartition g) :
    ∑ p ∈ P.parts, M.tildeRSub p ≤ M.tildeRSub g := by
  have hEq : ∑ p ∈ P.parts, M.tildeRSub p = ∑ e ∈ partEdges P, M.pairRewardMax e.1 e.2 :=
    (sum_partEdges P M.pairRewardMax).symm
  rw [hEq, GeneralizedLIMDP.tildeRSub_def, ← Finset.sum_product']
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ ↦ M.pairRewardMax_nonneg e.1 e.2)
  intro e he
  obtain ⟨p, hp, h1, h2⟩ := mem_partEdges_iff.1 he
  exact Finset.mem_product.2 ⟨P.subset hp h1, P.subset hp h2⟩

lemma GeneralizedLIMDP.tildeRSub_univ (M : GeneralizedLIMDP N X Y A) :
    M.tildeRSub Finset.univ = M.tildeR := by rfl

lemma GeneralizedLIMDP.sum_tildeRSub_parts_le_tildeR (M : GeneralizedLIMDP N X Y A)
    (P : Finpartition (Finset.univ : Finset N)) :
    ∑ p ∈ P.parts, M.tildeRSub p ≤ M.tildeR := by
  simpa [M.tildeRSub_univ] using M.sum_tildeRSub_parts_le P

lemma GeneralizedLIMDP.abs_blockPairSum_le (M : GeneralizedLIMDP N X Y A) (g : Finset N)
    (s_g : GroupState X Y g) (a_g : GroupAction A g) :
    |M.blockPairSum g s_g a_g| ≤ M.tildeRSub g := by
  rw [GeneralizedLIMDP.blockPairSum_def, GeneralizedLIMDP.tildeRSub_def]
  calc
    |∑ i : g, ∑ j : g, M.pairReward i.1 j.1 (s_g i) (a_g i) (s_g j) (a_g j)|
      ≤ ∑ i : g, |∑ j : g, M.pairReward i.1 j.1 (s_g i) (a_g i) (s_g j) (a_g j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : g, ∑ j : g, |M.pairReward i.1 j.1 (s_g i) (a_g i) (s_g j) (a_g j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : g, ∑ j : g, M.pairRewardMax i.1 j.1 :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ M.abs_pairReward_le _ _ _ _ _ _
    _ = ∑ i ∈ g, ∑ j ∈ g, M.pairRewardMax i j := by
        rw [← Finset.sum_coe_sort g]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_coe_sort g]

/-- Every subgroup reward satisfies $|r_p(s_p, a_p)| \le \tilde r_p$. -/
theorem GeneralizedLIMDP.abs_subgroupReward_le_tildeRSub (M : GeneralizedLIMDP N X Y A)
    (p : Finset N) (s_p : GroupState X Y p) (a_p : GroupAction A p) :
    |M.subgroupReward p s_p a_p| ≤ M.tildeRSub p := by
  let Dp := groupDistPartition M.R p s_p
  rw [GeneralizedLIMDP.subgroupReward_def]
  calc
    |∑ g ∈ Dp.parts.attach, M.blockPairSum g.1
        (restrictGroupState (Dp.subset g.2) s_p)
        (restrictGroupAction (Dp.subset g.2) a_p)|
      ≤ ∑ g ∈ Dp.parts.attach, |M.blockPairSum g.1
          (restrictGroupState (Dp.subset g.2) s_p)
          (restrictGroupAction (Dp.subset g.2) a_p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ Dp.parts.attach, M.tildeRSub g.1 :=
        Finset.sum_le_sum fun g _ ↦ M.abs_blockPairSum_le _ _ _
    _ = ∑ g ∈ Dp.parts, M.tildeRSub g := Finset.sum_attach Dp.parts M.tildeRSub
    _ ≤ M.tildeRSub p := M.sum_tildeRSub_parts_le Dp

/-- Every joint reward satisfies $|r(s, a)| \le \tilde r$. -/
theorem GeneralizedLIMDP.abs_jointReward_le_tildeR (M : GeneralizedLIMDP N X Y A)
    (s : JointState X Y) (a : JointAction A) :
    |M.jointReward s a| ≤ M.tildeR := by
  simpa [GeneralizedLIMDP.jointReward_def, M.tildeRSub_univ] using
    M.abs_subgroupReward_le_tildeRSub Finset.univ (restrictState Finset.univ s)
      (restrictAction Finset.univ a)

/-- Summing $\tilde r_{\mathcal P_z}^c$ over the blocks $z \in Z(s)$ of any joint partition is at
most $2 \tilde r$ (`appendix.tex:726-729`). -/
theorem GeneralizedLIMDP.sum_tildeRCompl_bipartition_le_two_mul_tildeR
    (M : GeneralizedLIMDP N X Y A) (Z : Finpartition (Finset.univ : Finset N)) :
    ∑ z ∈ Z.parts.attach, M.tildeRCompl (splitPartition (Z.subset z.2)) ≤ 2 * M.tildeR := by
  have hpart : ∀ z : Z.parts,
      M.tildeRCompl (splitPartition (Z.subset z.2)) =
        (∑ i ∈ z.1, ∑ j ∈ Finset.univ \ z.1, M.pairRewardMax i j) +
          (∑ j ∈ z.1, ∑ i ∈ Finset.univ \ z.1, M.pairRewardMax i j) := by
    intro z
    rw [GeneralizedLIMDP.tildeRCompl]
    have hset : partComplEdges (splitPartition (Z.subset z.2)) =
        (z.1 ×ˢ (Finset.univ \ z.1)) ∪ ((Finset.univ \ z.1) ×ˢ z.1) := by
      ext ⟨i, j⟩
      rw [mem_partComplEdges_iff, Finset.mem_union, Finset.mem_product, Finset.mem_product]
      simp only [Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · intro hnot
        by_cases hiz : i ∈ z.1 <;> by_cases hjz : j ∈ z.1
        · exfalso
          exact hnot ⟨z.1, mem_parts_splitPartition_of_nonempty _ ⟨i, hiz⟩, hiz, hjz⟩
        · exact Or.inl ⟨hiz, hjz⟩
        · exact Or.inr ⟨hiz, hjz⟩
        · exfalso
          have hne : (Finset.univ \ z.1).Nonempty :=
            ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiz⟩⟩
          exact hnot ⟨Finset.univ \ z.1,
            sdiff_mem_parts_splitPartition_of_nonempty _ hne,
            Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiz⟩,
            Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjz⟩⟩
      · rintro (⟨hiz, hjz⟩ | ⟨hiz, hjz⟩) ⟨q, hq, hiq, hjq⟩
        · change q ∈ ({z.1, Finset.univ \ z.1} : Finset (Finset N)).erase ∅ at hq
          rcases Finset.mem_insert.1 (Finset.mem_erase.1 hq).2 with rfl | hq'
          · exact hjz hjq
          · rw [Finset.mem_singleton.1 hq'] at hiq
            exact (Finset.mem_sdiff.1 hiq).2 hiz
        · change q ∈ ({z.1, Finset.univ \ z.1} : Finset (Finset N)).erase ∅ at hq
          rcases Finset.mem_insert.1 (Finset.mem_erase.1 hq).2 with rfl | hq'
          · exact hiz hiq
          · rw [Finset.mem_singleton.1 hq'] at hjq
            exact (Finset.mem_sdiff.1 hjq).2 hjz
    rw [hset, Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm (s := Finset.univ \ z.1)]
    · rw [Finset.disjoint_left]
      rintro ⟨i, _⟩ h1 h2
      exact (Finset.mem_sdiff.1 (Finset.mem_product.1 h2).1).2 (Finset.mem_product.1 h1).1
  simp_rw [hpart, Finset.sum_add_distrib]
  have h1 : (∑ z ∈ Z.parts.attach, ∑ i ∈ z.1, ∑ j ∈ Finset.univ \ z.1, M.pairRewardMax i j) ≤
      M.tildeR := by
    calc
      (∑ z ∈ Z.parts.attach, ∑ i ∈ z.1, ∑ j ∈ Finset.univ \ z.1, M.pairRewardMax i j)
        ≤ ∑ z ∈ Z.parts.attach, ∑ i ∈ z.1, ∑ j : N, M.pairRewardMax i j := by
          refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ M.pairRewardMax_nonneg i j
      _ = ∑ z ∈ Z.parts, ∑ i ∈ z, ∑ j : N, M.pairRewardMax i j :=
          Finset.sum_attach Z.parts fun z ↦ ∑ i ∈ z, ∑ j : N, M.pairRewardMax i j
      _ = ∑ i ∈ Z.parts.biUnion id, ∑ j : N, M.pairRewardMax i j :=
          (Finset.sum_biUnion fun p₁ hp₁ p₂ hp₂ hne ↦ Z.disjoint hp₁ hp₂ hne).symm
      _ = M.tildeR := by rw [Z.biUnion_parts, GeneralizedLIMDP.tildeR_def]
  have h2 : (∑ z ∈ Z.parts.attach, ∑ j ∈ z.1, ∑ i ∈ Finset.univ \ z.1, M.pairRewardMax i j) ≤
      M.tildeR := by
    calc
      (∑ z ∈ Z.parts.attach, ∑ j ∈ z.1, ∑ i ∈ Finset.univ \ z.1, M.pairRewardMax i j)
        ≤ ∑ z ∈ Z.parts.attach, ∑ j ∈ z.1, ∑ i : N, M.pairRewardMax i j := by
          refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ M.pairRewardMax_nonneg i j
      _ = ∑ z ∈ Z.parts, ∑ j ∈ z, ∑ i : N, M.pairRewardMax i j :=
          Finset.sum_attach Z.parts fun z ↦ ∑ j ∈ z, ∑ i : N, M.pairRewardMax i j
      _ = ∑ j ∈ Z.parts.biUnion id, ∑ i : N, M.pairRewardMax i j :=
          (Finset.sum_biUnion fun p₁ hp₁ p₂ hp₂ hne ↦ Z.disjoint hp₁ hp₂ hne).symm
      _ = ∑ j : N, ∑ i : N, M.pairRewardMax i j := by rw [Z.biUnion_parts]
      _ = M.tildeR := by rw [Finset.sum_comm, GeneralizedLIMDP.tildeR_def]
  linarith

end RewardBounds

end Papers.arxiv_2506_04215
