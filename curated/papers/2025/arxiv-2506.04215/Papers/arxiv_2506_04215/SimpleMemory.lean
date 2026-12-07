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
public import Papers.arxiv_2506_04215.Extraction
public import Papers.arxiv_2506_04215.Scalability
import TauCeti.Probability.ProbabilityMassFunction.Finite
/-!
# Simple Memory Based Extraction and Small-Visibility Optimality

Algorithm 1 (*Simple Memory Based Extraction*, `appendix.tex:315-379`) on communication histories
$I(\tau^t, z)$ and Proposition 3 (`main.tex:340-345`, `## Formalization Notes` Item 4) for
`arXiv:2506.04215v1`.
-/
public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2506_04215
open Finset ProbabilityTheory
local notation "rS" => restrictState
local notation "rGS" => restrictGroupState
local notation "rA" => restrictAction
local notation "rGA" => restrictGroupAction
local notation "gDP" => groupDistPartition
local notation "dP" => distPartition

private lemma pmf_eq_pure_iff {α : Type*} {ν : PMF α} {x : α} : ν = PMF.pure x ↔ ν x = 1 := by
  refine ⟨by rintro rfl; exact PMF.pure_apply_self x, fun hx ↦ ?_⟩
  classical
  ext y; by_cases hy : y = x
  · subst hy; rw [hx, PMF.pure_apply_self]
  · have hle : ∑ z ∈ ({x, y} : Finset α), ν z ≤ ∑' z, ν z := sum_le_tsum {x, y}
    rw [PMF.pure_apply_of_ne _ _ hy]; rw [Finset.sum_pair (Ne.symm hy), hx, ν.tsum_coe] at hle
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (by simpa))

section DeterministicLIMDP
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}
/-- Deterministic transition condition on a `GeneralizedLIMDP`
(`main.tex:340`, `## Formalization Notes` Item 4). -/
def GeneralizedLIMDP.IsDeterministic (M : GeneralizedLIMDP N X Y A) : Prop :=
  ∀ (g : Finset N) (s_g : GroupState X Y g), g ∈ (gDP M.R g s_g).parts →
    ∀ (i : g) (a_g : GroupAction A g), ∃ s'_i, M.agentKernel g i s_g a_g = PMF.pure s'_i
lemma GeneralizedLIMDP.isDeterministic_iff {M : GeneralizedLIMDP N X Y A} : M.IsDeterministic ↔
    ∀ (g : Finset N) (s_g : GroupState X Y g), g ∈ (gDP M.R g s_g).parts → ∀ (i : g) (a_g),
      ∃ s'_i, M.agentKernel g i s_g a_g = PMF.pure s'_i := Iff.rfl
/-- Unconditional point-mass single-agent kernels imply `GeneralizedLIMDP.IsDeterministic`. -/
theorem GeneralizedLIMDP.IsDeterministic.of_forall_agentKernel {M : GeneralizedLIMDP N X Y A}
    (h : ∀ (g : Finset N) (i : g) (s_g : GroupState X Y g) (a_g : GroupAction A g),
      ∃ s'_i, M.agentKernel g i s_g a_g = PMF.pure s'_i) : M.IsDeterministic := fun g _ _ i a ↦
  h g i _ a
/-- Deterministic transition condition on a `StandardLIMDP`
(`main.tex:340`, `## Formalization Notes` Item 4). -/
def StandardLIMDP.IsDeterministic (S : StandardLIMDP N X Y A) : Prop :=
  ∀ (i : N) (s_i : AgentState X Y i) (a_i : A i), ∃ s'_i, S.indepKernel i s_i a_i = PMF.pure s'_i
lemma StandardLIMDP.isDeterministic_iff {S : StandardLIMDP N X Y A} : S.IsDeterministic ↔
    ∀ i s_i a_i, ∃ s'_i, S.indepKernel i s_i a_i = PMF.pure s'_i := Iff.rfl
/-- Embedding a deterministic `StandardLIMDP` yields a deterministic `GeneralizedLIMDP`. -/
theorem StandardLIMDP.IsDeterministic.toGeneralizedLIMDP [Finite X] [∀ i, Finite (Y i)]
    {S : StandardLIMDP N X Y A} (hS : S.IsDeterministic) :
    S.toGeneralizedLIMDP.IsDeterministic := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : ∀ i, Fintype (Y i) := fun _ ↦ Fintype.ofFinite _
  intro g s_g hg i a_g; let f : GroupState X Y g := fun j ↦ (hS j.1 (s_g j) (a_g j)).choose
  have hsub1 : S.toGeneralizedLIMDP.subgroupTransition g s_g a_g f = 1 := by
    rw [S.subgroupTransition_eq_prodPMF, prodPMF_apply]
    exact prod_eq_one fun j _ ↦ by rw [(hS j.1 (s_g j) (a_g j)).choose_spec, PMF.pure_apply_self]
  let Dg := gDP S.toGeneralizedLIMDP.R g s_g
  have hparts : Dg.parts = {g} := Subset.antisymm (fun q hq ↦ mem_singleton.2 (by
    obtain ⟨x, hxq⟩ := Dg.nonempty_of_mem_parts hq
    exact Dg.eq_of_mem_parts hq hg hxq (Dg.subset hq hxq))) (singleton_subset_iff.2 hg)
  rw [S.toGeneralizedLIMDP.subgroupTransition_apply, prod_eq_single ⟨g, hg⟩
    (fun q _ hne ↦ (hne (Subtype.ext (mem_singleton.1 (hparts ▸ q.2)))).elim)
    (fun h ↦ (h (mem_attach _ _)).elim), show Dg.subset hg = Subset.refl g from rfl,
    restrictGroupState_refl, restrictGroupAction_refl, restrictGroupState_refl,
    S.toGeneralizedLIMDP.blockTransition_apply] at hsub1
  let u : g → ℝ≥0∞ := fun j ↦ S.toGeneralizedLIMDP.agentKernel g j s_g a_g (f j)
  have hmul : u i * ∏ j ∈ univ.erase i, u j = 1 := by rwa [mul_prod_erase univ u (mem_univ i)]
  have hrest : ∏ j ∈ univ.erase i, u j ≤ 1 := prod_le_one fun _ _ ↦ PMF.coe_le_one _ _
  exact ⟨f i, pmf_eq_pure_iff.2 (le_antisymm (PMF.coe_le_one _ _)
    (hmul.symm.trans_le ((mul_le_mul_of_nonneg_left hrest zero_le).trans_eq (mul_one (u i)))))⟩
/-- Under `M.IsDeterministic`, every `subgroupTransition` is a point mass `PMF.pure s'_p`. -/
theorem GeneralizedLIMDP.IsDeterministic.exists_subgroupTransition_eq_pure
    [Finite X] [∀ i, Finite (Y i)] {M : GeneralizedLIMDP N X Y A} (hdet : M.IsDeterministic)
    (p : Finset N) (s_p : GroupState X Y p) (a_p : GroupAction A p) :
    ∃ s'_p : GroupState X Y p, M.subgroupTransition p s_p a_p = PMF.pure s'_p := by
  let Dp := gDP M.R p s_p
  have hblk : ∀ g : Dp.parts, ∃ s'_g : GroupState X Y g.1, M.blockTransition g.1
      (rGS (Dp.subset g.2) s_p) (rGA (Dp.subset g.2) a_p) = PMF.pure s'_g := fun g ↦ by
    have hg : g.1 ∈ (gDP M.R g.1 (rGS (Dp.subset g.2) s_p)).parts := by
      rw [← groupDistPartition_eq_restrict (le_rfl : Dp ≤ Dp) g.2, Finpartition.parts_restrict,
        bot_eq_empty, mem_erase, mem_image]; exact ⟨Dp.ne_empty g.2, g.1, g.2, inter_self g.1⟩
    let f : GroupState X Y g.1 := fun i ↦ (hdet g.1 _ hg i (rGA (Dp.subset g.2) a_p)).choose
    refine ⟨f, pmf_eq_pure_iff.2 ?_⟩; rw [M.blockTransition_apply]; exact prod_eq_one fun i _ ↦ by
      rw [(hdet g.1 _ hg i (rGA (Dp.subset g.2) a_p)).choose_spec, PMF.pure_apply_self]
  let s'_p : GroupState X Y p := partPiEquiv Dp (fun i ↦ X × Y i) fun g ↦ (hblk g).choose
  refine ⟨s'_p, pmf_eq_pure_iff.2 ?_⟩; rw [M.subgroupTransition_apply]
  exact prod_eq_one fun g _ ↦ by rw [(hblk g).choose_spec,
    show rGS (Dp.subset g.2) s'_p = (hblk g).choose by funext i; simp [s'_p], PMF.pure_apply_self]
/-- Under `M.IsDeterministic`, every `jointTransition` is a point mass `PMF.pure s'`. -/
theorem GeneralizedLIMDP.IsDeterministic.exists_jointTransition_eq_pure
    [Finite X] [∀ i, Finite (Y i)] {M : GeneralizedLIMDP N X Y A} (hdet : M.IsDeterministic)
    (s : JointState X Y) (a : JointAction A) : ∃ s', M.jointTransition s a = PMF.pure s' := by
  obtain ⟨s'_u, hs'_u⟩ := hdet.exists_subgroupTransition_eq_pure univ (rS univ s) (rA univ a)
  refine ⟨univPiEquiv (fun i ↦ X × Y i) s'_u, pmf_eq_pure_iff.2 ?_⟩
  rw [M.jointTransition_apply, hs'_u, show rS univ (univPiEquiv (fun i ↦ X × Y i) s'_u) = s'_u by
    funext i; simp, PMF.pure_apply_self]
end DeterministicLIMDP

section HistorySlicing
/-- Current execution step $t = \sup \{u \mid \exists o, (o, u) \in H\}$ (`main.tex:160`). -/
def historyTime {N X : Type*} {Y : N → Type*} (H : Set (GroupObs N X Y × ℕ)) : ℕ :=
  sSup (Prod.snd '' H)
lemma historyTime_def {N X : Type*} {Y : N → Type*} (H : Set (GroupObs N X Y × ℕ)) :
    historyTime H = sSup (Prod.snd '' H) := by rfl
/-- Reconstructs upstream communication history $I(\tau^{t_0}, z')$ at `(prev, t₀)` purely from
downstream history $H$ (`main.tex:160`, `appendix.tex:335`). -/
def sliceHistory {N X : Type*} [DecidableEq N] {Y : N → Type*}
    (H : Set (GroupObs N X Y × ℕ)) (t₀ : ℕ) (prev : GroupObs N X Y) : Set (GroupObs N X Y × ℕ) :=
  { x | x ∈ H ∧ ∃ hx : x.2 ≤ t₀, ∃ c : ∀ u, x.2 ≤ u → u ≤ t₀ → GroupObs N X Y,
      c x.2 le_rfl hx = x.1 ∧ c t₀ hx le_rfl = prev ∧ (∀ u h₁ h₂, (c u h₁ h₂, u) ∈ H) ∧
      ∀ u h₁ (h₂ : u < t₀), ((c u h₁ h₂.le).1 ∩ (c (u + 1) (Nat.le_succ_of_le h₁) h₂).1).Nonempty }
lemma mem_sliceHistory_iff {N X : Type*} [DecidableEq N] {Y : N → Type*}
    {H : Set (GroupObs N X Y × ℕ)} {t₀ : ℕ} {prev : GroupObs N X Y} {x : GroupObs N X Y × ℕ} :
    x ∈ sliceHistory H t₀ prev ↔ x ∈ H ∧ ∃ hx : x.2 ≤ t₀,
      ∃ c : ∀ u, x.2 ≤ u → u ≤ t₀ → GroupObs N X Y,
        c x.2 le_rfl hx = x.1 ∧ c t₀ hx le_rfl = prev ∧ (∀ u h₁ h₂, (c u h₁ h₂, u) ∈ H) ∧ ∀ u h₁
          (h₂ : u < t₀), ((c u h₁ h₂.le).1 ∩ (c (u + 1) (Nat.le_succ_of_le h₁) h₂).1).Nonempty :=
  Iff.rfl
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}
lemma le_of_mem_infoHistory {V : ℝ} {t : ℕ} {τ : TrajectoryPrefix N X Y A t} {z : Finset N}
    {obs : GroupObs N X Y × ℕ} (hobs : obs ∈ infoHistory V τ z) : obs.2 ≤ t := by
  obtain ⟨t', ht', _, _, rfl⟩ := mem_infoHistory_iff.1 hobs; exact ht'
private lemma mem_parts_and_eq_of_mem_infoHistory {V : ℝ} {t : ℕ} {τ : TrajectoryPrefix N X Y A t}
    {z : Finset N} {gobs : GroupObs N X Y} {u : ℕ} (h : (gobs, u) ∈ infoHistory V τ z) :
    ∃ hu : u ≤ t, IsCommChain V τ u hu gobs.1 z ∧
      gobs.1 ∈ (dP V (τ.states ⟨u, Nat.lt_succ_of_le hu⟩)).parts ∧
      gobs = ⟨gobs.1, rS gobs.1 (τ.states ⟨u, Nat.lt_succ_of_le hu⟩)⟩ := by
  obtain ⟨t', ht', z', hchain, heq⟩ := mem_infoHistory_iff.1 h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  obtain ⟨c, hc₀, _, hparts, _⟩ := (isCommChain_iff V τ u ht' z' z).1 hchain
  exact ⟨ht', hchain, by simpa [hc₀] using hparts u le_rfl ht', rfl⟩
/-- At step $u = t$, the only observation in $I(\tau^t, z)$ is $(z, s_z(t))$ itself. -/
theorem eq_of_mem_infoHistory_top {V : ℝ} {t : ℕ} {τ : TrajectoryPrefix N X Y A t} {z : Finset N}
    {gobs : GroupObs N X Y} (h : (gobs, t) ∈ infoHistory V τ z) :
    gobs = ⟨z, rS z τ.currentState⟩ := by
  obtain ⟨ht, hchain, _, hgobs⟩ := mem_parts_and_eq_of_mem_infoHistory h
  obtain ⟨_, hc₀, hct, _, _⟩ := (isCommChain_iff V τ t ht gobs.1 z).1 hchain
  have hz_eq : gobs.1 = z := hc₀.symm.trans hct
  have hst : τ.states ⟨t, Nat.lt_succ_of_le ht⟩ = τ.currentState := τ.currentState_def.symm
  rw [hgobs, hst]; subst hz_eq; rfl
/-- Recovering current step $t$ from $I(\tau^t, z)$ for any active group $z \in Z_V(s(t))$. -/
theorem historyTime_infoHistory {V : ℝ} {t : ℕ} (τ : TrajectoryPrefix N X Y A t) {z : Finset N}
    (hz : z ∈ (dP V τ.currentState).parts) : historyTime (infoHistory V τ z) = t := by
  rw [historyTime_def]; have hmem : t ∈ Prod.snd '' infoHistory V τ z :=
    ⟨(⟨z, rS z τ.currentState⟩, t), mem_infoHistory_self τ hz, rfl⟩
  exact le_antisymm (csSup_le ⟨t, hmem⟩ fun _ ⟨_, hobs, h⟩ ↦ h ▸ le_of_mem_infoHistory hobs)
    (le_csSup ⟨t, by rintro _ ⟨_, hobs, rfl⟩; exact le_of_mem_infoHistory hobs⟩ hmem)
private lemma mem_infoHistory_pred_of_inter_nonempty {V : ℝ} {t₀ : ℕ}
    (τ : TrajectoryPrefix N X Y A (t₀ + 1)) {z : Finset N} (hz : z ∈ (dP V τ.currentState).parts)
    {z' : Finset N} (hz' : z' ∈ (dP V (τ.states ⟨t₀, Nat.lt_succ_of_le (Nat.le_succ t₀)⟩)).parts)
    (hinter : (z' ∩ z).Nonempty) :
    (⟨z', rS z' (τ.states ⟨t₀, Nat.lt_succ_of_le (Nat.le_succ t₀)⟩)⟩, t₀) ∈ infoHistory V τ z := by
  rw [mem_infoHistory_iff]; refine ⟨t₀, Nat.le_succ t₀, z', (isCommChain_iff V τ t₀ _ z' z).2
    ⟨fun u _ _ ↦ if u = t₀ then z' else z, by simp, by simp, ?_, ?_⟩, rfl⟩
  · intro u _ hu₂; by_cases hu : u = t₀
    · subst hu; simpa using hz'
    · obtain rfl : u = t₀ + 1 := by omega
      simp only [hu, ↓reduceIte]; rw [τ.currentState_def] at hz; exact hz
  · intro u _ _; obtain rfl : u = t₀ := by omega
    simpa using hinter
private lemma eq_of_mem_infoHistory_pred {V : ℝ} {t₀ : ℕ} {τ : TrajectoryPrefix N X Y A (t₀ + 1)}
    {z : Finset N} {prev : GroupObs N X Y} (hprev : (prev, t₀) ∈ infoHistory V τ z) {i : N}
    (hi : i ∈ prev.1) {z' : Finset N}
    (hz' : z' ∈ (dP V (τ.states ⟨t₀, Nat.lt_succ_of_le (Nat.le_succ t₀)⟩)).parts) (hiz' : i ∈ z') :
    prev = ⟨z', rS z' (τ.states ⟨t₀, Nat.lt_succ_of_le (Nat.le_succ t₀)⟩)⟩ := by
  obtain ⟨ht₀, _, hp_parts, hprev_eq⟩ := mem_parts_and_eq_of_mem_infoHistory hprev
  have heq_z := (dP V (τ.states ⟨t₀, Nat.lt_succ_of_le ht₀⟩)).eq_of_mem_parts hp_parts hz' hi hiz'
  rw [hprev_eq]; subst heq_z; rfl
/-- Exact reconstruction of $I(\tau^{t_0}, z')$ from $I(\tau^{t_0 + 1}, z)$ via `sliceHistory`
(`main.tex:160`, `appendix.tex:334-335`). -/
theorem sliceHistory_infoHistory_eq {V : ℝ} {t₀ : ℕ} (τ : TrajectoryPrefix N X Y A (t₀ + 1))
    {z : Finset N} (hz : z ∈ (dP V τ.currentState).parts) {z' : Finset N}
    (hz' : z' ∈ (dP V (τ.states ⟨t₀, Nat.lt_succ_of_le (Nat.le_succ t₀)⟩)).parts)
    (hinter : (z' ∩ z).Nonempty) : sliceHistory (infoHistory V τ z) t₀
      ⟨z', rS z' (τ.states ⟨t₀, Nat.lt_succ_of_le (Nat.le_succ t₀)⟩)⟩ =
      infoHistory V (τ.truncate (Nat.le_succ t₀)) z' := by
  refine Set.ext fun x ↦ (mem_sliceHistory_iff.trans ?_).trans mem_infoHistory_iff.symm; constructor
  · rintro ⟨_, hx_le, ch, hc_init, hc_end, hc_mem, hc_ov⟩
    refine ⟨x.2, hx_le, x.1.1, (isCommChain_iff V _ x.2 hx_le x.1.1 z').2
      ⟨fun u hu₁ hu₂ ↦ (ch u hu₁ hu₂).1, by dsimp only; rw [hc_init], by dsimp only; rw [hc_end],
        fun u hu₁ hu₂ ↦ ?_, hc_ov⟩, ?_⟩
    · obtain ⟨_, _, hpart, _⟩ := mem_parts_and_eq_of_mem_infoHistory (hc_mem u hu₁ hu₂)
      simpa using hpart
    · obtain ⟨_, _, _, hgobs⟩ := mem_parts_and_eq_of_mem_infoHistory (hc_mem x.2 le_rfl hx_le)
      rw [hc_init] at hgobs; exact Prod.ext (by simpa using hgobs) rfl
  · rintro ⟨u₀, hu₀, z₀, hchain, rfl⟩
    obtain ⟨c, hc₀, hct₀, hc_parts, hc_ov⟩ := (isCommChain_iff V _ u₀ hu₀ z₀ z').1 hchain
    have hmem_k : ∀ (k : ℕ) (hk₁ : u₀ ≤ k) (hk₂ : k ≤ t₀), (⟨c k hk₁ hk₂, rS (c k hk₁ hk₂)
        (τ.states ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hk₂)⟩)⟩, k) ∈ infoHistory V τ z := by
      intro k hk₁ hk₂; rw [mem_infoHistory_iff]
      refine ⟨k, Nat.le_succ_of_le hk₂, c k hk₁ hk₂, (isCommChain_iff V τ k _ _ z).2
        ⟨fun v hv₁ _ ↦ if hv : v ≤ t₀ then c v (hk₁.trans hv₁) hv else z,
          by simp [hk₂], by simp, ?_, ?_⟩, rfl⟩
      · intro v hv₁ hv₂; by_cases hv : v ≤ t₀
        · simpa [hv] using hc_parts v (hk₁.trans hv₁) hv
        · obtain rfl : v = t₀ + 1 := by omega
          simp only [hv, ↓reduceDIte]; rw [τ.currentState_def] at hz; exact hz
      · intro v hv₁ _; by_cases hv_lt : v < t₀
        · simpa [hv_lt.le, hv_lt] using hc_ov v (hk₁.trans hv₁) hv_lt
        · obtain rfl : v = t₀ := by omega
          simpa [Nat.not_le_of_gt (Nat.lt_succ_self v), hct₀] using hinter
    refine ⟨by have h0 := hmem_k u₀ le_rfl hu₀; rw [hc₀] at h0; simpa using h0, hu₀,
      fun k hk₁ hk₂ ↦ ⟨c k hk₁ hk₂, rS (c k hk₁ hk₂)
        (τ.states ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hk₂)⟩)⟩,
      by dsimp only; rw [TrajectoryPrefix.states_truncate]; subst hc₀; rfl,
      by dsimp only; subst hct₀; rfl, hmem_k, hc_ov⟩
end HistorySlicing
/-- Agent-by-agent memory table $M_{i,j}(t)$ (`appendix.tex:328, 375-376`). -/
abbrev MemoryTable (N X : Type*) (Y : N → Type*) : Type _ :=
  ∀ (_ : N) (j : N), Option (AgentState X Y j × ℕ)
/-- Consolidated group memory $M_{z, j}$ (`appendix.tex:340, 345, 376`). -/
abbrev GroupMemory (N X : Type*) (Y : N → Type*) : Type _ := ∀ j : N, Option (AgentState X Y j × ℕ)
/-- Known-agent set $\{j \in \mathcal N \mid M_{z,j} \ne \mathrm{None}\}$ (`appendix.tex:350`). -/
def beliefAgents {N X : Type*} [Fintype N] {Y : N → Type*} (gm : GroupMemory N X Y) : Finset N :=
  univ.filter fun j ↦ (gm j).isSome
/-- Consolidated belief state $s^{\mathrm{belief}}$ (`appendix.tex:350`). -/
def beliefFullState {N X : Type*} [Fintype N] {Y : N → Type*} (gm : GroupMemory N X Y) :
    GroupState X Y (beliefAgents gm) := fun j ↦ ((gm j.1).get (mem_filter.1 j.2).2).1
private lemma beliefFullState_apply_of_eq_some {N X : Type*} [Fintype N] {Y : N → Type*}
    {gm : GroupMemory N X Y} (j : beliefAgents gm) {st : AgentState X Y j.1} {u : ℕ}
    (h : gm j.1 = some (st, u)) : beliefFullState gm j = st := by
  dsimp only [beliefFullState]; generalize_proofs hp; revert hp; rw [h]; intro _; rfl
section SimpleMemoryComponents
variable {N : Type*} [DecidableEq N] {X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
/-- Self-observation update $M_{i,i}(t) \leftarrow (s_i(t), t)$ (`appendix.tex:340`). -/
def updateCurrMem (t : ℕ) (z : Finset N) (s_z : GroupState X Y z)
    (prevMem : MemoryTable N X Y) : MemoryTable N X Y :=
  fun i j ↦ if h : i ∈ z ∧ i = j then some (h.2 ▸ s_z ⟨i, h.1⟩, t) else prevMem i j
/-- Group memory consolidation selecting the most recent observation (`appendix.tex:340, 345`). -/
def consolidateGroupMemory (t : ℕ) (z : Finset N) (s_z : GroupState X Y z)
    (memCurr : MemoryTable N X Y) : GroupMemory N X Y := fun j ↦
  if hj : j ∈ z then some (s_z ⟨j, hj⟩, t) else
    let S := z.filter fun i ↦ (memCurr i j).isSome
    if hne : S.Nonempty then
      memCurr (exists_mem_eq_sup' hne fun i ↦ ((memCurr i j).map Prod.snd).getD 0).choose j
    else none
private lemma top_le_groupDistPartition_of_mem_parts {V_comp : ℝ} {B z' : Finset N}
    {s_B : GroupState X Y B} (hz' : z' ∈ (gDP V_comp B s_B).parts) :
    (⊤ : Finpartition z') ≤ gDP V_comp z' (rGS ((gDP V_comp B s_B).subset hz') s_B) := by
  rw [← groupDistPartition_eq_restrict (le_rfl : gDP V_comp B s_B ≤ gDP V_comp B s_B) hz']
  intro q hq; obtain rfl : q = z' := mem_singleton.1 (Finpartition.parts_top_subset z' hq)
  refine ⟨q, ?_, Subset.refl q⟩
  simp only [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image]
  exact ⟨((gDP V_comp B s_B).nonempty_of_mem_parts hz').ne_empty, q, hz', inter_self q⟩
/-- Extracts $z^{\mathrm{belief}} \in Z_{\mathrm{comp}}(s^{\mathrm{belief}})$ containing $z$
(`appendix.tex:350-352`). -/
def extractBeliefGroup [Fintype N] (V_comp : ℝ) (z : Finset N) (gm : GroupMemory N X Y) :
    CompGroupState N X Y V_comp :=
  let B := beliefAgents gm; let s_B := beliefFullState gm; let P_B := gDP V_comp B s_B
  if h : ∃ z' ∈ P_B.parts, z ⊆ z' then
    ⟨h.choose, rGS (P_B.subset h.choose_spec.1) s_B,
      top_le_groupDistPartition_of_mem_parts h.choose_spec.1⟩
  else ⟨∅, fun i ↦ (notMem_empty i.1 i.2).elim, bot_le⟩
/-- Any joint state $s_0$ with pairwise agent distances $\le V_{\mathrm{exec}}$ satisfies
`(⊤ : Finpartition univ) ≤ distPartition V_exec s₀` (`main.tex:342`). -/
theorem top_le_distPartition_of_stateDist_le [Fintype N] {V_exec : ℝ} {s₀ : JointState X Y}
    (hd : ∀ i j : N, stateDist (s₀ i) (s₀ j) ≤ V_exec) :
    (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀ := by
  rw [distPartition_def]; intro q hq
  obtain rfl : q = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hq)
  obtain ⟨i₀, hi₀⟩ := (⊤ : Finpartition (univ : Finset N)).nonempty_of_mem_parts hq
  obtain ⟨r, hr, hi₀r⟩ := (gDP V_exec univ (rS univ s₀)).exists_mem hi₀
  exact ⟨r, hr, fun j hj ↦ same_part_of_stateDist_le hr hi₀r hj (by simpa using hd i₀ j)⟩
end SimpleMemoryComponents
private def envDiam (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X] : ℝ :=
  (univ : Finset (X × X)).sup' univ_nonempty fun p ↦ dist p.1 p.2
private lemma groupDistPartition_eq_top_of_envDiam_le {N : Type*} [DecidableEq N]
    {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X] {Y : N → Type*}
    {V : ℝ} (hV : envDiam X ≤ V) (p : Finset N) (s_p : GroupState X Y p) : gDP V p s_p = ⊤ := by
  refine le_antisymm le_top fun q hq ↦ ?_
  obtain rfl : q = p := mem_singleton.1 (Finpartition.parts_top_subset p hq)
  obtain ⟨i₀, hi₀⟩ := (⊤ : Finpartition q).nonempty_of_mem_parts hq
  obtain ⟨r, hr, hi₀r⟩ := (gDP V q s_p).exists_mem hi₀
  exact ⟨r, hr, fun j hj ↦ same_part_of_stateDist_le hr hi₀r hj (by
    rw [stateDist_apply]; exact (le_sup' (f := fun x : X × X ↦ dist x.1 x.2)
      (mem_univ ((s_p ⟨i₀, hi₀⟩).1, (s_p ⟨j, hj⟩).1))).trans hV)⟩
private lemma compGroupState_eq_mk_univ {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [PseudoMetricSpace X] {Y : N → Type*} {V_comp : ℝ}
    (b : CompGroupState N X Y V_comp) (s : JointState X Y)
    (hval : (⊤ : Finpartition (univ : Finset N)) ≤ gDP V_comp univ (rS univ s))
    (hp : b.p = univ) (hstate : ∀ i : b.p, b.state i = s i.1) : b = ⟨univ, rS univ s, hval⟩ := by
  rcases b with ⟨p, state, valid⟩; dsimp only at hp hstate; subst hp; congr
  funext i; rw [restrictState_apply]; exact hstate i
private def detRolloutPrefix {N X : Type*} {Y A : N → Type*}
    (d : JointState X Y → JointAction A) (step : JointState X Y → JointAction A → JointState X Y)
    (s₀ : JointState X Y) : ∀ t : ℕ, TrajectoryPrefix N X Y A t
  | 0 => TrajectoryPrefix.initial s₀
  | t + 1 => let τ := detRolloutPrefix d step s₀ t
      τ.snoc (d τ.currentState) (step τ.currentState (d τ.currentState))
private lemma mem_parts_top_univ {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N] :
    (univ : Finset N) ∈ (⊤ : Finpartition (univ : Finset N)).parts ∧
      (⊤ : Finpartition (univ : Finset N)).parts = {univ} := by
  obtain ⟨p, hp⟩ := (⊤ : Finpartition (univ : Finset N)).parts_nonempty univ_nonempty.ne_empty
  obtain rfl : p = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hp)
  exact ⟨hp, Subset.antisymm (Finpartition.parts_top_subset univ) (singleton_subset_iff.2 hp)⟩
section MostLikelyOutcome
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)]
/-- Most likely next state $\mathrm{argmax}_{s'} P_p(s' \mid s_p, a_p)$ (`appendix.tex:361`). -/
def GeneralizedLIMDP.mostLikelyNextState (M : GeneralizedLIMDP N X Y A)
    (p : Finset N) (s_p : GroupState X Y p) (a_p : GroupAction A p) : GroupState X Y p :=
  (exists_mem_eq_sup' ⟨s_p, mem_univ s_p⟩ fun s' : GroupState X Y p ↦
    (M.subgroupTransition p s_p a_p s').toReal).choose
lemma GeneralizedLIMDP.le_toReal_mostLikelyNextState (M : GeneralizedLIMDP N X Y A)
    (p : Finset N) (s_p s'_p : GroupState X Y p) (a_p : GroupAction A p) :
    (M.subgroupTransition p s_p a_p s'_p).toReal ≤
      (M.subgroupTransition p s_p a_p (M.mostLikelyNextState p s_p a_p)).toReal := by
  rw [GeneralizedLIMDP.mostLikelyNextState]
  exact (le_sup' (fun s' : GroupState X Y p ↦ (M.subgroupTransition p s_p a_p s').toReal)
    (mem_univ s'_p)).trans_eq (exists_mem_eq_sup' ⟨s_p, mem_univ s_p⟩
      fun s' : GroupState X Y p ↦ (M.subgroupTransition p s_p a_p s').toReal).choose_spec.2
lemma GeneralizedLIMDP.mostLikelyNextState_eq_of_eq_pure (M : GeneralizedLIMDP N X Y A)
    {p : Finset N} {s_p s'_p : GroupState X Y p} {a_p : GroupAction A p}
    (hpure : M.subgroupTransition p s_p a_p = PMF.pure s'_p) :
    M.mostLikelyNextState p s_p a_p = s'_p := by
  have hle := M.le_toReal_mostLikelyNextState p s_p s'_p a_p
  rw [hpure, PMF.pure_apply_self, ENNReal.toReal_one] at hle
  by_contra hne; rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero] at hle; linarith
end MostLikelyOutcome
section AlgorithmAndOptimality
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
/-- Local memory consolidation, belief extraction, and state prediction (`appendix.tex:340`). -/
def GeneralizedLIMDP.simpleMemoryLocalUpdate (M : GeneralizedLIMDP N X Y A) (V_exec ξ : ℝ)
    (η t : ℕ) (z : Finset N) (s_z : GroupState X Y z) (prevMem : MemoryTable N X Y) :
    CompGroupState N X Y (V_exec + ξ) × MemoryTable N X Y :=
  let gm := consolidateGroupMemory t z s_z (updateCurrMem t z s_z prevMem)
  let b := extractBeliefGroup (V_exec + ξ) z gm
  let s_next := M.mostLikelyNextState b.p b.state
    (M.optCutoffDetAction (V_exec + ξ) (visBuffer V_exec M.R + η) 0 b.p b.state)
  (b, fun i j ↦ if i ∈ z then
    if hj : j ∈ b.p then (gm j).map fun entry ↦ (s_next ⟨j, hj⟩, entry.2) else none else none)
/-- Recursive execution of Algorithm 1 (*Simple Memory Based Extraction*, `appendix.tex:320-370`)
purely from `(z, s_z)` and observation history $H = I(\tau^t, z)$. -/
def GeneralizedLIMDP.simpleMemoryStep (M : GeneralizedLIMDP N X Y A) (V_exec ξ : ℝ) (η : ℕ) :
    ℕ → ∀ z : Finset N, GroupState X Y z → Set (GroupObs N X Y × ℕ) →
      CompGroupState N X Y (V_exec + ξ) × MemoryTable N X Y
  | 0, z, s_z, _ => M.simpleMemoryLocalUpdate V_exec ξ η 0 z s_z (fun _ _ ↦ none)
  | t₀ + 1, z, s_z, H => M.simpleMemoryLocalUpdate V_exec ξ η (t₀ + 1) z s_z fun i j ↦ by
      classical
      exact if h : ∃ p : GroupObs N X Y, (p, t₀) ∈ H ∧ (p.1 ∩ z).Nonempty ∧ i ∈ p.1 then
        (M.simpleMemoryStep V_exec ξ η t₀ h.choose.1 h.choose.2 (sliceHistory H t₀ h.choose)).2 i j
      else none
/-- Extraction strategy $\rho_{\mathrm{simple}}(I(\tau^t, z))$ (`appendix.tex:320-370`). -/
def GeneralizedLIMDP.simpleMemoryExtraction (M : GeneralizedLIMDP N X Y A)
    (V_exec ξ : ℝ) (η : ℕ) : ExtractionStrategy N X Y (V_exec + ξ) :=
  fun z H s_z ↦ PMF.pure (M.simpleMemoryStep V_exec ξ η (historyTime H) z s_z H).1
lemma GeneralizedLIMDP.simpleMemoryExtraction_apply (M : GeneralizedLIMDP N X Y A)
    (V_exec ξ : ℝ) (η : ℕ) (z : Finset N) (H : Set (GroupObs N X Y × ℕ)) (s_z : GroupState X Y z) :
    M.simpleMemoryExtraction V_exec ξ η z H s_z =
      PMF.pure (M.simpleMemoryStep V_exec ξ η (historyTime H) z s_z H).1 := by rfl
/-- Simple Memory Based Extraction policy $\pi^{\xi, \eta}_{\mathrm{simple}}$ (`main.tex:342`). -/
def GeneralizedLIMDP.simpleMemoryPolicy (M : GeneralizedLIMDP N X Y A)
    (V_exec ξ : ℝ) (η : ℕ) : NonMarkovPolicy N X Y A :=
  M.optExtractedPolicy V_exec ξ η (M.simpleMemoryExtraction V_exec ξ η)
lemma GeneralizedLIMDP.simpleMemoryPolicy_def (M : GeneralizedLIMDP N X Y A)
    (V_exec ξ : ℝ) (η : ℕ) : M.simpleMemoryPolicy V_exec ξ η =
      M.optExtractedPolicy V_exec ξ η (M.simpleMemoryExtraction V_exec ξ η) := by rfl
/-- Simple Memory Based Extraction policy $\pi^{\xi, \eta}_{\mathrm{simple}}$ (`StandardLIMDP`). -/
def StandardLIMDP.simpleMemoryPolicy (S : StandardLIMDP N X Y A) (V_exec ξ : ℝ) (η : ℕ) :
    NonMarkovPolicy N X Y A := S.toGeneralizedLIMDP.simpleMemoryPolicy V_exec ξ η
lemma StandardLIMDP.simpleMemoryPolicy_def (S : StandardLIMDP N X Y A) (V_exec ξ : ℝ) (η : ℕ) :
    S.simpleMemoryPolicy V_exec ξ η = S.toGeneralizedLIMDP.simpleMemoryPolicy V_exec ξ η := by rfl
/-- `M.simpleMemoryPolicy V_exec ξ η` is group-decentralized at `V_exec` (`main.tex:267, 342`). -/
theorem GeneralizedLIMDP.isGroupDecentralizedNonMarkov_simpleMemoryPolicy
    (M : GeneralizedLIMDP N X Y A) (V_exec ξ : ℝ) (η : ℕ) :
    IsGroupDecentralizedNonMarkov V_exec (M.simpleMemoryPolicy V_exec ξ η) := by
  rw [M.simpleMemoryPolicy_def, M.optExtractedPolicy_def]
  exact isGroupDecentralizedNonMarkov_extractedPolicy V_exec _ _
/-- `S.simpleMemoryPolicy V_exec ξ η` is group-decentralized at `V_exec` (`main.tex:267, 342`). -/
theorem StandardLIMDP.isGroupDecentralizedNonMarkov_simpleMemoryPolicy
    (S : StandardLIMDP N X Y A) (V_exec ξ : ℝ) (η : ℕ) :
    IsGroupDecentralizedNonMarkov V_exec (S.simpleMemoryPolicy V_exec ξ η) :=
  S.toGeneralizedLIMDP.isGroupDecentralizedNonMarkov_simpleMemoryPolicy V_exec ξ η
private def fullVisDetPolicy (M : GeneralizedLIMDP N X Y A) (V_comp : ℝ) (H : ℕ)
    (s : JointState X Y) : JointAction A :=
  univPiEquiv A (M.optCutoffDetAction V_comp H 0 univ (rS univ s))
private lemma restrictAction_fullVisDetPolicy (M : GeneralizedLIMDP N X Y A) (V_comp : ℝ) (H : ℕ)
    (s : JointState X Y) (z : Finset N) : rA z (fullVisDetPolicy M V_comp H s) =
      rGA (subset_univ z) (M.optCutoffDetAction V_comp H 0 univ (rS univ s)) := by
  funext i; simp [fullVisDetPolicy]
variable [Nonempty X]
private lemma cutoffActionVal_univ_eq_bellmanActionVal [Nonempty N] (M : GeneralizedLIMDP N X Y A)
    {V_comp : ℝ} (hV : envDiam X ≤ V_comp) (k : ℕ) {v : JointState X Y → ℝ}
    (hv : ∀ s' : JointState X Y, M.optCutoffStepsGroupVal V_comp k univ (rS univ s') = v s')
    (s : JointState X Y) (a : JointAction A) :
    M.subgroupReward univ (rS univ s) (rA univ a) + M.γ * ∑ s'_p : GroupState X Y univ,
        (M.subgroupTransition univ (rS univ s) (rA univ a) s'_p).toReal *
          ∑ z ∈ (gDP V_comp univ s'_p).parts.attach,
            M.optCutoffStepsGroupVal V_comp k z.1 (rGS ((gDP V_comp univ s'_p).subset z.2) s'_p) =
      bellmanActionVal M.jointTransition M.jointReward M.γ v s a := by
  rw [bellmanActionVal_def, ← M.jointReward_def]; congr 2
  have hinner : ∀ s'_p : GroupState X Y univ, ∑ z ∈ (gDP V_comp univ s'_p).parts.attach,
      M.optCutoffStepsGroupVal V_comp k z.1 (rGS ((gDP V_comp univ s'_p).subset z.2) s'_p) =
        v (univPiEquiv (fun i ↦ X × Y i) s'_p) := fun s'_p ↦ by
    have htop := groupDistPartition_eq_top_of_envDiam_le hV univ s'_p
    obtain ⟨hu_mem, hu_parts⟩ := mem_parts_top_univ (N := N)
    have hu_mem' : univ ∈ (gDP V_comp univ s'_p).parts := htop.symm ▸ hu_mem
    have hu_parts' : (gDP V_comp univ s'_p).parts = {univ} := htop.symm ▸ hu_parts
    rw [sum_eq_single ⟨univ, hu_mem'⟩
      (fun z _ hz ↦ (hz (Subtype.ext (mem_singleton.1 (hu_parts' ▸ z.2)))).elim)
      (fun h ↦ (h (mem_attach _ _)).elim), show rGS ((gDP V_comp univ s'_p).subset hu_mem') s'_p =
        rS univ (univPiEquiv (fun i ↦ X × Y i) s'_p) by funext i; simp, hv]
  simp_rw [hinner]; refine Fintype.sum_equiv (univPiEquiv (fun i ↦ X × Y i)) _ _ fun s'_p ↦ ?_
  rw [show M.jointTransition s a (univPiEquiv (fun i ↦ X × Y i) s'_p) =
    M.subgroupTransition univ (rS univ s) (rA univ a) s'_p by
      rw [M.jointTransition_apply]; congr 1; funext i; simp]
private lemma optCutoffStepsGroupVal_univ_eq_iterate_optBellmanOp [Nonempty N]
    (M : GeneralizedLIMDP N X Y A) {V_comp : ℝ} (hV : envDiam X ≤ V_comp) (k : ℕ)
    (s : JointState X Y) : M.optCutoffStepsGroupVal V_comp k univ (rS univ s) =
      ((optBellmanOp M.jointTransition M.jointReward M.γ)^[k] 0) s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [M.optCutoffStepsGroupVal_succ,
      Function.iterate_succ_apply' (optBellmanOp M.jointTransition M.jointReward M.γ) k 0,
      optBellmanOp_apply]
    have hq := cutoffActionVal_univ_eq_bellmanActionVal M hV k ih s
    refine le_antisymm (sup'_le univ_nonempty _ fun a_p _ ↦ ?_)
      (sup'_le univ_nonempty _ fun a _ ↦ ?_)
    · rw [show a_p = rA univ (univPiEquiv A a_p) by funext i; simp, hq]
      exact le_sup' (fun a ↦ bellmanActionVal M.jointTransition M.jointReward M.γ
        ((optBellmanOp M.jointTransition M.jointReward M.γ)^[k] 0) s a) (mem_univ _)
    · rw [← hq a]; exact le_sup' (fun a_p : GroupAction A univ ↦
        M.subgroupReward univ (rS univ s) a_p + M.γ * ∑ s'_p : GroupState X Y univ,
          (M.subgroupTransition univ (rS univ s) a_p s'_p).toReal *
            ∑ z ∈ (gDP V_comp univ s'_p).parts.attach,
              M.optCutoffStepsGroupVal V_comp k z.1 (rGS ((gDP V_comp univ s'_p).subset z.2) s'_p))
        (mem_univ (rA univ a))
private lemma isGreedyPolicy_fullVisDetPolicy [Nonempty N] (M : GeneralizedLIMDP N X Y A)
    {V_comp : ℝ} (hV : envDiam X ≤ V_comp) (H : ℕ) :
    IsGreedyPolicy M.jointTransition M.jointReward M.γ
      ((optBellmanOp M.jointTransition M.jointReward M.γ)^[H] 0) (fullVisDetPolicy M V_comp H) := by
  rw [isGreedyPolicy_iff]; ext s
  have hiter := optCutoffStepsGroupVal_univ_eq_iterate_optBellmanOp M hV H
  rw [policyBellmanOp_apply,
    ← cutoffActionVal_univ_eq_bellmanActionVal M hV H hiter s (fullVisDetPolicy M V_comp H s),
    ← Function.iterate_succ_apply' (optBellmanOp M.jointTransition M.jointReward M.γ) H 0,
    ← optCutoffStepsGroupVal_univ_eq_iterate_optBellmanOp M hV (H + 1) s,
    restrictAction_fullVisDetPolicy M V_comp H s univ, restrictGroupAction_refl]
  simpa using M.bellman_optCutoffDetAction V_comp H 0 univ (rS univ s)
private lemma simpleMemoryLocalUpdate_exact (M : GeneralizedLIMDP N X Y A)
    {V_exec ξ : ℝ} (hV : envDiam X ≤ V_exec + ξ) (η t : ℕ) {s s' : JointState X Y}
    (htrans : M.jointTransition s
      (fullVisDetPolicy M (V_exec + ξ) (visBuffer V_exec M.R + η) s) = PMF.pure s')
    {z : Finset N} (hz_ne : z.Nonempty) {prevMem : MemoryTable N X Y}
    (hprev : ∀ i ∈ z, ∀ j : N, j ∉ z → ∃ u : ℕ, prevMem i j = some (s j, u)) :
    let out := M.simpleMemoryLocalUpdate V_exec ξ η t z (rS z s) prevMem
    out.1 = ⟨univ, rS univ s, (groupDistPartition_eq_top_of_envDiam_le hV univ (rS univ s)).ge⟩ ∧
    ∀ i ∈ z, ∀ j : N, ∃ u : ℕ, out.2 i j = some (s' j, u) := by
  let V_comp := V_exec + ξ; let H_cut := visBuffer V_exec M.R + η
  let memCurr := updateCurrMem t z (rS z s) prevMem
  let gm := consolidateGroupMemory t z (rS z s) memCurr
  have hgm : ∀ j : N, ∃ u : ℕ, gm j = some (s j, u) := fun j ↦ by
    by_cases hj : j ∈ z
    · exact ⟨t, by dsimp only [gm, consolidateGroupMemory]; simp [hj]⟩
    · have hmc : ∀ i ∈ z, ∃ u, memCurr i j = some (s j, u) := fun i hi ↦
        let ⟨u, hu⟩ := hprev i hi j hj
        ⟨u, by simp [memCurr, updateCurrMem, show i ≠ j from fun e ↦ hj (e ▸ hi), hu]⟩
      let S := z.filter fun i ↦ (memCurr i j).isSome
      have hSne : S.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hz_ne; obtain ⟨u₀, hu₀⟩ := hmc i₀ hi₀
        exact ⟨i₀, mem_filter.2 ⟨hi₀, by simp [hu₀]⟩⟩
      let ib := (exists_mem_eq_sup' hSne fun i ↦ ((memCurr i j).map Prod.snd).getD 0).choose
      obtain ⟨ub, hub⟩ := hmc ib (mem_filter.1
        (exists_mem_eq_sup' hSne fun i ↦ ((memCurr i j).map Prod.snd).getD 0).choose_spec.1).1
      exact ⟨ub, by dsimp only [gm, consolidateGroupMemory]; simp only [hj, ↓reduceDIte, S, hSne,
        ib, hub]⟩
  have hB : beliefAgents gm = univ := by ext j; obtain ⟨u, hu⟩ := hgm j; simp [beliefAgents, hu]
  let B := beliefAgents gm; let s_B := beliefFullState gm; let P_B := gDP V_comp B s_B
  have hP_B : P_B = ⊤ := groupDistPartition_eq_top_of_envDiam_le hV B s_B
  have _ : Nonempty N := ⟨hz_ne.choose⟩
  have hB_mem : B ∈ P_B.parts := by
    rw [hP_B]
    obtain ⟨p, hp⟩ := (⊤ : Finpartition B).parts_nonempty (hB.symm ▸ univ_nonempty).ne_empty
    rwa [mem_singleton.1 (Finpartition.parts_top_subset B hp)] at hp
  have hex : ∃ z' ∈ P_B.parts, z ⊆ z' := ⟨B, hB_mem, fun x _ ↦ by dsimp only [B]; rw [hB]; simp⟩
  have hchoose_eq : hex.choose = univ :=
    (mem_singleton.1 ((hP_B ▸ Finpartition.parts_top_subset B) hex.choose_spec.1)).trans hB
  let b := extractBeliefGroup V_comp z gm
  have hb_eq : b = ⟨univ, rS univ s,
      (groupDistPartition_eq_top_of_envDiam_le hV univ (rS univ s)).ge⟩ := by
    rw [show b = ⟨hex.choose, rGS (P_B.subset hex.choose_spec.1) s_B,
      top_le_groupDistPartition_of_mem_parts hex.choose_spec.1⟩ by
        simp [b, extractBeliefGroup, B, s_B, P_B, hex]]
    refine compGroupState_eq_mk_univ _ s _ hchoose_eq fun i ↦ ?_
    dsimp only; rw [restrictGroupState_apply]; obtain ⟨u, hu⟩ := hgm i.1
    exact beliefFullState_apply_of_eq_some ⟨i.1, P_B.subset hex.choose_spec.1 i.2⟩ hu
  refine ⟨hb_eq, fun i hi j ↦ ?_⟩
  change ∃ u : ℕ, (if i ∈ z then if hj : j ∈ b.p then (gm j).map fun e ↦
    (M.mostLikelyNextState b.p b.state (M.optCutoffDetAction V_comp H_cut 0 b.p b.state) ⟨j, hj⟩,
      e.2) else none else none) = some (s' j, u)
  rw [hb_eq]; simp only [hi, ↓reduceIte, mem_univ, ↓reduceDIte]
  have hpure : M.subgroupTransition univ (rS univ s)
      (rA univ (fullVisDetPolicy M V_comp H_cut s)) = PMF.pure (rS univ s') :=
    pmf_eq_pure_iff.2 (by rw [← M.jointTransition_apply, htrans, PMF.pure_apply_self])
  have ha_eq : M.optCutoffDetAction V_comp H_cut 0 univ (rS univ s) =
      rA univ (fullVisDetPolicy M V_comp H_cut s) := by
    rw [restrictAction_fullVisDetPolicy, restrictGroupAction_refl]
  have hs_next := M.mostLikelyNextState_eq_of_eq_pure (ha_eq ▸ hpure)
  obtain ⟨u, hu⟩ := hgm j; exact ⟨u, by simp [hu, hs_next]⟩
private lemma simpleMemoryStep_exact_on_detRollout (M : GeneralizedLIMDP N X Y A)
    {V_exec ξ : ℝ} (hV : envDiam X ≤ V_exec + ξ) (η : ℕ)
    {step : JointState X Y → JointAction A → JointState X Y}
    (hstep : ∀ s a, M.jointTransition s a = PMF.pure (step s a)) {s₀ : JointState X Y}
    (hview : (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀) :
    let d := fullVisDetPolicy M (V_exec + ξ) (visBuffer V_exec M.R + η)
    let τ_det := detRolloutPrefix d step s₀
    ∀ (t : ℕ) {z : Finset N}, z ∈ (dP V_exec (τ_det t).currentState).parts →
      let out := M.simpleMemoryStep V_exec ξ η t z
        (rS z (τ_det t).currentState) (infoHistory V_exec (τ_det t) z)
      out.1 = ⟨univ, rS univ (τ_det t).currentState,
        (groupDistPartition_eq_top_of_envDiam_le hV univ (rS univ (τ_det t).currentState)).ge⟩ ∧
      ∀ i ∈ z, ∀ j : N, ∃ u : ℕ, out.2 i j = some ((τ_det (t + 1)).currentState j, u) := by
  intro d τ_det t; induction t with
  | zero =>
    intro z hz; have hcur0 : (τ_det 0).currentState = s₀ := by simp [τ_det, detRolloutPrefix]
    have hz_univ : z = univ := mem_singleton.1 (Finpartition.parts_top_subset univ
      (by rwa [hcur0, le_antisymm le_top hview] at hz))
    rw [GeneralizedLIMDP.simpleMemoryStep, hcur0, show (τ_det 1).currentState = step s₀ (d s₀) by
      simp [τ_det, detRolloutPrefix]]
    exact simpleMemoryLocalUpdate_exact M hV η 0 (hstep s₀ (d s₀))
      ((dP V_exec (τ_det 0).currentState).nonempty_of_mem_parts hz) fun _ _ j hj ↦
        (hj (hz_univ ▸ mem_univ j)).elim
  | succ t₀ ih =>
    intro z hz; let s₁ := (τ_det (t₀ + 1)).currentState
    have hsnoc : τ_det (t₀ + 1) = (τ_det t₀).snoc (d (τ_det t₀).currentState)
        (step (τ_det t₀).currentState (d (τ_det t₀).currentState)) := rfl
    rw [GeneralizedLIMDP.simpleMemoryStep, show (τ_det (t₀ + 2)).currentState = step s₁ (d s₁) by
      simp [τ_det, detRolloutPrefix, s₁]]
    refine simpleMemoryLocalUpdate_exact M hV η (t₀ + 1) (hstep s₁ (d s₁))
      ((dP V_exec s₁).nonempty_of_mem_parts hz) fun i hi j _ ↦ ?_
    have hst_t₀ : (τ_det (t₀ + 1)).states ⟨t₀, Nat.lt_succ_of_le (Nat.le_succ t₀)⟩ =
        (τ_det t₀).currentState :=
      ((τ_det t₀).states_snoc_castSucc _ _ (Fin.last t₀)).trans (τ_det t₀).currentState_def.symm
    obtain ⟨z', hz', hiz'⟩ := (dP V_exec (τ_det t₀).currentState).exists_mem (mem_univ i)
    have hz'_st : z' ∈ (dP V_exec
        ((τ_det (t₀ + 1)).states ⟨t₀, Nat.lt_succ_of_le (Nat.le_succ t₀)⟩)).parts := hst_t₀ ▸ hz'
    have hinter : (z' ∩ z).Nonempty := ⟨i, mem_inter.2 ⟨hiz', hi⟩⟩
    let prev_i : GroupObs N X Y :=
      ⟨z', rS z' ((τ_det (t₀ + 1)).states ⟨t₀, Nat.lt_succ_of_le (Nat.le_succ t₀)⟩)⟩
    have hex_prev : ∃ p : GroupObs N X Y, (p, t₀) ∈ infoHistory V_exec (τ_det (t₀ + 1)) z ∧
        (p.1 ∩ z).Nonempty ∧ i ∈ p.1 :=
      ⟨prev_i, mem_infoHistory_pred_of_inter_nonempty _ hz hz'_st hinter, hinter, hiz'⟩
    have htrunc : (τ_det (t₀ + 1)).truncate (Nat.le_succ t₀) = τ_det t₀ := by
      rw [hsnoc]; exact TrajectoryPrefix.ext
        (funext fun k ↦ by
          rw [TrajectoryPrefix.states_truncate]; exact (τ_det t₀).states_snoc_castSucc _ _ k)
        (funext fun k ↦ by
          rw [TrajectoryPrefix.actions_truncate]; exact (τ_det t₀).actions_snoc_castSucc _ _ k)
    have hslice : sliceHistory (infoHistory V_exec (τ_det (t₀ + 1)) z) t₀ prev_i =
        infoHistory V_exec (τ_det t₀) z' :=
      htrunc ▸ sliceHistory_infoHistory_eq (τ_det (t₀ + 1)) hz hz'_st hinter
    split_ifs with hex
    · rw [eq_of_mem_infoHistory_pred hex.choose_spec.1 hex.choose_spec.2.2 hz'_st hiz', hslice]
      dsimp only [prev_i]; rw [hst_t₀]; exact (ih hz').2 i hiz' j
    · exact (hex hex_prev).elim
private lemma simpleMemoryPolicy_apply_eq_pure_on_detRollout (M : GeneralizedLIMDP N X Y A)
    {V_exec ξ : ℝ} (hV : envDiam X ≤ V_exec + ξ) (η : ℕ)
    {step : JointState X Y → JointAction A → JointState X Y}
    (hstep : ∀ s a, M.jointTransition s a = PMF.pure (step s a)) {s₀ : JointState X Y}
    (hview : (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀) (t : ℕ) :
    let d := fullVisDetPolicy M (V_exec + ξ) (visBuffer V_exec M.R + η)
    let τ := detRolloutPrefix d step s₀ t
    M.simpleMemoryPolicy V_exec ξ η t τ = PMF.pure (d τ.currentState) := by
  intro d τ; let V_c := V_exec + ξ; let H_c := visBuffer V_exec M.R + η; let s := τ.currentState
  rw [M.simpleMemoryPolicy_def, M.optExtractedPolicy_def, extractedPolicy_apply]
  have hprod : (partProdPMF (Θ := A) (dP V_exec s) fun z _ ↦ extractedSubPolicy
      (M.optCutoffPolicy V_c H_c 0) (M.simpleMemoryExtraction V_exec ξ η) z
      (infoHistory V_exec τ z) (rS z s)) = PMF.pure (rA univ (d s)) := by
    refine pmf_eq_pure_iff.2 ?_; rw [partProdPMF_apply]; refine prod_eq_one fun z _ ↦ ?_
    rw [extractedSubPolicy_def, M.simpleMemoryExtraction_apply, historyTime_infoHistory τ z.2,
      (simpleMemoryStep_exact_on_detRollout M hV η hstep hview t z.2).1, PMF.pure_bind]
    simp only [subset_univ, ↓reduceDIte, M.optCutoffPolicy_apply, PMF.pure_map]
    rw [← restrictAction_fullVisDetPolicy M V_c H_c s z.1,
      show (fun i : z.1 ↦ rA univ (d s) ⟨i.1, (dP V_exec s).subset z.2 i.2⟩) = rA z.1 (d s) by
        funext i; simp, PMF.pure_apply_self]
  rw [hprod, PMF.pure_map]; congr 1; funext i; simp [s]
private lemma trajPrefixPMF_simpleMemoryPolicy_eq_pure (M : GeneralizedLIMDP N X Y A)
    {V_exec ξ : ℝ} (hV : envDiam X ≤ V_exec + ξ) (η : ℕ)
    {step : JointState X Y → JointAction A → JointState X Y}
    (hstep : ∀ s a, M.jointTransition s a = PMF.pure (step s a)) {s₀ : JointState X Y}
    (hview : (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀) (t : ℕ) :
    let d := fullVisDetPolicy M (V_exec + ξ) (visBuffer V_exec M.R + η)
    M.trajPrefixPMF (M.simpleMemoryPolicy V_exec ξ η) s₀ t =
      PMF.pure (detRolloutPrefix d step s₀ t) := by
  intro d; induction t with
  | zero => exact M.trajPrefixPMF_zero _ s₀
  | succ t ih => rw [M.trajPrefixPMF_succ, ih, PMF.pure_bind,
      simpleMemoryPolicy_apply_eq_pure_on_detRollout M hV η hstep hview t,
      PMF.pure_bind, hstep, PMF.pure_map]; rfl
/-- Along any deterministic trajectory starting from an all-in-view initial state $s_0$ once
$V_{\mathrm{exec}} + \xi$ covers the environment diameter, `simpleMemoryExtraction` outputs the
exact true joint state `(Finset.univ, s(t))` (`main.tex:265-266, 340-342`). -/
theorem GeneralizedLIMDP.isValidExtraction_on_allInView_deterministic
    (M : GeneralizedLIMDP N X Y A) (V_exec : ℝ) (hdet : M.IsDeterministic) {s₀ : JointState X Y}
    (hview : (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀) :
    ∃ ξ₀ : ℝ, 0 ≤ ξ₀ ∧ ∀ ⦃ξ : ℝ⦄, ξ₀ ≤ ξ → ∀ (η t : ℕ) {τ : TrajectoryPrefix N X Y A t},
      τ ∈ (M.trajPrefixPMF (M.simpleMemoryPolicy V_exec ξ η) s₀ t).support →
      ∀ {z : Finset N}, z ∈ (dP V_exec τ.currentState).parts →
      ∀ b ∈ (M.simpleMemoryExtraction V_exec ξ η z (infoHistory V_exec τ z)
          (rS z τ.currentState)).support, b.p = univ ∧ ∃ hz : z ⊆ b.p,
        z ∈ (gDP V_exec b.p b.state).parts ∧ rGS hz b.state = rS z τ.currentState := by
  refine ⟨max 0 (envDiam X - V_exec), le_max_left 0 _, fun ξ hξ η t τ hτ z hz b hb ↦ ?_⟩
  have hV : envDiam X ≤ V_exec + ξ := by linarith [le_max_right 0 (envDiam X - V_exec)]
  let step := fun s a ↦ (hdet.exists_jointTransition_eq_pure s a).choose
  have hstep : ∀ s a, M.jointTransition s a = PMF.pure (step s a) :=
    fun s a ↦ (hdet.exists_jointTransition_eq_pure s a).choose_spec
  rw [trajPrefixPMF_simpleMemoryPolicy_eq_pure M hV η hstep hview t,
    PMF.support_pure, Set.mem_singleton_iff] at hτ; subst hτ
  rw [M.simpleMemoryExtraction_apply, historyTime_infoHistory _ hz,
    (simpleMemoryStep_exact_on_detRollout M hV η hstep hview t hz).1,
    PMF.support_pure, Set.mem_singleton_iff] at hb; subst hb
  refine ⟨rfl, subset_univ z, ?_, restrictGroupState_restrictState (subset_univ z) _⟩
  dsimp only; rwa [← distPartition_def]
variable [∀ i, Nonempty (Y i)]
private lemma nonMarkovValue_simpleMemoryPolicy_eq_policyValue (M : GeneralizedLIMDP N X Y A)
    {V_exec ξ : ℝ} (hV : envDiam X ≤ V_exec + ξ) (η : ℕ) (hdet : M.IsDeterministic)
    {s₀ : JointState X Y} (hview : (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀) :
    M.nonMarkovValue (M.simpleMemoryPolicy V_exec ξ η) s₀ =
      policyValue M.jointTransition M.jointReward M.γ_nonneg M.γ_lt_one
        (fullVisDetPolicy M (V_exec + ξ) (visBuffer V_exec M.R + η)) s₀ := by
  let d := fullVisDetPolicy M (V_exec + ξ) (visBuffer V_exec M.R + η)
  let step := fun s a ↦ (hdet.exists_jointTransition_eq_pure s a).choose
  have hstep : ∀ s a, M.jointTransition s a = PMF.pure (step s a) :=
    fun s a ↦ (hdet.exists_jointTransition_eq_pure s a).choose_spec
  let π_stat : StationaryPolicy N X Y A := fun s ↦ PMF.pure (d s)
  have htraj_stat : ∀ t : ℕ, M.trajPrefixPMF (NonMarkovPolicy.ofStationary π_stat) s₀ t =
      PMF.pure (detRolloutPrefix d step s₀ t) := fun t ↦ by
    induction t with
    | zero => exact M.trajPrefixPMF_zero _ s₀
    | succ t ih => rw [M.trajPrefixPMF_succ, ih, PMF.pure_bind, NonMarkovPolicy.ofStationary_apply,
        PMF.pure_bind, hstep, PMF.pure_map]; rfl
  have hexp : ∀ t : ℕ, M.expectedStepReward (M.simpleMemoryPolicy V_exec ξ η) s₀ t =
      M.expectedStepReward (NonMarkovPolicy.ofStationary π_stat) s₀ t := fun t ↦ by
    classical
    let τ₀ := detRolloutPrefix d step s₀ t
    rw [M.expectedStepReward_def, M.expectedStepReward_def,
      trajPrefixPMF_simpleMemoryPolicy_eq_pure M hV η hstep hview t, htraj_stat t,
      Fintype.sum_eq_single τ₀ fun _ h ↦ by rw [PMF.pure_apply_of_ne _ _ h]; simp,
      Fintype.sum_eq_single τ₀ fun _ h ↦ by rw [PMF.pure_apply_of_ne _ _ h]; simp,
      NonMarkovPolicy.ofStationary_apply,
      simpleMemoryPolicy_apply_eq_pure_on_detRollout M hV η hstep hview t]
  rw [show M.nonMarkovValue (M.simpleMemoryPolicy V_exec ξ η) s₀ =
      M.nonMarkovValue (NonMarkovPolicy.ofStationary π_stat) s₀ by
    rw [M.nonMarkovValue_def, M.nonMarkovValue_def]; simp_rw [hexp],
    M.nonMarkovValue_ofStationary, M.stationaryValue_def, randPolicyValue_pure]
private lemma abs_optJointValue_sub_policyValue_le [Nonempty N] (M : GeneralizedLIMDP N X Y A)
    {V_comp : ℝ} (hV : envDiam X ≤ V_comp) (H : ℕ) (s₀ : JointState X Y) :
    |M.optJointValue s₀ - policyValue M.jointTransition M.jointReward M.γ_nonneg M.γ_lt_one
        (fullVisDetPolicy M V_comp H) s₀| ≤ 2 * M.γ ^ (H + 1) * M.tildeR / (1 - M.γ) ^ 2 := by
  rw [M.optJointValue_def]; let P := M.jointTransition; let r := M.jointReward
  let d := fullVisDetPolicy M V_comp H; let T_opt := optBellmanOp P r M.γ
  let T_d := policyBellmanOp P r M.γ d; let v_opt := optValue P r M.γ_nonneg M.γ_lt_one
  let v_d := policyValue P r M.γ_nonneg M.γ_lt_one d; let v_H := T_opt^[H] 0
  have h1m : 0 < 1 - M.γ := sub_pos.2 M.γ_lt_one
  have hnorm_zero : ‖T_opt 0 - (0 : JointState X Y → ℝ)‖ ≤ M.tildeR := by
    rw [sub_zero, pi_norm_le_iff_of_nonneg M.tildeR_nonneg]; intro s; dsimp only [T_opt, P, r]
    rw [Real.norm_eq_abs, optBellmanOp_apply]; simp_rw [bellmanActionVal_zero_val]
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (JointAction A))
    exact abs_le.2 ⟨(abs_le.1 (M.abs_jointReward_le_tildeR s a₀)).1.trans
      (le_sup' (fun a ↦ M.jointReward s a) (mem_univ a₀)),
      sup'_le univ_nonempty _ fun a _ ↦ (abs_le.1 (M.abs_jointReward_le_tildeR s a)).2⟩
  have hnorm_vH : ‖v_H - v_opt‖ ≤ M.γ ^ H / (1 - M.γ) * M.tildeR :=
    (norm_iterate_optBellmanOp_sub_optValue_le P r M.γ_nonneg M.γ_lt_one 0 H).trans
      (mul_le_mul_of_nonneg_left hnorm_zero (div_nonneg (pow_nonneg M.γ_nonneg H) h1m.le))
  have h1m_mul : (1 - M.γ) * ‖v_opt - v_d‖ ≤ 2 * M.γ ^ (H + 1) * M.tildeR / (1 - M.γ) := by
    have hd : ‖v_opt - v_d‖ = ‖(T_opt v_opt - T_opt v_H) + (T_d v_H - T_d v_opt) +
        (T_d v_opt - T_d v_d)‖ := congrArg norm (by
      have hg : T_d v_H = T_opt v_H := isGreedyPolicy_iff.1 (isGreedyPolicy_fullVisDetPolicy M hV H)
      have hf : T_opt v_opt = v_opt := optBellmanOp_optValue P r M.γ_nonneg M.γ_lt_one
      have hfd : T_d v_d = v_d := policyBellmanOp_policyValue P r M.γ_nonneg M.γ_lt_one d
      rw [hg, hf, hfd]; abel)
    have h1 : ‖T_opt v_opt - T_opt v_H‖ ≤ M.γ * ‖v_H - v_opt‖ := by
      rw [norm_sub_rev v_H v_opt]; exact norm_optBellmanOp_sub_le P r M.γ_nonneg v_opt v_H
    have hmul := mul_le_mul_of_nonneg_left hnorm_vH (mul_nonneg zero_le_two M.γ_nonneg)
    rw [show 2 * M.γ * (M.γ ^ H / (1 - M.γ) * M.tildeR) =
      2 * M.γ ^ (H + 1) * M.tildeR / (1 - M.γ) by rw [pow_succ']; ring] at hmul
    linarith [hd, norm_add_le ((T_opt v_opt - T_opt v_H) + (T_d v_H - T_d v_opt))
        (T_d v_opt - T_d v_d), norm_add_le (T_opt v_opt - T_opt v_H) (T_d v_H - T_d v_opt),
      norm_policyBellmanOp_sub_le P r M.γ_nonneg d v_H v_opt,
      norm_policyBellmanOp_sub_le P r M.γ_nonneg d v_opt v_d]
  have hnorm_bd : ‖v_opt - v_d‖ ≤ 2 * M.γ ^ (H + 1) * M.tildeR / (1 - M.γ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1m)]
    have hmul' := mul_le_mul_of_nonneg_right h1m_mul h1m.le; rw [div_mul_cancel₀ _ h1m.ne'] at hmul'
    linarith [show ‖v_opt - v_d‖ * (1 - M.γ) ^ 2 = ((1 - M.γ) * ‖v_opt - v_d‖) * (1 - M.γ) by ring]
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (v_opt - v_d) s₀).trans hnorm_bd
/-- Quantitative Bellman contraction bound for Simple Memory Based Extraction in any deterministic
`GeneralizedLIMDP` starting from an all-in-view initial state $s_0$ (`main.tex:340-343`). -/
theorem GeneralizedLIMDP.abs_optJointValue_sub_simpleMemoryPolicy_le
    (M : GeneralizedLIMDP N X Y A) (V_exec : ℝ) (hdet : M.IsDeterministic) {s₀ : JointState X Y}
    (hview : (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀) :
    ∃ ξ₀ : ℝ, 0 ≤ ξ₀ ∧ ∀ ⦃ξ : ℝ⦄, ξ₀ ≤ ξ → ∀ η : ℕ,
      |M.optJointValue s₀ - M.nonMarkovValue (M.simpleMemoryPolicy V_exec ξ η) s₀| ≤
        2 * M.γ ^ (visBuffer V_exec M.R + η + 1) * M.tildeR / (1 - M.γ) ^ 2 := by
  refine ⟨max 0 (envDiam X - V_exec), le_max_left 0 _, fun ξ hξ η ↦ ?_⟩
  have hV : envDiam X ≤ V_exec + ξ := by linarith [le_max_right 0 (envDiam X - V_exec)]
  by_cases hN : Nonempty N
  · rw [nonMarkovValue_simpleMemoryPolicy_eq_policyValue M hV η hdet hview]
    exact abs_optJointValue_sub_policyValue_le M hV (visBuffer V_exec M.R + η) s₀
  · have : IsEmpty N := not_nonempty_iff.1 hN
    have hrew0 : ∀ (s : JointState X Y) (a : JointAction A), M.jointReward s a = 0 := fun s a ↦ by
      rw [M.jointReward_def, M.subgroupReward_def]; exact sum_eq_zero fun g _ ↦
        (IsEmpty.false ((gDP M.R univ _).nonempty_of_mem_parts g.2).choose).elim
    have hfix : optBellmanOp M.jointTransition M.jointReward M.γ 0 = 0 := by
      ext s; rw [optBellmanOp_apply]; simp_rw [bellmanActionVal_zero_val, hrew0]; simp
    have hopt0 : M.optJointValue s₀ = 0 := by
      rw [M.optJointValue_def, ← optValue_unique _ _ M.γ_nonneg M.γ_lt_one hfix]; rfl
    have hnm0 : M.nonMarkovValue (M.simpleMemoryPolicy V_exec ξ η) s₀ = 0 := by
      simp [M.nonMarkovValue_def, M.expectedStepReward_def, hrew0]
    rw [hopt0, hnm0, sub_zero, abs_zero]; exact div_nonneg (mul_nonneg
      (mul_nonneg zero_le_two (pow_nonneg M.γ_nonneg _)) M.tildeR_nonneg) (sq_nonneg _)
/-- Quantitative Bellman contraction bound for Simple Memory Based Extraction in any deterministic
`StandardLIMDP` starting from an all-in-view initial state $s_0$ (`main.tex:340-343`). -/
theorem StandardLIMDP.abs_optJointValue_sub_simpleMemoryPolicy_le
    (S : StandardLIMDP N X Y A) (V_exec : ℝ) (hdet : S.IsDeterministic) {s₀ : JointState X Y}
    (hview : (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀) :
    ∃ ξ₀ : ℝ, 0 ≤ ξ₀ ∧ ∀ ⦃ξ : ℝ⦄, ξ₀ ≤ ξ → ∀ η : ℕ,
      |S.toGeneralizedLIMDP.optJointValue s₀ -
          S.toGeneralizedLIMDP.nonMarkovValue (S.simpleMemoryPolicy V_exec ξ η) s₀| ≤
        2 * S.γ ^ (visBuffer V_exec S.R + η + 1) * S.toGeneralizedLIMDP.tildeR / (1 - S.γ) ^ 2 := by
  simpa [S.simpleMemoryPolicy_def] using
    S.toGeneralizedLIMDP.abs_optJointValue_sub_simpleMemoryPolicy_le V_exec
      hdet.toGeneralizedLIMDP hview
/-- Asymptotic optimality of Simple Memory Based Extraction (`main.tex:341-343`): in any
deterministic `GeneralizedLIMDP` starting from an all-in-view initial state $s_0$,
$V^{\pi^{\xi, \eta}_{\mathrm{simple}}}(s_0) \to V^*(s_0)$ as $(\xi, \eta) \to (\infty, \infty)$. -/
theorem GeneralizedLIMDP.tendsto_simpleMemoryPolicy_optJointValue
    (M : GeneralizedLIMDP N X Y A) (V_exec : ℝ) (hdet : M.IsDeterministic) {s₀ : JointState X Y}
    (hview : (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀) : Filter.Tendsto
      (fun p : ℝ × ℕ ↦ M.nonMarkovValue (M.simpleMemoryPolicy V_exec p.1 p.2) s₀)
      (Filter.atTop ×ˢ Filter.atTop) (nhds (M.optJointValue s₀)) := by
  obtain ⟨ξ₀, _, hbd⟩ := M.abs_optJointValue_sub_simpleMemoryPolicy_le V_exec hdet hview
  let c := visBuffer V_exec M.R; let K := 2 * M.γ ^ (c + 1) * M.tildeR / (1 - M.γ) ^ 2
  have hg : Filter.Tendsto (fun η : ℕ ↦ K * M.γ ^ η) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).const_mul K
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨η₀, hη₀⟩ := Metric.tendsto_atTop.1 hg ε hε
  refine Filter.mem_of_superset (Filter.prod_mem_prod (Filter.mem_atTop ξ₀) (Filter.mem_atTop η₀))
    fun ⟨ξ, η⟩ ⟨hξ, hη⟩ ↦ ?_
  change dist (M.nonMarkovValue (M.simpleMemoryPolicy V_exec ξ η) s₀) (M.optJointValue s₀) < ε
  rw [Real.dist_eq, abs_sub_comm]
  have hle : |M.optJointValue s₀ - M.nonMarkovValue (M.simpleMemoryPolicy V_exec ξ η) s₀| ≤
      K * M.γ ^ η := (hbd hξ η).trans_eq (by
    dsimp only [K, c]; rw [show c + η + 1 = (c + 1) + η by omega, pow_add]; ring)
  have hlt := hη₀ η hη; rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg M.γ_nonneg _)) M.tildeR_nonneg) (sq_nonneg _))
      (pow_nonneg M.γ_nonneg _))] at hlt; exact hle.trans_lt hlt
/-- Asymptotic optimality of Simple Memory Based Extraction for a deterministic `StandardLIMDP`
starting from an all-in-view initial state $s_0$ (`main.tex:341-343`). -/
theorem StandardLIMDP.tendsto_simpleMemoryPolicy_optJointValue
    (S : StandardLIMDP N X Y A) (V_exec : ℝ) (hdet : S.IsDeterministic) {s₀ : JointState X Y}
    (hview : (⊤ : Finpartition (univ : Finset N)) ≤ dP V_exec s₀) : Filter.Tendsto
      (fun p : ℝ × ℕ ↦ S.toGeneralizedLIMDP.nonMarkovValue (S.simpleMemoryPolicy V_exec p.1 p.2) s₀)
      (Filter.atTop ×ˢ Filter.atTop) (nhds (S.toGeneralizedLIMDP.optJointValue s₀)) := by
  simpa [S.simpleMemoryPolicy_def] using
    S.toGeneralizedLIMDP.tendsto_simpleMemoryPolicy_optJointValue V_exec
      hdet.toGeneralizedLIMDP hview
end AlgorithmAndOptimality

section NondegenerateWitness
local instance instNonemptyChebyshevGrid6SM : Nonempty (ChebyshevGrid 6) := ⟨⟨0, 0⟩⟩

private def smGridStep6 (p : ChebyshevGrid 6) : ChebyshevGrid 6 :=
  if h : p.fst.1 + 1 < 6 then ⟨⟨p.fst.1 + 1, h⟩, p.snd⟩ else p

private def smWitnessStdLIMDP :
    StandardLIMDP (Fin 3) (ChebyshevGrid 6) (fun _ ↦ Unit) (fun _ ↦ Fin 2) where
  R := 1
  R_nonneg := zero_le_one
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward _ _ s_i a_i s_j a_j := if s_i.1 = s_j.1 ∧ a_i = 0 ∧ a_j = 0 then 1 else 0
  reward_local _ _ s_i _ s_j _ hd := by
    rw [stateDist_apply] at hd
    have hne : s_i.1 ≠ s_j.1 := fun h ↦ by
      rw [h, dist_self] at hd; exact (lt_trans zero_lt_one hd).false
    simp [hne]
  indepKernel _ s_i a_i := if a_i = 1 then PMF.pure (smGridStep6 s_i.1, ()) else PMF.pure s_i
  speed_limit _ s_i a_i s'_i hd := by
    split_ifs with ha <;> rw [PMF.pure_apply] <;> split_ifs with heq <;> try rfl
    · subst heq; rw [stateDist_apply] at hd; refine (not_le_of_gt hd ?_).elim
      dsimp [smGridStep6]; split_ifs <;> simp [dist_chebyshevGrid_eq, sub_self]
    · have hs := stateDist_self s_i; subst heq; linarith

private def smWitnessGenLIMDP :
    GeneralizedLIMDP (Fin 3) (ChebyshevGrid 6) (fun _ ↦ Unit) (fun _ ↦ Fin 2) where
  R := 1
  R_nonneg := zero_le_one
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward _ _ s_i a_i s_j a_j := if s_i.1 = s_j.1 ∧ a_i = 0 ∧ a_j = 0 then 1 else 0
  agentKernel g i s_g a_g :=
    if g.card = 1 ∧ a_g i = 1 then PMF.pure (smGridStep6 (s_g i).1, ()) else PMF.pure (s_g i)
  speed_limit g i s_g a_g s'_i hd := by
    dsimp only; split_ifs with hc <;> rw [PMF.pure_apply] <;> split_ifs with heq <;> try rfl
    · subst heq; rw [stateDist_apply] at hd; refine (not_le_of_gt hd ?_).elim
      dsimp [smGridStep6]; split_ifs <;> simp [dist_chebyshevGrid_eq, sub_self]
    · subst heq; linarith [stateDist_self (s_g i)]

/-- Unconditional non-degenerate 3-agent `ChebyshevGrid 6` witness jointly inhabiting
`IsDeterministic` and multi-hop `(⊤ : Finpartition Finset.univ) ≤ distPartition V_exec s₀` for
both `StandardLIMDP` and genuinely group-dependent `GeneralizedLIMDP`, instantiating all
Proposition 3 optimality theorems (`main.tex:340-343`). -/
theorem exists_nondegenerate_simpleMemory_witness :
    ∃ (S : StandardLIMDP (Fin 3) (ChebyshevGrid 6) (fun _ ↦ Unit) (fun _ ↦ Fin 2))
      (M : GeneralizedLIMDP (Fin 3) (ChebyshevGrid 6) (fun _ ↦ Unit) (fun _ ↦ Fin 2))
      (V_exec : ℝ) (s₀ : JointState (ChebyshevGrid 6) (fun _ : Fin 3 ↦ Unit)),
      0 < S.R ∧ S.R < V_exec ∧ 0 < M.R ∧ M.R < V_exec ∧
      0 < S.toGeneralizedLIMDP.tildeR ∧ 0 < M.tildeR ∧
      V_exec < stateDist (s₀ 0) (s₀ 2) ∧
      S.indepKernel 0 (s₀ 0) 1 ≠ S.indepKernel 0 (s₀ 0) 0 ∧
      M.agentKernel {0} ⟨0, by decide⟩ (rS {0} s₀) (fun _ ↦ 1) ≠
        M.agentKernel {0, 1} ⟨0, by decide⟩ (rS {0, 1} s₀) (fun _ ↦ 1) ∧
      S.IsDeterministic ∧ M.IsDeterministic ∧
      (⊤ : Finpartition (univ : Finset (Fin 3))) ≤ dP V_exec s₀ ∧
      (∃ ξ₀ : ℝ, 0 ≤ ξ₀ ∧ ∀ ⦃ξ : ℝ⦄, ξ₀ ≤ ξ → ∀ (η t : ℕ) {τ},
        τ ∈ (S.toGeneralizedLIMDP.trajPrefixPMF
          (S.simpleMemoryPolicy V_exec ξ η) s₀ t).support →
        ∀ {z}, z ∈ (dP V_exec τ.currentState).parts →
        ∀ b ∈ (S.toGeneralizedLIMDP.simpleMemoryExtraction V_exec ξ η z
          (infoHistory V_exec τ z) (rS z τ.currentState)).support,
          b.p = univ ∧ ∃ hz : z ⊆ b.p,
            z ∈ (gDP V_exec b.p b.state).parts ∧ rGS hz b.state = rS z τ.currentState) ∧
      (∃ ξ₀ : ℝ, 0 ≤ ξ₀ ∧ ∀ ⦃ξ : ℝ⦄, ξ₀ ≤ ξ → ∀ (η t : ℕ) {τ},
        τ ∈ (M.trajPrefixPMF (M.simpleMemoryPolicy V_exec ξ η) s₀ t).support →
        ∀ {z}, z ∈ (dP V_exec τ.currentState).parts →
        ∀ b ∈ (M.simpleMemoryExtraction V_exec ξ η z (infoHistory V_exec τ z)
          (rS z τ.currentState)).support, b.p = univ ∧ ∃ hz : z ⊆ b.p,
            z ∈ (gDP V_exec b.p b.state).parts ∧ rGS hz b.state = rS z τ.currentState) ∧
      (∃ ξ₀ : ℝ, 0 ≤ ξ₀ ∧ ∀ ⦃ξ : ℝ⦄, ξ₀ ≤ ξ → ∀ η : ℕ,
        |S.toGeneralizedLIMDP.optJointValue s₀ -
            S.toGeneralizedLIMDP.nonMarkovValue (S.simpleMemoryPolicy V_exec ξ η) s₀| ≤
          2 * S.γ ^ (visBuffer V_exec S.R + η + 1) * S.toGeneralizedLIMDP.tildeR /
            (1 - S.γ) ^ 2) ∧
      (∃ ξ₀ : ℝ, 0 ≤ ξ₀ ∧ ∀ ⦃ξ : ℝ⦄, ξ₀ ≤ ξ → ∀ η : ℕ,
        |M.optJointValue s₀ - M.nonMarkovValue (M.simpleMemoryPolicy V_exec ξ η) s₀| ≤
          2 * M.γ ^ (visBuffer V_exec M.R + η + 1) * M.tildeR / (1 - M.γ) ^ 2) ∧
      Filter.Tendsto
        (fun p : ℝ × ℕ ↦
          S.toGeneralizedLIMDP.nonMarkovValue (S.simpleMemoryPolicy V_exec p.1 p.2) s₀)
        (Filter.atTop ×ˢ Filter.atTop) (nhds (S.toGeneralizedLIMDP.optJointValue s₀)) ∧
      Filter.Tendsto
        (fun p : ℝ × ℕ ↦ M.nonMarkovValue (M.simpleMemoryPolicy V_exec p.1 p.2) s₀)
        (Filter.atTop ×ˢ Filter.atTop) (nhds (M.optJointValue s₀)) := by
  let S := smWitnessStdLIMDP
  let M := smWitnessGenLIMDP
  let V_exec : ℝ := 2
  let s₀ : JointState (ChebyshevGrid 6) (fun _ : Fin 3 ↦ Unit) :=
    fun i ↦ (⟨⟨2 * i.1, by omega⟩, 0⟩, ())
  have hSdet : S.IsDeterministic := fun _ s_i a_i ↦ by
    dsimp [S, smWitnessStdLIMDP]; split_ifs
    · exact ⟨(smGridStep6 s_i.1, ()), rfl⟩
    · exact ⟨s_i, rfl⟩
  have hMdet : M.IsDeterministic := fun g s_g _ i a_g ↦ by
    dsimp [M, smWitnessGenLIMDP]; split_ifs
    · exact ⟨(smGridStep6 (s_g i).1, ()), rfl⟩
    · exact ⟨s_g i, rfl⟩
  have h01 : stateDist (s₀ 0) (s₀ 1) ≤ V_exec := by
    simp [s₀, stateDist_apply, dist_chebyshevGrid_eq, V_exec]
  have h12 : stateDist (s₀ 1) (s₀ 2) ≤ V_exec := by
    simp [s₀, stateDist_apply, dist_chebyshevGrid_eq, V_exec]; norm_num
  have hview : (⊤ : Finpartition (univ : Finset (Fin 3))) ≤ dP V_exec s₀ := fun q hq ↦ by
    obtain rfl : q = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hq)
    rw [distPartition_def]
    obtain ⟨r, hr, h1r⟩ := (gDP V_exec univ (rS univ s₀)).exists_mem (mem_univ (1 : Fin 3))
    have h0r : (0 : Fin 3) ∈ r := same_part_of_stateDist_le hr h1r (mem_univ 0)
      (by rw [restrictState_apply, restrictState_apply]; exact (stateDist_comm _ _).trans_le h01)
    have h2r : (2 : Fin 3) ∈ r := same_part_of_stateDist_le hr h1r (mem_univ 2)
      (by rw [restrictState_apply, restrictState_apply]; exact h12)
    exact ⟨r, hr, fun j _ ↦ by fin_cases j <;> assumption⟩
  let p₀ : ChebyshevGrid 6 := ⟨0, 0⟩
  have htildeS : 0 < S.toGeneralizedLIMDP.tildeR := by
    have h1 : (1 : ℝ) ≤ S.toGeneralizedLIMDP.pairRewardMax 0 0 := by
      simpa [S, smWitnessStdLIMDP] using
        S.toGeneralizedLIMDP.abs_pairReward_le 0 0 (p₀, ()) 0 (p₀, ()) 0
    rw [S.toGeneralizedLIMDP.tildeR_def]
    linarith [(single_le_sum (fun j _ ↦ S.toGeneralizedLIMDP.pairRewardMax_nonneg 0 j)
        (mem_univ 0)).trans
      (single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ S.toGeneralizedLIMDP.pairRewardMax_nonneg i j)
        (mem_univ 0))]
  have htildeM : 0 < M.tildeR := by
    have h1 : (1 : ℝ) ≤ M.pairRewardMax 0 0 := by
      simpa [M, smWitnessGenLIMDP] using M.abs_pairReward_le 0 0 (p₀, ()) 0 (p₀, ()) 0
    rw [M.tildeR_def]
    linarith [(single_le_sum (fun j _ ↦ M.pairRewardMax_nonneg 0 j) (mem_univ 0)).trans
      (single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ M.pairRewardMax_nonneg i j) (mem_univ 0))]
  have hneS : S.indepKernel 0 (s₀ 0) 1 ≠ S.indepKernel 0 (s₀ 0) 0 := by
    intro heq
    have hval := congrArg (fun ν ↦ ν (p₀, ())) heq
    have hne : (p₀, ()) ≠ (smGridStep6 p₀, ()) := fun h ↦ by
      have hf := congrArg (fun x ↦ x.1.fst.1) h; dsimp [p₀, smGridStep6] at hf; omega
    have hs00 : s₀ 0 = (p₀, ()) := rfl
    dsimp [S, smWitnessStdLIMDP] at hval
    rw [hs00] at hval
    change (PMF.pure (smGridStep6 p₀, ()) : PMF (ChebyshevGrid 6 × Unit)) (p₀, ()) =
      PMF.pure (p₀, ()) (p₀, ()) at hval
    rw [PMF.pure_apply_of_ne _ _ hne, PMF.pure_apply_self] at hval
    exact zero_ne_one hval
  have hneM : M.agentKernel {0} ⟨0, by decide⟩ (rS {0} s₀) (fun _ ↦ 1) ≠
      M.agentKernel {0, 1} ⟨0, by decide⟩ (rS {0, 1} s₀) (fun _ ↦ 1) := by
    intro heq
    have hval := congrArg (fun ν ↦ ν (p₀, ())) heq
    have hne : (p₀, ()) ≠ (smGridStep6 p₀, ()) := fun h ↦ by
      have hf := congrArg (fun x ↦ x.1.fst.1) h; dsimp [p₀, smGridStep6] at hf; omega
    have hs00 : rS {0} s₀ ⟨0, by decide⟩ = (p₀, ()) := by rw [restrictState_apply]; rfl
    have hs01 : rS {0, 1} s₀ ⟨0, by decide⟩ = (p₀, ()) := by rw [restrictState_apply]; rfl
    dsimp [M, smWitnessGenLIMDP] at hval
    rw [hs00, hs01] at hval
    change (PMF.pure (smGridStep6 p₀, ()) : PMF (ChebyshevGrid 6 × Unit)) (p₀, ()) =
      PMF.pure (p₀, ()) (p₀, ()) at hval
    rw [PMF.pure_apply_of_ne _ _ hne, PMF.pure_apply_self] at hval
    exact zero_ne_one hval
  refine ⟨S, M, V_exec, s₀, by norm_num [S, smWitnessStdLIMDP],
    by norm_num [S, smWitnessStdLIMDP, V_exec], by norm_num [M, smWitnessGenLIMDP],
    by norm_num [M, smWitnessGenLIMDP, V_exec], htildeS, htildeM,
    by simp [s₀, stateDist_apply, dist_chebyshevGrid_eq, V_exec]; norm_num,
    hneS, hneM, hSdet, hMdet, hview, ?_,
    M.isValidExtraction_on_allInView_deterministic V_exec hMdet hview,
    S.abs_optJointValue_sub_simpleMemoryPolicy_le V_exec hSdet hview,
    M.abs_optJointValue_sub_simpleMemoryPolicy_le V_exec hMdet hview,
    S.tendsto_simpleMemoryPolicy_optJointValue V_exec hSdet hview,
    M.tendsto_simpleMemoryPolicy_optJointValue V_exec hMdet hview⟩
  simpa [S.simpleMemoryPolicy_def] using
    S.toGeneralizedLIMDP.isValidExtraction_on_allInView_deterministic V_exec
      hSdet.toGeneralizedLIMDP hview

end NondegenerateWitness
end Papers.arxiv_2506_04215
