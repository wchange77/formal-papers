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

public import Papers.arxiv_2506_04215.Trajectories
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cutoff Multi-Agent MDPs and Consistent Performance Policies

Cutoff Multi-Agent MDP partition refinements (`cutoffNextPartition`), rewards, transitions, proper
and general Cutoff policies, rollout trajectories, finite-horizon values, blockwise decomposition,
Proposition 5, Bellman optimality (`optCutoffPolicy`), and Consistent Performance Policies for
`arXiv:2506.04215v1` (Section 2.3, Appendices D and F.1) under standard Lean axioms;
`cutoffNextPartition` refines $Z(s') \cap \mathcal P$ blockwise (`main.tex:221-247`).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
namespace Papers.arxiv_2506_04215
open Finset

local notation "rGS" => restrictGroupState
local notation "rGA" => restrictGroupAction
local notation "gDP" => groupDistPartition

/-! ### Blockwise Cutoff Partition Refinement -/

private lemma pmf_eq_of_subsingleton {α : Type*} [Subsingleton α] (p q : PMF α) : p = q := by
  ext x; have hp := p.tsum_coe; have hq := q.tsum_coe
  rw [tsum_eq_single x fun y h ↦ (h (Subsingleton.elim y x)).elim] at hp hq; exact hp.trans hq.symm
private lemma add_mul_sum_pmf {α : Type*} [Fintype α] (ν : PMF α) (c γ : ℝ) (f : α → ℝ) :
    c + γ * ∑ x : α, (ν x).toReal * f x = ∑ x : α, (ν x).toReal * (c + γ * f x) := by
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, PMF.sum_toReal_eq_one, one_mul, mul_sum,
    mul_left_comm _ γ]
private lemma sum_attach_eq {α β : Type*} [AddCommMonoid β] {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    {f₁ : {x // x ∈ s₁} → β} {f₂ : {x // x ∈ s₂} → β} (hf : ∀ x h₁ h₂, f₁ ⟨x, h₁⟩ = f₂ ⟨x, h₂⟩) :
    ∑ x ∈ s₁.attach, f₁ x = ∑ x ∈ s₂.attach, f₂ x := sum_bij (fun x _ ↦ ⟨x.1, hs ▸ x.2⟩)
  (fun _ _ ↦ mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  (fun x _ ↦ ⟨⟨x.1, hs.symm ▸ x.2⟩, mem_attach _ _, rfl⟩) fun x _ ↦ hf x.1 x.2 _
private lemma sum_attach_singleton {α β : Type*} [AddCommMonoid β] {s : Finset α} {a : α}
    (ha : a ∈ s) (hs : s = {a}) (f : {x // x ∈ s} → β) : ∑ x ∈ s.attach, f x = f ⟨a, ha⟩ :=
  sum_eq_single ⟨a, ha⟩ (fun x _ h ↦ (h (Subtype.ext (mem_singleton.1 (hs ▸ x.2)))).elim)
    fun h ↦ (h (mem_attach _ _)).elim
section PartitionHelpers
variable {N : Type*} [DecidableEq N]
private lemma sum_attach_parts_eq_sum_restrict {m : Finset N} {P Q : Finpartition m} (hPQ : P ≤ Q)
    (f : ∀ p, p ⊆ m → ℝ) : ∑ p ∈ P.parts.attach, f p.1 (P.subset p.2) = ∑ q ∈ Q.parts.attach,
      ∑ p ∈ (P.restrict (Q.subset q.2)).parts.attach,
        f p.1 (((P.restrict (Q.subset q.2)).subset p.2).trans (Q.subset q.2)) := by
  let g (r : Finset N) : ℝ := if hr : r ⊆ m then f r hr else 0
  rw [show ∑ p ∈ P.parts.attach, f p.1 (P.subset p.2) = ∑ p ∈ P.parts.attach, g p.1 from
    sum_congr rfl fun r _ ↦ by simp [g, P.subset r.2], sum_attach _ g,
    sum_parts_eq_sum_restrict hPQ g]; exact sum_congr rfl fun q _ ↦ (sum_attach _ g).symm.trans
      (sum_congr rfl fun r _ ↦ by simp [g, ((P.restrict (Q.subset q.2)).subset r.2).trans
        (Q.subset q.2)])
private lemma mem_parts_top_of_nonempty {m : Finset N} (hm : m.Nonempty) :
    m ∈ (⊤ : Finpartition m).parts ∧ (⊤ : Finpartition m).parts = {m} := by
  obtain ⟨p, hp⟩ := (⊤ : Finpartition m).parts_nonempty hm.ne_empty
  obtain rfl : p = m := mem_singleton.1 (Finpartition.parts_top_subset m hp)
  exact ⟨hp, Subset.antisymm (Finpartition.parts_top_subset p) (singleton_subset_iff.2 hp)⟩
private lemma partProdPMF_top {m : Finset N} {Θ : N → Type*} [∀ i, Finite (Θ i)]
    (μ : ∀ q ∈ (⊤ : Finpartition m).parts, PMF (∀ i : q, Θ i.1)) (ν : PMF (∀ i : m, Θ i.1))
    (hν : ∀ hm : m ∈ (⊤ : Finpartition m).parts, μ m hm = ν) : partProdPMF ⊤ μ = ν := by
  rcases m.eq_empty_or_nonempty with rfl | hm; · exact pmf_eq_of_subsingleton _ _
  obtain ⟨hp, _⟩ := mem_parts_top_of_nonempty hm; have h := map_restrict_partProdPMF ⊤ μ hp
  change (partProdPMF ⊤ μ).map id = _ at h; rwa [PMF.map_id, hν hp] at h
private lemma restrict_refl_eq {m : Finset N} (P : Finpartition m) :
    P.restrict (Subset.refl m) = P := by
  ext p; simp only [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image]
  exact ⟨fun ⟨_, q, hq, h⟩ ↦ by subst h; rwa [inter_eq_left.2 (P.subset hq)],
    fun hp ↦ ⟨P.ne_empty hp, p, hp, inter_eq_left.2 (P.subset hp)⟩⟩
private lemma restrict_self_mem_parts {m p : Finset N} {P : Finpartition m} (hp : p ∈ P.parts) :
    P.restrict (P.subset hp) = ⊤ := le_antisymm le_top fun q hq ↦ by
  obtain rfl : q = p := mem_singleton.1 (Finpartition.parts_top_subset p hq)
  exact ⟨q, mem_erase.2 ⟨P.ne_empty hp, mem_image.2 ⟨q, hp, inter_self q⟩⟩, Subset.refl q⟩
lemma part_closed_of_mem_parts {m p : Finset N} {P : Finpartition m} (hp : p ∈ P.parts) :
    ∀ q ∈ P.parts, q ⊆ p ∨ Disjoint q p :=
  fun q hq ↦ (eq_or_ne q p).elim (fun h ↦ Or.inl h.le) (fun hne ↦ Or.inr (P.disjoint hq hp hne))
lemma part_closed_iff_le_splitPartition {m g : Finset N} (hg : g ⊆ m) {P : Finpartition m} :
    (∀ q ∈ P.parts, q ⊆ g ∨ Disjoint q g) ↔ P ≤ splitPartition hg := by
  refine ⟨fun hc q hq ↦ ?_, fun hP q hq ↦ ?_⟩
  · have hne := P.nonempty_of_mem_parts hq; refine (hc q hq).elim
      (fun hqg ↦ ⟨g, mem_parts_splitPartition_of_nonempty hg (hne.mono hqg), hqg⟩) fun hd ↦ ?_
    have hqs : q ⊆ m \ g := fun x hx ↦ mem_sdiff.2 ⟨P.subset hq hx, disjoint_left.1 hd hx⟩
    exact ⟨m \ g, sdiff_mem_parts_splitPartition_of_nonempty hg (hne.mono hqs), hqs⟩
  · obtain ⟨r, hr, hqr⟩ := hP hq; obtain ⟨x, hxr⟩ := (splitPartition hg).nonempty_of_mem_parts hr
    by_cases hxg : x ∈ g
    · exact Or.inl (((splitPartition hg).eq_of_mem_parts hr
        (mem_parts_splitPartition_of_nonempty hg ⟨x, hxg⟩) hxr hxg) ▸ hqr)
    · have hxs : x ∈ m \ g := mem_sdiff.2 ⟨(splitPartition hg).subset hr hxr, hxg⟩
      exact Or.inr (disjoint_sdiff_self_left.mono_left (((splitPartition hg).eq_of_mem_parts hr
        (sdiff_mem_parts_splitPartition_of_nonempty hg ⟨x, hxs⟩) hxr hxs) ▸ hqr))
private lemma part_closed_of_le {m g : Finset N} (hg : g ⊆ m) {P Q : Finpartition m} (hQP : Q ≤ P)
    (hc : ∀ p ∈ P.parts, p ⊆ g ∨ Disjoint p g) : ∀ q ∈ Q.parts, q ⊆ g ∨ Disjoint q g :=
  (part_closed_iff_le_splitPartition hg).2 (hQP.trans ((part_closed_iff_le_splitPartition hg).1 hc))
private lemma mem_parts_restrict_iff_of_closed {m g : Finset N} (hg : g ⊆ m) {P : Finpartition m}
    (hc : ∀ p ∈ P.parts, p ⊆ g ∨ Disjoint p g) {q : Finset N} :
    q ∈ (P.restrict hg).parts ↔ q ∈ P.parts ∧ q ⊆ g := by
  rw [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image]
  refine ⟨?_, fun ⟨hq, hqg⟩ ↦ ⟨P.ne_empty hq, q, hq, inter_eq_left.2 hqg⟩⟩; rintro ⟨hne, p, hp, rfl⟩
  exact (hc p hp).elim (fun hpg ↦ by rw [inter_eq_left.2 hpg]; exact ⟨hp, hpg⟩)
    fun hd ↦ (hne (disjoint_iff_inter_eq_empty.1 hd)).elim
private lemma map_restrict_partProdPMF_of_closed {m p : Finset N} (hp : p ⊆ m) {P : Finpartition m}
    (hc : ∀ q ∈ P.parts, q ⊆ p ∨ Disjoint q p) {Θ : N → Type*} [∀ i, Finite (Θ i)]
    (ρ : (∀ i : m, Θ i.1) → ∀ i : p, Θ i.1) (hρ : ∀ θ (i : p), ρ θ i = θ ⟨i.1, hp i.2⟩)
    (μ : ∀ q ∈ P.parts, PMF (∀ i : q, Θ i.1))
    (ν : ∀ q ∈ (P.restrict hp).parts, PMF (∀ i : q, Θ i.1)) (hμν : ∀ q hqP hqR, μ q hqP = ν q hqR) :
    (partProdPMF P μ).map ρ = partProdPMF (P.restrict hp) ν := by
  rw [← (funext fun θ ↦ funext fun i ↦ (hρ θ i).symm : (fun θ (i : p) ↦ θ ⟨i.1, hp i.2⟩) = ρ)]
  rcases p.eq_empty_or_nonempty with rfl | hp_ne; · exact pmf_eq_of_subsingleton _ _
  have hs := (part_closed_iff_le_splitPartition hp).1 hc; rw [← partProdPMF_restrict_eq hs μ]
  exact (map_restrict_partProdPMF (splitPartition hp) (fun _ hq ↦
    partProdPMF (P.restrict ((splitPartition hp).subset hq))
      fun r hr ↦ μ r (mem_parts_of_mem_restrict hs hq hr))
    (mem_parts_splitPartition_of_nonempty hp hp_ne)).trans
    (partProdPMF_congr rfl _ _ fun q _ hqR ↦ hμν q _ hqR)
end PartitionHelpers
section CutoffNextPartition
variable {N : Type*} [DecidableEq N] {X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
private lemma groupDistPartition_le_of_subset (V : ℝ) {m p : Finset N} (hp : p ⊆ m)
    (s : GroupState X Y m) {q : Finset N} (hq : q ∈ (gDP V p (rGS hp s)).parts) :
    ∃ r ∈ (gDP V m s).parts, q ⊆ r := by
  have hlift {u v} (h : Relation.EqvGen (DistStepRel V (rGS hp s)) u v) :
      Relation.EqvGen (DistStepRel V s) u v := by
    induction h with
    | rel u v huv => rcases distStepRel_iff.1 huv with ⟨hu, hv, hd⟩
                     exact .rel u v (distStepRel_iff.2 ⟨hp hu, hp hv, by simpa using hd⟩)
    | refl => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  obtain ⟨i, hiq⟩ := (gDP V p (rGS hp s)).nonempty_of_mem_parts hq
  obtain ⟨r, hr, hir⟩ := (gDP V m s).exists_mem (hp ((gDP V p (rGS hp s)).subset hq hiq))
  exact ⟨r, hr, fun j hjq ↦ let ⟨hjp, hrel⟩ := (same_part_groupDistPartition_iff hq hiq).1 hjq
    (same_part_groupDistPartition_iff hr hir).2 ⟨hp hjp, hlift hrel⟩⟩
/-- Blockwise Cutoff partition refinement refining each block $p \in \mathcal P$ by $Z_V(s'_p)$. -/
def cutoffNextPartition (V : ℝ) {m : Finset N} (P : Finpartition m) (s' : GroupState X Y m) :
    Finpartition m := P.bind fun p hp ↦ groupDistPartition V p (restrictGroupState (P.subset hp) s')
lemma cutoffNextPartition_def (V : ℝ) {m : Finset N} (P : Finpartition m) (s' : GroupState X Y m) :
    cutoffNextPartition V P s' =
      P.bind fun p hp ↦ groupDistPartition V p (restrictGroupState (P.subset hp) s') := by rfl
local notation "cNP" => cutoffNextPartition
theorem cutoffNextPartition_le_self (V : ℝ) {m : Finset N} (P : Finpartition m)
    (s' : GroupState X Y m) : cutoffNextPartition V P s' ≤ P := fun _ hq ↦
  let ⟨p, hp, hqp⟩ := Finpartition.mem_bind.1 hq; ⟨p, hp, (gDP V p _).subset hqp⟩
theorem cutoffNextPartition_le_groupDistPartition (V : ℝ) {m : Finset N} (P : Finpartition m)
    (s' : GroupState X Y m) : cutoffNextPartition V P s' ≤ groupDistPartition V m s' := fun _ hq ↦
  let ⟨_, hp, hqp⟩ := Finpartition.mem_bind.1 hq
  groupDistPartition_le_of_subset V (P.subset hp) s' hqp
@[simp] theorem cutoffNextPartition_top (V : ℝ) {m : Finset N} (s' : GroupState X Y m) :
    cutoffNextPartition V (⊤ : Finpartition m) s' = groupDistPartition V m s' := by
  rcases m.eq_empty_or_nonempty with rfl | hm; · ext; simp [(Finpartition.parts_eq_empty_iff).2 rfl]
  refine le_antisymm (cutoffNextPartition_le_groupDistPartition V ⊤ s') fun q hq ↦ ?_
  obtain ⟨hp, _⟩ := mem_parts_top_of_nonempty hm; exact ⟨q, Finpartition.mem_bind.2
    ⟨m, hp, by simpa only [restrictGroupState_refl] using hq⟩, le_rfl⟩
theorem cutoffNextPartition_mono_threshold {V₁ V₂ : ℝ} (hV : V₁ ≤ V₂) {m : Finset N}
    (P : Finpartition m) (s' : GroupState X Y m) :
    cutoffNextPartition V₁ P s' ≤ cutoffNextPartition V₂ P s' := fun _ hq ↦
  let ⟨p, hp, hqp⟩ := Finpartition.mem_bind.1 hq
  let ⟨r, hr, hqr⟩ := groupDistPartition_mono hV p (rGS (P.subset hp) s') hqp
  ⟨r, Finpartition.mem_bind.2 ⟨p, hp, hr⟩, hqr⟩
theorem cutoffNextPartition_mono_part (V : ℝ) {m : Finset N} {P₁ P₂ : Finpartition m} (hP : P₁ ≤ P₂)
    (s' : GroupState X Y m) : cutoffNextPartition V P₁ s' ≤ cutoffNextPartition V P₂ s' := by
  intro _ hq; obtain ⟨p₁, hp₁, hqp₁⟩ := Finpartition.mem_bind.1 hq; obtain ⟨p₂, hp₂, hp₁₂⟩ := hP hp₁
  rw [Subsingleton.elim (P₁.subset hp₁) (hp₁₂.trans (P₂.subset hp₂)),
    ← restrictGroupState_trans hp₁₂ (P₂.subset hp₂) s'] at hqp₁
  obtain ⟨r, hr, hqr⟩ := groupDistPartition_le_of_subset V hp₁₂ _ hqp₁
  exact ⟨r, Finpartition.mem_bind.2 ⟨p₂, hp₂, hr⟩, hqr⟩
theorem cutoffNextPartition_restrict_of_closed (V : ℝ) {m g : Finset N} (hg : g ⊆ m)
    {P : Finpartition m} (hclosed : ∀ p ∈ P.parts, p ⊆ g ∨ Disjoint p g) (s' : GroupState X Y m) :
    (cutoffNextPartition V P s').restrict hg =
      cutoffNextPartition V (P.restrict hg) (restrictGroupState hg s') := by
  ext r; rw [mem_parts_restrict_iff_of_closed hg
    (part_closed_of_le hg (cutoffNextPartition_le_self V P s') hclosed),
    cutoffNextPartition, cutoffNextPartition, Finpartition.mem_bind, Finpartition.mem_bind]
  refine ⟨fun ⟨⟨p, hp, hrp⟩, hrg⟩ ↦ ?_, fun ⟨p, hp_rest, hrp⟩ ↦ ?_⟩
  · obtain ⟨x, hxr⟩ := (gDP V p _).nonempty_of_mem_parts hrp
    have hpg := (hclosed p hp).resolve_right (not_disjoint_iff.2 ⟨x, (gDP V p _).subset hrp hxr,
      hrg hxr⟩); exact ⟨p, (mem_parts_restrict_iff_of_closed hg hclosed).2 ⟨hp, hpg⟩,
        by simpa only [restrictGroupState_trans] using hrp⟩
  · obtain ⟨hp, hpg⟩ := (mem_parts_restrict_iff_of_closed hg hclosed).1 hp_rest
    rw [restrictGroupState_trans] at hrp; exact ⟨⟨p, hp, hrp⟩, ((gDP V p _).subset hrp).trans hpg⟩
theorem cutoffNextPartition_restrict_congr (V : ℝ) {m g : Finset N} (hg : g ⊆ m)
    {P₁ P₂ : Finpartition m} (hclosed₁ : ∀ p ∈ P₁.parts, p ⊆ g ∨ Disjoint p g)
    (hclosed₂ : ∀ p ∈ P₂.parts, p ⊆ g ∨ Disjoint p g) (hP : P₁.restrict hg = P₂.restrict hg)
    (s' : GroupState X Y m) :
    (cutoffNextPartition V P₁ s').restrict hg = (cutoffNextPartition V P₂ s').restrict hg := by
  rw [cutoffNextPartition_restrict_of_closed V hg hclosed₁ s',
    cutoffNextPartition_restrict_of_closed V hg hclosed₂ s', hP]
/-- Iterated blockwise partition sequence along a `k`-step state rollout. -/
def evolvePartition (V : ℝ) {m : Finset N} :
    ∀ {k : ℕ}, Finpartition m → (Fin (k + 1) → GroupState X Y m) → Fin (k + 1) → Finpartition m
  | 0, P₀, _, _ => P₀
  | _ + 1, P₀, states, u =>
      Fin.cases P₀ (evolvePartition V (cutoffNextPartition V P₀ (states 1)) (Fin.tail states)) u
@[simp] lemma evolvePartition_zero (V : ℝ) {m : Finset N} {k : ℕ} (P₀ : Finpartition m)
    (states : Fin (k + 1) → GroupState X Y m) : evolvePartition V P₀ states 0 = P₀ := by
  cases k <;> rfl
@[simp] lemma evolvePartition_cons_succ (V : ℝ) {m : Finset N} {k : ℕ} (P₀ : Finpartition m)
    (s : GroupState X Y m) (states : Fin (k + 1) → GroupState X Y m) (j : Fin (k + 1)) :
    evolvePartition V P₀ (Fin.cons s states) j.succ =
      evolvePartition V (cutoffNextPartition V P₀ (states 0)) states j := by rfl
end CutoffNextPartition
local notation "cNP" => cutoffNextPartition
/-- Valid Cutoff MDP state $(s, \mathcal P) \in \mathcal S^{\mathcal C}$ (`main.tex:219`). -/
@[ext] structure CutoffState {N : Type*} [DecidableEq N] (X : Type*) [PseudoMetricSpace X]
    (Y : N → Type*) (V : ℝ) (m : Finset N) where
  /-- Subgroup state component $s \in \mathcal S_m$. -/
  s : GroupState X Y m
  /-- Active communication partition $\mathcal P$ over $m$. -/
  P : Finpartition m
  /-- Refinement validity $\mathcal P \le Z_V(s)$. -/
  valid : P ≤ groupDistPartition V m s

/-! ### Proper and General Cutoff Policies and Rollout Trajectories -/
/-- Stationary proper Cutoff policy family $(\pi_p)_{p \subseteq \mathcal N}$ (`main.tex:233`). -/
abbrev ProperCutoffStationary (N X : Type*) (Y A : N → Type*) : Type _ :=
  ∀ p : Finset N, GroupState X Y p → PMF (GroupAction A p)
/-- Non-stationary proper Cutoff policy $(\pi_t)_{t \in \mathbb N}$ (`main.tex:233`). -/
abbrev ProperCutoffHorizon (N X : Type*) (Y A : N → Type*) : Type _ :=
  ℕ → ProperCutoffStationary N X Y A
/-- General (possibly improper) non-stationary Cutoff policy on $m$. -/
abbrev GeneralCutoffHorizon {N : Type*} [DecidableEq N] (m : Finset N) (X : Type*)
    (Y A : N → Type*) : Type _ := ℕ → GroupState X Y m → Finpartition m → PMF (GroupAction A m)
section CutoffPolicies
variable {N X : Type*} {Y A : N → Type*}
/-- Blockwise product action distribution induced by a stationary proper Cutoff policy. -/
def ProperCutoffStationary.act [DecidableEq N] [∀ i, Finite (A i)]
    (π : ProperCutoffStationary N X Y A) {m : Finset N} (s : GroupState X Y m)
    (Q : Finpartition m) : PMF (GroupAction A m) :=
  partProdPMF (Θ := A) Q fun q hq ↦ π q (restrictGroupState (Q.subset hq) s)
lemma ProperCutoffStationary.act_def [DecidableEq N] [∀ i, Finite (A i)]
    (π : ProperCutoffStationary N X Y A) {m : Finset N} (s : GroupState X Y m)
    (Q : Finpartition m) : π.act s Q =
      partProdPMF (Θ := A) Q fun q hq ↦ π q (restrictGroupState (Q.subset hq) s) := by rfl
/-- Embedding a proper Cutoff horizon policy as a `GeneralCutoffHorizon` on $m$. -/
def ProperCutoffHorizon.toGeneral [DecidableEq N] [∀ i, Finite (A i)]
    (π : ProperCutoffHorizon N X Y A) (m : Finset N) : GeneralCutoffHorizon m X Y A :=
  fun t s Q ↦ (π t).act s Q
@[simp] lemma ProperCutoffHorizon.toGeneral_apply [DecidableEq N] [∀ i, Finite (A i)]
    (π : ProperCutoffHorizon N X Y A) (m : Finset N) (t : ℕ) (s : GroupState X Y m)
    (Q : Finpartition m) : π.toGeneral m t s Q = (π t).act s Q := by rfl
/-- Viewing a joint stationary policy as an improper Cutoff policy (`appendix.tex:754`). -/
def StationaryPolicy.toCutoff [Fintype N] [DecidableEq N] (π : StationaryPolicy N X Y A) :
    GeneralCutoffHorizon (univ : Finset N) X Y A :=
  fun _ s _ ↦ (π (univPiEquiv (fun i ↦ X × Y i) s)).map (univPiEquiv A).symm
@[simp] lemma StationaryPolicy.toCutoff_apply [Fintype N] [DecidableEq N]
    (π : StationaryPolicy N X Y A) (t : ℕ) (s : GroupState X Y univ)
    (Q : Finpartition (univ : Finset N)) :
    π.toCutoff t s Q = (π (univPiEquiv (fun i ↦ X × Y i) s)).map (univPiEquiv A).symm := by rfl
/-- Finite `k`-step rollout trajectory in the Cutoff MDP on $m$. -/
@[ext] structure CutoffTraj {N : Type*} (m : Finset N) (X : Type*) (Y A : N → Type*) (k : ℕ) where
  /-- Visited subgroup states over `k + 1` time instants. -/
  states : Fin (k + 1) → GroupState X Y m
  /-- Executed subgroup actions over `k` transitions. -/
  actions : Fin k → GroupAction A m
instance instFintypeCutoffTraj [DecidableEq N] {m : Finset N} [Fintype X] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] (k : ℕ) : Fintype (CutoffTraj m X Y A k) :=
  Fintype.ofEquiv ((Fin (k + 1) → GroupState X Y m) × (Fin k → GroupAction A m))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun τ ↦ (τ.states, τ.actions), fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Zero-step Cutoff trajectory initialized at `s`. -/
def CutoffTraj.initial {m : Finset N} (s : GroupState X Y m) : CutoffTraj m X Y A 0 :=
  ⟨fun _ ↦ s, fun i ↦ Fin.elim0 i⟩
/-- Prepending initial state-action pair `(s, a)` to a `k`-step Cutoff trajectory. -/
def CutoffTraj.cons {m : Finset N} {k : ℕ} (s : GroupState X Y m) (a : GroupAction A m)
    (τ : CutoffTraj m X Y A k) : CutoffTraj m X Y A (k + 1) :=
  ⟨Fin.cons s τ.states, Fin.cons a τ.actions⟩
end CutoffPolicies

/-! ### Cutoff Rewards, Transitions, Values, and Optimality -/
namespace GeneralizedLIMDP
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}
section CutoffRewards
variable (M : GeneralizedLIMDP N X Y A)
/-- Subgroup Cutoff reward $r^{\mathcal C}_g((s, \mathcal P), a)$ (`appendix.tex:426`). -/
def cutoffSubReward {m g : Finset N} (hg : g ⊆ m) (s : GroupState X Y m) (P : Finpartition m)
    (a : GroupAction A m) : ℝ := ∑ q ∈ (P.restrict hg).parts.attach,
  M.subgroupReward q.1 (restrictGroupState (((P.restrict hg).subset q.2).trans hg) s)
    (restrictGroupAction (((P.restrict hg).subset q.2).trans hg) a)
lemma cutoffSubReward_def {m g : Finset N} (hg : g ⊆ m) (s : GroupState X Y m)
    (P : Finpartition m) (a : GroupAction A m) : M.cutoffSubReward hg s P a =
      ∑ q ∈ (P.restrict hg).parts.attach,
        M.subgroupReward q.1 (restrictGroupState (((P.restrict hg).subset q.2).trans hg) s)
          (restrictGroupAction (((P.restrict hg).subset q.2).trans hg) a) := by rfl
/-- Full Cutoff reward $r^{\mathcal C}((s, \mathcal P), a)$ (`main.tex:222`). -/
def cutoffReward {m : Finset N} (s : GroupState X Y m) (P : Finpartition m)
    (a : GroupAction A m) : ℝ := M.cutoffSubReward (Subset.refl m) s P a
lemma cutoffReward_def {m : Finset N} (s : GroupState X Y m) (P : Finpartition m)
    (a : GroupAction A m) : M.cutoffReward s P a = M.cutoffSubReward (Subset.refl m) s P a := by rfl
theorem cutoffReward_eq_sum_parts {m : Finset N} (s : GroupState X Y m) (P : Finpartition m)
    (a : GroupAction A m) : M.cutoffReward s P a = ∑ p ∈ P.parts.attach,
      M.subgroupReward p.1 (restrictGroupState (P.subset p.2) s)
        (restrictGroupAction (P.subset p.2) a) :=
  sum_attach_eq (congrArg Finpartition.parts (restrict_refl_eq P)) fun _ _ _ ↦ rfl
@[simp] lemma cutoffReward_top {m : Finset N} (s : GroupState X Y m) (a : GroupAction A m) :
    M.cutoffReward s (⊤ : Finpartition m) a = M.subgroupReward m s a := by
  rw [M.cutoffReward_eq_sum_parts]; rcases m.eq_empty_or_nonempty with rfl | hm
  · have he := (Finpartition.parts_eq_empty_iff (P := (⊤ : Finpartition (∅ : Finset N)))).2 rfl
    exact (sum_eq_zero fun p _ ↦ (notMem_empty p.1 (he ▸ p.2)).elim).trans
      (M.subgroupReward_empty s a).symm
  · obtain ⟨hp, hs⟩ := mem_parts_top_of_nonempty hm
    rw [sum_attach_singleton hp hs, restrictGroupState_refl, restrictGroupAction_refl]
theorem cutoffReward_splitPartition {m z : Finset N} (hz : z ⊆ m) (s : GroupState X Y m)
    {P : Finpartition m} (hP : P ≤ splitPartition hz) (a : GroupAction A m) : M.cutoffReward s P a =
      M.cutoffSubReward hz s P a + M.cutoffSubReward (sdiff_subset : m \ z ⊆ m) s P a := by
  let f (r : Finset N) : ℝ := if hr : r ⊆ m then M.subgroupReward r (rGS hr s) (rGA hr a) else 0
  have hf0 : f ∅ = 0 := by simp [f, M.subgroupReward_empty]
  have hsub {g} (hg : g ⊆ m) : M.cutoffSubReward hg s P a = ∑ p ∈ P.parts, f (p ∩ g) :=
    (sum_congr rfl fun q _ ↦ by simp [f, ((P.restrict hg).subset q.2).trans hg]).trans
      ((sum_attach _ f).trans (P.sum_restrict hg f hf0))
  rw [M.cutoffReward_eq_sum_parts, hsub hz, hsub sdiff_subset, ← sum_add_distrib,
    ← sum_attach (s := P.parts)]; refine sum_congr rfl fun p _ ↦ ?_
  rcases (part_closed_iff_le_splitPartition hz).2 hP p.1 p.2 with hpz | hd
  · rw [inter_eq_left.2 hpz, disjoint_iff_inter_eq_empty.1
      (disjoint_sdiff_self_right.mono_left hpz), hf0, add_zero]; simp [f, P.subset p.2]
  · have hps : p.1 ⊆ m \ z := fun x hx ↦ mem_sdiff.2 ⟨P.subset p.2 hx, disjoint_left.1 hd hx⟩
    rw [disjoint_iff_inter_eq_empty.1 hd, inter_eq_left.2 hps, hf0, zero_add]
    simp [f, P.subset p.2]
end CutoffRewards
section CutoffTransitions
variable [Finite X] [∀ i, Finite (Y i)] (M : GeneralizedLIMDP N X Y A)
/-- Cutoff state transition $\prod_{p \in \mathcal P} P_p(s'_p \mid s_p, a_p)$ on `m`. -/
def cutoffStateTransition {m : Finset N} (s : GroupState X Y m) (P : Finpartition m)
    (a : GroupAction A m) : PMF (GroupState X Y m) := partProdPMF (Θ := fun i ↦ X × Y i) P
  fun p hp ↦ M.subgroupTransition p (restrictGroupState (P.subset hp) s)
    (restrictGroupAction (P.subset hp) a)
lemma cutoffStateTransition_def {m : Finset N} (s : GroupState X Y m) (P : Finpartition m)
    (a : GroupAction A m) : M.cutoffStateTransition s P a = partProdPMF (Θ := fun i ↦ X × Y i) P
      fun p hp ↦ M.subgroupTransition p (restrictGroupState (P.subset hp) s)
        (restrictGroupAction (P.subset hp) a) := by rfl
@[simp] lemma cutoffStateTransition_top {m : Finset N} (s : GroupState X Y m)
    (a : GroupAction A m) : M.cutoffStateTransition s (⊤ : Finpartition m) a =
      M.subgroupTransition m s a :=
  partProdPMF_top _ _ fun _ ↦ by rw [restrictGroupState_refl, restrictGroupAction_refl]
theorem cutoffStateTransition_eq_zero_of_lt_stateDist {m : Finset N} {s s' : GroupState X Y m}
    {P : Finpartition m} {a : GroupAction A m} {i : m} (hd : 1 < stateDist (s i) (s' i)) :
    M.cutoffStateTransition s P a s' = 0 := by
  obtain ⟨p, hp, hip⟩ := P.exists_mem i.2; rw [cutoffStateTransition, partProdPMF_apply]
  exact prod_eq_zero (mem_attach _ ⟨p, hp⟩)
    (M.subgroupTransition_eq_zero_of_lt_stateDist (i := ⟨i.1, hip⟩) (by simpa using hd))
theorem stateDist_le_one_of_mem_support_cutoffStateTransition {m : Finset N}
    {s s' : GroupState X Y m} {P : Finpartition m} {a : GroupAction A m}
    (hs' : s' ∈ (M.cutoffStateTransition s P a).support) (i : m) : stateDist (s i) (s' i) ≤ 1 :=
  le_of_not_gt fun h ↦
    (PMF.mem_support_iff _ _).1 hs' (M.cutoffStateTransition_eq_zero_of_lt_stateDist h)
/-- Full Cutoff MDP transition kernel $P^{\mathcal C}$ on `CutoffState X Y V m`. -/
def cutoffTransition (V : ℝ) {m : Finset N} (cs : CutoffState X Y V m) (a : GroupAction A m) :
    PMF (CutoffState X Y V m) := (M.cutoffStateTransition cs.s cs.P a).map fun s' ↦
  ⟨s', cutoffNextPartition V cs.P s', cutoffNextPartition_le_groupDistPartition V cs.P s'⟩
theorem cutoffTransition_apply (V : ℝ) {m : Finset N} (cs cs' : CutoffState X Y V m)
    (a : GroupAction A m) : M.cutoffTransition V cs a cs' =
      if cs'.P = cutoffNextPartition V cs.P cs'.s then M.cutoffStateTransition cs.s cs.P a cs'.s
      else 0 := by
  classical
  rw [cutoffTransition, PMF.map_apply, tsum_eq_single cs'.s]
  · exact if_congr ⟨fun h ↦ congrArg CutoffState.P h, fun h ↦ CutoffState.ext rfl h⟩ rfl rfl
  · exact fun _ hs' ↦ ite_eq_right_iff.2 fun h ↦ (hs' (congrArg CutoffState.s h).symm).elim
/-- Rollout distribution of `k`-step Cutoff trajectories under policy `π` and partition `P'`. -/
def cutoffTrajPMF (V : ℝ) {m : Finset N} (π : GeneralCutoffHorizon m X Y A) :
    ∀ (_ k : ℕ), GroupState X Y m → Finpartition m → Finpartition m → PMF (CutoffTraj m X Y A k)
  | _, 0, s, _, _ => PMF.pure (CutoffTraj.initial s)
  | h, k + 1, s, P, P' => (π h s P').bind fun a ↦ (M.cutoffStateTransition s P a).bind fun s' ↦
      (cutoffTrajPMF V π (h + 1) k s'
        (cutoffNextPartition V P s') (cutoffNextPartition V P' s')).map (CutoffTraj.cons s a)
@[simp] lemma cutoffTrajPMF_zero (V : ℝ) {m : Finset N} (π : GeneralCutoffHorizon m X Y A)
    (h : ℕ) (s : GroupState X Y m) (P P' : Finpartition m) :
    M.cutoffTrajPMF V π h 0 s P P' = PMF.pure (CutoffTraj.initial s) := by rfl
@[simp] lemma cutoffTrajPMF_succ (V : ℝ) {m : Finset N} (π : GeneralCutoffHorizon m X Y A)
    (h k : ℕ) (s : GroupState X Y m) (P P' : Finpartition m) :
    M.cutoffTrajPMF V π h (k + 1) s P P' = (π h s P').bind fun a ↦
      (M.cutoffStateTransition s P a).bind fun s' ↦ (M.cutoffTrajPMF V π (h + 1) k s'
        (cutoffNextPartition V P s') (cutoffNextPartition V P' s')).map (CutoffTraj.cons s a) := by
  rfl
theorem isLocalMovement_of_mem_support_cutoffTrajPMF {V : ℝ} {m : Finset N}
    {π : GeneralCutoffHorizon m X Y A} {h k : ℕ} {s : GroupState X Y m} {P P' : Finpartition m}
    {τ : CutoffTraj m X Y A k} (hτ : τ ∈ (M.cutoffTrajPMF V π h k s P P').support) :
    τ.states 0 = s ∧
      ∀ (u : Fin k) (i : m), stateDist (τ.states u.castSucc i) (τ.states u.succ i) ≤ 1 := by
  induction k generalizing h s P P' with
  | zero => rw [cutoffTrajPMF, PMF.support_pure, Set.mem_singleton_iff] at hτ
            subst hτ; exact ⟨rfl, fun u ↦ Fin.elim0 u⟩
  | succ k ih =>
    rw [cutoffTrajPMF, PMF.mem_support_bind_iff] at hτ; obtain ⟨a, _, hτ⟩ := hτ
    rw [PMF.mem_support_bind_iff] at hτ; obtain ⟨s', hs', hτ⟩ := hτ
    rw [PMF.mem_support_map_iff] at hτ; obtain ⟨τ', hτ', rfl⟩ := hτ; obtain ⟨h0, hm⟩ := ih hτ'
    exact ⟨rfl, fun u i ↦ Fin.cases
      (h0 ▸ M.stateDist_le_one_of_mem_support_cutoffStateTransition hs' i) (hm · i) u⟩
end CutoffTransitions
section CutoffValues
variable [Fintype X] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] (M : GeneralizedLIMDP N X Y A)
/-- Recursive `k`-step Cutoff value (`appendix.tex:419-426`). -/
def cutoffStepsVal (V : ℝ) {m g : Finset N} (π : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m) :
    ℕ → ℕ → GroupState X Y m → Finpartition m → Finpartition m → ℝ
  | _, 0, _, _, _ => 0
  | h, k + 1, s, P, P' => ∑ a : GroupAction A m, (π h s P' a).toReal * (M.cutoffSubReward hg s P a +
      M.γ * ∑ s' : GroupState X Y m, (M.cutoffStateTransition s P a s').toReal *
        cutoffStepsVal V π hg (h + 1) k s'
          (cutoffNextPartition V P s') (cutoffNextPartition V P' s'))
@[simp] lemma cutoffStepsVal_zero (V : ℝ) {m g : Finset N} (π : GeneralCutoffHorizon m X Y A)
    (hg : g ⊆ m) (h : ℕ) (s : GroupState X Y m) (P P' : Finpartition m) :
    M.cutoffStepsVal V π hg h 0 s P P' = 0 := by rfl
lemma cutoffStepsVal_succ (V : ℝ) {m g : Finset N} (π : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m)
    (h k : ℕ) (s : GroupState X Y m) (P P' : Finpartition m) : M.cutoffStepsVal V π hg h (k + 1) s
    P P' = ∑ a : GroupAction A m, (π h s P' a).toReal * (M.cutoffSubReward hg s P a + M.γ *
      ∑ s' : GroupState X Y m, (M.cutoffStateTransition s P a s').toReal * M.cutoffStepsVal V π hg
        (h + 1) k s' (cutoffNextPartition V P s') (cutoffNextPartition V P' s')) := by rfl
/-- Inclusive-horizon Cutoff subgroup value $[V^{\pi\lvert^{P'}}_{h, h'}]_g(s, \mathcal P)$. -/
def cutoffSubValue (V : ℝ) {m g : Finset N} (π : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m)
    (h h' : ℕ) (s : GroupState X Y m) (P P' : Finpartition m) : ℝ :=
  if h ≤ h' then M.cutoffStepsVal V π hg h (h' + 1 - h) s P P' else 0
lemma cutoffSubValue_def (V : ℝ) {m g : Finset N} (π : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m)
    (h h' : ℕ) (s : GroupState X Y m) (P P' : Finpartition m) :
    M.cutoffSubValue V π hg h h' s P P' =
      if h ≤ h' then M.cutoffStepsVal V π hg h (h' + 1 - h) s P P' else 0 := by rfl
/-- Matched-partition finite-horizon Cutoff value $V^\pi_h(s, \mathcal P)$ (`main.tex:237`). -/
def cutoffValue (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ) {m : Finset N}
    (s : GroupState X Y m) (P : Finpartition m) : ℝ :=
  M.cutoffSubValue V (π.toGeneral m) (Subset.refl m) h H s P P
lemma cutoffValue_def (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ) {m : Finset N}
    (s : GroupState X Y m) (P : Finpartition m) : M.cutoffValue V π H h s P =
      M.cutoffSubValue V (π.toGeneral m) (Subset.refl m) h H s P P := by rfl
/-- Subgroup Cutoff value $[V^\pi_h]_g(s, \mathcal P)$ (`appendix.tex:419`). -/
def cutoffGroupValue (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ) {m g : Finset N}
    (hg : g ⊆ m) (s : GroupState X Y m) (P : Finpartition m) : ℝ :=
  M.cutoffSubValue V (π.toGeneral m) hg h H s P P
lemma cutoffGroupValue_def (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ) {m g : Finset N}
    (hg : g ⊆ m) (s : GroupState X Y m) (P : Finpartition m) : M.cutoffGroupValue V π H h hg s P =
      M.cutoffSubValue V (π.toGeneral m) hg h H s P P := by rfl
/-- Mismatched-partition subgroup Cutoff value $[V^{\pi\lvert^{P'}}_h]_g(s, \mathcal P)$. -/
def cutoffMismatchGroupValue (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ) {m g : Finset N}
    (hg : g ⊆ m) (s : GroupState X Y m) (P P' : Finpartition m) : ℝ :=
  M.cutoffSubValue V (π.toGeneral m) hg h H s P P'
lemma cutoffMismatchGroupValue_def (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ)
    {m g : Finset N} (hg : g ⊆ m) (s : GroupState X Y m) (P P' : Finpartition m) :
    M.cutoffMismatchGroupValue V π H h hg s P P' =
      M.cutoffSubValue V (π.toGeneral m) hg h H s P P' := by rfl
/-- Contracted-horizon subgroup Cutoff value $[V^\pi_{0, H - 1}]_g(s, \mathcal P)$. -/
def cutoffContractedGroupValue (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H : ℕ) {m g : Finset N}
    (hg : g ⊆ m) (s : GroupState X Y m) (P : Finpartition m) : ℝ :=
  M.cutoffStepsVal V (π.toGeneral m) hg 0 H s P P
lemma cutoffContractedGroupValue_def (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H : ℕ)
    {m g : Finset N} (hg : g ⊆ m) (s : GroupState X Y m) (P : Finpartition m) :
    M.cutoffContractedGroupValue V π H hg s P =
      M.cutoffStepsVal V (π.toGeneral m) hg 0 H s P P := by rfl
/-- Joint-state Cutoff value $V^\pi_h(s, \mathcal P)$ on `Finset.univ`. -/
def cutoffJointValue (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ) (s : JointState X Y)
    (P : Finpartition (univ : Finset N)) : ℝ := M.cutoffValue V π H h (restrictState univ s) P
lemma cutoffJointValue_def (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ) (s : JointState X Y)
    (P : Finpartition (univ : Finset N)) : M.cutoffJointValue V π H h s P =
      M.cutoffValue V π H h (restrictState univ s) P := by rfl
local notation "cSV" => cutoffStepsVal
theorem cutoffStepsVal_eq_expect_cutoffTrajPMF (V : ℝ) {m g : Finset N}
    (π : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m) (h k : ℕ) (s : GroupState X Y m)
    (P P' : Finpartition m) : M.cutoffStepsVal V π hg h k s P P' = ∑ τ : CutoffTraj m X Y A k,
      (M.cutoffTrajPMF V π h k s P P' τ).toReal * ∑ u : Fin k, M.γ ^ (u : ℕ) *
        M.cutoffSubReward hg (τ.states u.castSucc) (evolvePartition V P τ.states u.castSucc)
          (τ.actions u) := by
  induction k generalizing h s P P' with | zero => simp | succ k ih =>
    rw [cutoffStepsVal_succ, cutoffTrajPMF, sum_bind_toReal_mul]; refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_bind_toReal_mul, add_mul_sum_pmf (M.cutoffStateTransition s P a)]; congr 1
    refine sum_congr rfl fun s' _ ↦ ?_
    let ν := M.cutoffTrajPMF V π (h + 1) k s' (cNP V P s') (cNP V P' s')
    rw [sum_map_toReal_mul, ih (h + 1) s' _ _, add_mul_sum_pmf ν]; congr 1
    refine sum_congr rfl fun τ' _ ↦ ?_; by_cases hs : τ' ∈ ν.support
    · congr 1; rw [Fin.sum_univ_succ]; simp only [CutoffTraj.cons, Fin.val_zero, pow_zero, one_mul,
        Fin.castSucc_zero, Fin.cons_zero, evolvePartition_zero, mul_sum]; congr 1
      exact sum_congr rfl fun _ _ ↦ by rw [Fin.val_succ, pow_succ', mul_assoc, Fin.castSucc_succ,
        Fin.cons_succ, Fin.cons_succ, evolvePartition_cons_succ,
        (M.isLocalMovement_of_mem_support_cutoffTrajPMF hs).1]
    · dsimp only [ν] at hs ⊢; simp [not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 hs)]
lemma cutoffStepsVal_eq_sum_coarse (V : ℝ) {m : Finset N} (μ : GeneralCutoffHorizon m X Y A)
    (h k : ℕ) (s : GroupState X Y m) {P Q : Finpartition m} (hPQ : P ≤ Q) (P' : Finpartition m) :
    M.cutoffStepsVal V μ (Subset.refl m) h k s P P' =
      ∑ q ∈ Q.parts.attach, M.cutoffStepsVal V μ (Q.subset q.2) h k s P P' := by
  induction k generalizing h s P P' with | zero => simp | succ k ih =>
    rw [cutoffStepsVal_succ]; simp_rw [cutoffStepsVal_succ]; rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_; rw [← mul_sum]; congr 1
    have hrew : M.cutoffSubReward le_rfl s P a = ∑ q ∈ Q.parts.attach,
        M.cutoffSubReward (Q.subset q.2) s P a := (M.cutoffReward_eq_sum_parts s P a).trans
      (sum_attach_parts_eq_sum_restrict hPQ fun p hp ↦ M.subgroupReward p (rGS hp s) (rGA hp a))
    rw [hrew, sum_add_distrib, ← mul_sum]; congr 2; rw [sum_comm]; exact sum_congr rfl fun s' _ ↦ by
      rw [← mul_sum, ih (h + 1) s' ((cutoffNextPartition_le_self V P s').trans hPQ) _]
theorem cutoffSubValue_splitPartition (V : ℝ) {m z : Finset N} (μ : GeneralCutoffHorizon m X Y A)
    (hz : z ⊆ m) (h h' : ℕ) (s : GroupState X Y m) {P : Finpartition m} (hP : P ≤ splitPartition hz)
    (P' : Finpartition m) : M.cutoffSubValue V μ (Subset.refl m) h h' s P P' =
      M.cutoffSubValue V μ hz h h' s P P' +
        M.cutoffSubValue V μ (sdiff_subset : m \ z ⊆ m) h h' s P P' := by
  simp only [cutoffSubValue]; split_ifs; swap; · ring
  suffices ∀ k h s {P : Finpartition m}, P ≤ splitPartition hz → ∀ P', cSV M V μ le_rfl h k s P P' =
      cSV M V μ hz h k s P P' + cSV M V μ sdiff_subset h k s P P' from this _ h s hP P'
  intro k; induction k with | zero => intros; simp | succ k ih =>
    intro h s P hP P'; simp only [cutoffStepsVal_succ, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_; rw [← mul_add, show M.cutoffSubReward le_rfl s P a = _ from
      M.cutoffReward_splitPartition hz s hP a]; congr 1
    simp_rw [fun s' ↦ ih (h + 1) s' ((cutoffNextPartition_le_self V P s').trans hP) _,
      mul_add, sum_add_distrib, mul_add]; ring
theorem cutoffStepsVal_proper_restrict (V : ℝ) (π : ProperCutoffHorizon N X Y A) {m p : Finset N}
    (hp : p ⊆ m) (h k : ℕ) (s : GroupState X Y m) {P : Finpartition m}
    (hp_closed : ∀ q ∈ P.parts, q ⊆ p ∨ Disjoint q p) :
    M.cutoffStepsVal V (π.toGeneral m) hp h k s P P = M.cutoffStepsVal V (π.toGeneral p)
      (Subset.refl p) h k (restrictGroupState hp s) (P.restrict hp) (P.restrict hp) := by
  induction k generalizing h s P with | zero => rfl | succ k ih =>
    rw [cutoffStepsVal_succ, cutoffStepsVal_succ, ProperCutoffHorizon.toGeneral_apply,
      ProperCutoffHorizon.toGeneral_apply, ProperCutoffStationary.act, ProperCutoffStationary.act,
      ← map_restrict_partProdPMF_of_closed hp hp_closed (rGA hp) (fun _ _ ↦ by simp)
        (fun q hq ↦ π h q (rGS (P.subset hq) s)) _ (fun _ _ _ ↦ by rw [restrictGroupState_trans]),
      sum_map_toReal_mul]; refine sum_congr rfl fun a _ ↦ congrArg _ ?_
    have hrew : M.cutoffSubReward hp s P a = M.cutoffSubReward le_rfl (rGS hp s) (P.restrict hp)
        (rGA hp a) := sum_attach_eq (congrArg Finpartition.parts (restrict_refl_eq _).symm)
      fun _ _ _ ↦ by rw [restrictGroupState_trans, restrictGroupAction_trans]
    rw [hrew]; congr 2; rw [cutoffStateTransition, cutoffStateTransition,
      ← map_restrict_partProdPMF_of_closed hp hp_closed (rGS hp) (fun _ _ ↦ by simp)
        (fun q hq ↦ M.subgroupTransition q (rGS (P.subset hq) s) (rGA (P.subset hq) a)) _
        (fun _ _ _ ↦ by rw [restrictGroupState_trans, restrictGroupAction_trans]),
      sum_map_toReal_mul]; exact sum_congr rfl fun s' _ ↦ congrArg _ (by
      rw [ih (h + 1) s' (part_closed_of_le hp (cutoffNextPartition_le_self V P s') hp_closed),
        cutoffNextPartition_restrict_of_closed V hp hp_closed s'])
local notation "cPR" => cutoffStepsVal_proper_restrict
/-- Blockwise decomposition (`main.tex:241`). -/
theorem cutoffValue_eq_sum_parts (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ)
    {m : Finset N} (s : GroupState X Y m) (P : Finpartition m) : M.cutoffValue V π H h s P =
      ∑ p ∈ P.parts.attach, M.cutoffValue V π H h (restrictGroupState (P.subset p.2) s) ⊤ := by
  simp only [cutoffValue, cutoffSubValue]; split_ifs; swap; · simp
  rw [M.cutoffStepsVal_eq_sum_coarse V (π.toGeneral m) h (H + 1 - h) s le_rfl P]
  exact sum_congr rfl fun p _ ↦ by rw [cPR M V π (P.subset p.2) h (H + 1 - h) s
    (part_closed_of_mem_parts p.2), restrict_self_mem_parts p.2]
/-- Proposition 5(1) (`appendix.tex:558`): state restriction invariance on `P`-closed `p ⊆ m`. -/
theorem cutoffGroupValue_congr_state (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ)
    {m p : Finset N} (hp : p ⊆ m) {s₁ s₂ : GroupState X Y m} {P : Finpartition m}
    (hp_closed : ∀ q ∈ P.parts, q ⊆ p ∨ Disjoint q p)
    (hs : restrictGroupState hp s₁ = restrictGroupState hp s₂) :
    M.cutoffGroupValue V π H h hp s₁ P = M.cutoffGroupValue V π H h hp s₂ P := by
  simp only [cutoffGroupValue, cutoffSubValue]; split_ifs; swap; · rfl
  rw [cPR M V π hp h _ s₁ hp_closed, cPR M V π hp h _ s₂ hp_closed, hs]
/-- Proposition 5(2) (`appendix.tex:559`): partition restriction invariance on closed `p ⊆ m`. -/
theorem cutoffGroupValue_congr_part (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ)
    {m p : Finset N} (hp : p ⊆ m) (s : GroupState X Y m) {P₁ P₂ : Finpartition m}
    (hp_closed₁ : ∀ q ∈ P₁.parts, q ⊆ p ∨ Disjoint q p)
    (hp_closed₂ : ∀ q ∈ P₂.parts, q ⊆ p ∨ Disjoint q p) (hP : P₁.restrict hp = P₂.restrict hp) :
    M.cutoffGroupValue V π H h hp s P₁ = M.cutoffGroupValue V π H h hp s P₂ := by
  simp only [cutoffGroupValue, cutoffSubValue]; split_ifs; swap; · rfl
  rw [cPR M V π hp h _ s hp_closed₁, cPR M V π hp h _ s hp_closed₂, hP]
/-- Proposition 5(3) (`appendix.tex:560`): ambient agent-subset restriction invariance. -/
theorem cutoffGroupValue_restrict_agents (V : ℝ) (π : ProperCutoffHorizon N X Y A) (H h : ℕ)
    {m m_small p : Finset N} (hsmall : m_small ⊆ m) (hp_small : p ⊆ m_small) (hp : p ⊆ m)
    (s : GroupState X Y m) {P : Finpartition m} (hp_closed : ∀ q ∈ P.parts, q ⊆ p ∨ Disjoint q p) :
    M.cutoffGroupValue V π H h hp s P =
      M.cutoffGroupValue V π H h hp_small (restrictGroupState hsmall s) (P.restrict hsmall) := by
  have hcl (r) (hr : r ∈ (P.restrict hsmall).parts) : r ⊆ p ∨ Disjoint r p := by
    rcases mem_image.1 (mem_erase.1 hr).2 with ⟨q, hq, rfl⟩
    exact (hp_closed q hq).imp (inter_subset_left.trans ·) (·.mono_left inter_subset_left)
  have hrr : (P.restrict hsmall).restrict hp_small = P.restrict hp := by
    ext q; simp only [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image]
    exact ⟨fun ⟨hq, _, ⟨_, r, hr, h₁⟩, h₂⟩ ↦ ⟨hq, r, hr,
        by rw [← h₂, ← h₁, inter_assoc, inter_eq_right.2 hp_small]⟩, fun ⟨hq, r, hr, h⟩ ↦
      ⟨hq, r ∩ m_small, ⟨nonempty_iff_ne_empty.1 ((nonempty_iff_ne_empty.2 hq).mono
        (h ▸ inter_subset_inter le_rfl hp_small)), r, hr, rfl⟩,
        by rw [← h, inter_assoc, inter_eq_right.2 hp_small]⟩⟩
  simp only [cutoffGroupValue, cutoffSubValue]; split_ifs; swap; · rfl
  rw [cPR M V π hp h _ s hp_closed, cPR M V π hp_small h _ _ hcl, restrictGroupState_trans, hrr]
/-- Consistent Performance Policy (`appendix.tex:429-436`). -/
def IsConsistentPerformancePolicy (V : ℝ) (H : ℕ) (π : ProperCutoffHorizon N X Y A) : Prop :=
  ∃ π_last : ProperCutoffStationary N X Y A,
    let π' : ProperCutoffHorizon N X Y A := Function.update π (H + 1) π_last
    ∀ (m : Finset N) (s : GroupState X Y m) (P P' : Finpartition m),
      P ≤ groupDistPartition V m s → P' ≤ P →
        (∀ h ∈ ({0, 1} : Set ℕ), ∀ p (hp : p ∈ P.parts), M.cutoffMismatchGroupValue V π H h
          (P.subset hp) s P P' ≤ M.cutoffGroupValue V π H h (P.subset hp) s P) ∧
        (∀ h ∈ ({0, 1} : Set ℕ), ∀ p' (hp' : p' ∈ P'.parts), M.cutoffMismatchGroupValue V π H h
          (P'.subset hp') s P' P ≤ M.cutoffGroupValue V π H h (P'.subset hp') s P') ∧
        (∀ p (hp : p ∈ P.parts), M.cutoffGroupValue V π' (H + 1) 1 (P.subset hp) s P ≤
          M.cutoffGroupValue V π H 0 (P.subset hp) s P) ∧
        (∀ p (hp : p ∈ P.parts), M.cutoffContractedGroupValue V π H (P.subset hp) s P ≤
          M.cutoffGroupValue V π H 1 (P.subset hp) s P)
lemma isConsistentPerformancePolicy_iff {V : ℝ} {H : ℕ} {π : ProperCutoffHorizon N X Y A} :
    M.IsConsistentPerformancePolicy V H π ↔
      ∃ π_last : ProperCutoffStationary N X Y A,
        let π' : ProperCutoffHorizon N X Y A := Function.update π (H + 1) π_last
        ∀ (m : Finset N) (s : GroupState X Y m) (P P' : Finpartition m),
          P ≤ groupDistPartition V m s → P' ≤ P →
            (∀ h ∈ ({0, 1} : Set ℕ), ∀ p (hp : p ∈ P.parts), M.cutoffMismatchGroupValue V π H h
              (P.subset hp) s P P' ≤ M.cutoffGroupValue V π H h (P.subset hp) s P) ∧
            (∀ h ∈ ({0, 1} : Set ℕ), ∀ p' (hp' : p' ∈ P'.parts), M.cutoffMismatchGroupValue V π H h
              (P'.subset hp') s P' P ≤ M.cutoffGroupValue V π H h (P'.subset hp') s P') ∧
            (∀ p (hp : p ∈ P.parts), M.cutoffGroupValue V π' (H + 1) 1 (P.subset hp) s P ≤
              M.cutoffGroupValue V π H 0 (P.subset hp) s P) ∧
            (∀ p (hp : p ∈ P.parts), M.cutoffContractedGroupValue V π H (P.subset hp) s P ≤
              M.cutoffGroupValue V π H 1 (P.subset hp) s P) := Iff.rfl
end CutoffValues
local notation "cSV" => cutoffStepsVal
local notation "cGV" => cutoffGroupValue
local notation "cPR" => cutoffStepsVal_proper_restrict
section BellmanOptimal
variable [Fintype X] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  (M : GeneralizedLIMDP N X Y A)
/-- Backward Bellman optimal `k`-step Cutoff value $V^*(s_p, \{p\})$ (`main.tex:246-247`). -/
def optCutoffStepsGroupVal (V : ℝ) : ℕ → ∀ p : Finset N, GroupState X Y p → ℝ
  | 0, _, _ => 0
  | k + 1, p, s_p => univ.sup' univ_nonempty fun a_p : GroupAction A p ↦
      M.subgroupReward p s_p a_p + M.γ * ∑ s'_p : GroupState X Y p,
        (M.subgroupTransition p s_p a_p s'_p).toReal *
          ∑ z ∈ (groupDistPartition V p s'_p).parts.attach, optCutoffStepsGroupVal V k z.1
            (restrictGroupState ((groupDistPartition V p s'_p).subset z.2) s'_p)
@[simp] lemma optCutoffStepsGroupVal_zero (V : ℝ) (p : Finset N) (s_p : GroupState X Y p) :
    M.optCutoffStepsGroupVal V 0 p s_p = 0 := by rfl
lemma optCutoffStepsGroupVal_succ (V : ℝ) (k : ℕ) (p : Finset N) (s_p : GroupState X Y p) :
    M.optCutoffStepsGroupVal V (k + 1) p s_p = univ.sup' univ_nonempty fun a_p : GroupAction A p ↦
      M.subgroupReward p s_p a_p + M.γ * ∑ s'_p : GroupState X Y p,
        (M.subgroupTransition p s_p a_p s'_p).toReal *
          ∑ z ∈ (groupDistPartition V p s'_p).parts.attach, M.optCutoffStepsGroupVal V k z.1
            (restrictGroupState ((groupDistPartition V p s'_p).subset z.2) s'_p) := by rfl
private def optQVal (V : ℝ) (k : ℕ) (p : Finset N) (s_p : GroupState X Y p)
    (a_p : GroupAction A p) : ℝ := M.subgroupReward p s_p a_p + M.γ * ∑ s' : GroupState X Y p,
  (M.subgroupTransition p s_p a_p s').toReal * ∑ z ∈ (gDP V p s').parts.attach,
    M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p s').subset z.2) s')
private lemma optQVal_le (V : ℝ) (k : ℕ) (p : Finset N) (s_p : GroupState X Y p)
    (a_p : GroupAction A p) : M.optQVal V k p s_p a_p ≤ M.optCutoffStepsGroupVal V (k + 1) p s_p :=
  by rw [optCutoffStepsGroupVal]; exact le_sup' (M.optQVal V k p s_p) (mem_univ a_p)
/-- Finite-horizon Bellman optimal proper Cutoff policy $\pi^{\xi, \eta}_{\mathrm{comp}}$. -/
def optCutoffPolicy (V : ℝ) (H : ℕ) : ProperCutoffHorizon N X Y A :=
  fun t p s_p ↦ PMF.pure (exists_mem_eq_sup' univ_nonempty (M.optQVal V (H - t) p s_p)).choose
/-- Action chosen by `optCutoffPolicy` at step `t` on `(p, s_p)`. -/
def optCutoffDetAction (V : ℝ) (H t : ℕ) (p : Finset N) (s_p : GroupState X Y p) :
    GroupAction A p :=
  (exists_mem_eq_sup' univ_nonempty (M.optQVal V (H - t) p s_p)).choose
lemma optCutoffPolicy_apply (V : ℝ) (H t : ℕ) (p : Finset N) (s_p : GroupState X Y p) :
    M.optCutoffPolicy V H t p s_p = PMF.pure (M.optCutoffDetAction V H t p s_p) := by rfl
lemma bellman_optCutoffDetAction (V : ℝ) (H t : ℕ) (p : Finset N) (s_p : GroupState X Y p) :
    M.subgroupReward p s_p (M.optCutoffDetAction V H t p s_p) +
      M.γ * ∑ s'_p : GroupState X Y p,
        (M.subgroupTransition p s_p (M.optCutoffDetAction V H t p s_p) s'_p).toReal *
          ∑ z ∈ (groupDistPartition V p s'_p).parts.attach, M.optCutoffStepsGroupVal V (H - t) z.1
            (restrictGroupState ((groupDistPartition V p s'_p).subset z.2) s'_p) =
      M.optCutoffStepsGroupVal V (H - t + 1) p s_p := by
  rw [optCutoffStepsGroupVal_succ]
  exact (exists_mem_eq_sup' univ_nonempty (M.optQVal V (H - t) p s_p)).choose_spec.2.symm
theorem cutoffGroupValue_le_opt (V : ℝ) {m p : Finset N} (μ : GeneralCutoffHorizon m X Y A)
    {hp : p ⊆ m} {P : Finpartition m} (hp_closed : ∀ q ∈ P.parts, q ⊆ p ∨ Disjoint q p)
    (P' : Finpartition m) (h k : ℕ) (s : GroupState X Y m) : M.cutoffStepsVal V μ hp h k s P P' ≤
      ∑ q ∈ (P.restrict hp).parts.attach, M.optCutoffStepsGroupVal V k q.1
        (restrictGroupState (((P.restrict hp).subset q.2).trans hp) s) := by
  induction k generalizing h s P P' with | zero => simp [optCutoffStepsGroupVal] | succ k ih =>
    let Q := P.restrict hp; let opt := M.optCutoffStepsGroupVal V k; rw [cutoffStepsVal_succ]
    refine (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
      (by rw [← sum_mul, PMF.sum_toReal_eq_one, one_mul])
    refine le_trans ?_ (sum_le_sum fun q _ ↦ M.optQVal_le V k q.1 _ (rGA ((Q.subset q.2).trans hp)
      a)); simp only [optQVal, sum_add_distrib, ← mul_sum]; rw [← cutoffSubReward]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ((sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (ih (part_closed_of_le hp (cutoffNextPartition_le_self V P s')
        hp_closed) (cNP V P' s') (h + 1) s') ENNReal.toReal_nonneg).trans_eq ?_) M.γ_nonneg) _
    have hsum (s' : GroupState X Y m) : ∑ z ∈ ((cNP V P s').restrict hp).parts.attach,
        opt z.1 (rGS ((((cNP V P s').restrict hp).subset z.2).trans hp) s') =
        ∑ q ∈ Q.parts.attach, ∑ z ∈ (gDP V q.1 (rGS ((Q.subset q.2).trans hp) s')).parts.attach,
          opt z.1 (rGS ((((gDP V q.1 _).subset z.2).trans (Q.subset q.2)).trans hp) s') := by
      refine (sum_attach_eq (congrArg Finpartition.parts
        (cutoffNextPartition_restrict_of_closed V hp hp_closed s')) fun _ _ _ ↦ rfl).trans
        ((sum_attach_parts_eq_sum_restrict (cutoffNextPartition_le_self V Q (rGS hp s')) fun z hz ↦
          opt z (rGS (hz.trans hp) s')).trans (sum_congr rfl fun q _ ↦ sum_attach_eq (congrArg
            Finpartition.parts (by rw [cutoffNextPartition_restrict_of_closed V (Q.subset q.2)
              (part_closed_of_mem_parts q.2), restrict_self_mem_parts q.2, cutoffNextPartition_top,
              restrictGroupState_trans])) fun _ _ _ ↦ rfl))
    dsimp only [opt] at hsum; simp_rw [hsum]; rw [sum_congr rfl fun _ _ ↦ mul_sum _ _ _, sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_; have hqP := ((mem_parts_restrict_iff_of_closed hp
      hp_closed).1 q.2).1
    have hmarg := (funext fun θ ↦ funext fun i ↦ by simp :
      (fun (θ : GroupState X Y m) (i : q.1) ↦ θ ⟨i.1, P.subset hqP i.2⟩) = rGS (P.subset hqP)) ▸
      map_restrict_partProdPMF P (Θ := fun i ↦ X × Y i)
        (fun r hr ↦ M.subgroupTransition r (rGS (P.subset hr) s) (rGA (P.subset hr) a)) hqP
    rw [← cutoffStateTransition] at hmarg; rw [← hmarg, sum_map_toReal_mul]; exact sum_congr rfl
      fun _ _ ↦ congrArg _ (sum_congr rfl fun _ _ ↦ by rw [restrictGroupState_trans])
private lemma optCutoffStepsGroupVal_top (V : ℝ) {H h k : ℕ} (hk : k = 0 ∨ h + k = H + 1)
    (p : Finset N) (s_p : GroupState X Y p) : cSV M V ((M.optCutoffPolicy V H).toGeneral p)
      le_rfl h k s_p ⊤ ⊤ = M.optCutoffStepsGroupVal V k p s_p := by
  induction k generalizing h p s_p with | zero => simp [optCutoffStepsGroupVal] | succ k ih =>
    have hhk := hk.resolve_left (Nat.succ_ne_zero k)
    let ao := (exists_mem_eq_sup' univ_nonempty (M.optQVal V k p s_p)).choose
    have hact : (M.optCutoffPolicy V H).toGeneral p h s_p ⊤ = PMF.pure ao :=
      partProdPMF_top _ _ fun _ ↦ by simp [optCutoffPolicy, (by omega : H - h = k), ao]
    rw [cutoffStepsVal_succ, hact, Fintype.sum_eq_single ao fun _ h ↦ by simp [PMF.pure_apply, h]]
    simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, cutoffStateTransition_top,
      cutoffNextPartition_top]
    rw [show M.cutoffSubReward le_rfl s_p ⊤ ao = M.subgroupReward p s_p ao from
      M.cutoffReward_top s_p ao, show M.optCutoffStepsGroupVal V (k + 1) p s_p =
      M.optQVal V k p s_p ao by rw [optCutoffStepsGroupVal]; exact
        (exists_mem_eq_sup' univ_nonempty _).choose_spec.2, optQVal]
    congr 2; refine sum_congr rfl fun s'_p _ ↦ congrArg _ ?_
    rw [M.cutoffStepsVal_eq_sum_coarse V _ (h + 1) k s'_p le_rfl (gDP V p s'_p)]
    exact sum_congr rfl fun z _ ↦ by rw [cPR M V _ ((gDP V p s'_p).subset z.2) (h + 1) k s'_p
      (part_closed_of_mem_parts z.2), restrict_self_mem_parts z.2, ih (Or.inr (by omega)) z.1]
lemma cutoffGroupValue_le_opt_of_mem_parts (V : ℝ) {m p : Finset N}
    (μ : GeneralCutoffHorizon m X Y A) {P : Finpartition m} (hp : p ∈ P.parts) (P' : Finpartition m)
    (h k : ℕ) (s : GroupState X Y m) : M.cutoffStepsVal V μ (P.subset hp) h k s P P' ≤
      M.optCutoffStepsGroupVal V k p (restrictGroupState (P.subset hp) s) := by
  refine (M.cutoffGroupValue_le_opt V μ (part_closed_of_mem_parts hp) P' h k s).trans_eq ?_
  have hpr := (mem_parts_restrict_iff_of_closed (P.subset hp) (part_closed_of_mem_parts hp)).2
    ⟨hp, le_rfl⟩
  exact sum_attach_singleton hpr (Subset.antisymm
    (restrict_self_mem_parts hp ▸ Finpartition.parts_top_subset p) (singleton_subset_iff.2 hpr)) _
lemma cutoffGroupValue_optCutoffPolicy_of_mem_parts (V : ℝ) {H h : ℕ} (hh : h ≤ H)
    {m p : Finset N} (s : GroupState X Y m) {P : Finpartition m} (hp : p ∈ P.parts) :
    M.cutoffGroupValue V (M.optCutoffPolicy V H) H h (P.subset hp) s P =
      M.optCutoffStepsGroupVal V (H + 1 - h) p (restrictGroupState (P.subset hp) s) := by
  simp only [cutoffGroupValue, cutoffSubValue, hh, ↓reduceIte]; rw [cPR M V _ (P.subset hp) h _ s
    (part_closed_of_mem_parts hp), restrict_self_mem_parts hp]
  exact M.optCutoffStepsGroupVal_top V (Or.inr (by omega)) p _
/-- `optCutoffPolicy` is a `ConsistentPerformancePolicy` (`appendix.tex:438`). -/
theorem isConsistentPerformancePolicy_optCutoffPolicy (V : ℝ) (H : ℕ) :
    M.IsConsistentPerformancePolicy V H (M.optCutoffPolicy V H) := by
  let opt := M.optCutoffPolicy V H
  have hmis {m} (s : GroupState X Y m) (Q R : Finpartition m) (h : ℕ) (_ : h ∈ ({0, 1} : Set ℕ))
      (q : Finset N) (hq : q ∈ Q.parts) : M.cutoffMismatchGroupValue V opt H h (Q.subset hq) s Q R ≤
        cGV M V opt H h (Q.subset hq) s Q := by
    by_cases hh : h ≤ H
    · rw [M.cutoffGroupValue_optCutoffPolicy_of_mem_parts V hh s hq]
      simpa [cutoffMismatchGroupValue, cutoffSubValue, hh] using
        M.cutoffGroupValue_le_opt_of_mem_parts V _ hq R h (H + 1 - h) s
    · simp [cutoffMismatchGroupValue, cutoffGroupValue, cutoffSubValue, hh]
  refine ⟨opt H, fun m s P P' _ _ ↦ ⟨hmis s P P', hmis s P' P, fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · rw [M.cutoffGroupValue_optCutoffPolicy_of_mem_parts V (Nat.zero_le H) s hp]
    simpa [cutoffGroupValue, cutoffSubValue] using
      M.cutoffGroupValue_le_opt_of_mem_parts V _ hp P 1 (H + 1) s
  · rcases H with _ | H; · simp [cutoffContractedGroupValue, cutoffGroupValue, cutoffSubValue]
    simpa [M.cutoffGroupValue_optCutoffPolicy_of_mem_parts V (Nat.succ_pos H) s hp,
      cutoffContractedGroupValue] using M.cutoffGroupValue_le_opt_of_mem_parts V _ hp P 0 _ s
end BellmanOptimal
end GeneralizedLIMDP
namespace StandardLIMDP
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}
/-- In a `StandardLIMDP`, `cutoffStateTransition` equals `subgroupTransition` (`main.tex:221`). -/
theorem cutoffStateTransition_eq_subgroupTransition [Finite X] [∀ i, Finite (Y i)]
    (S : StandardLIMDP N X Y A) {m : Finset N} (s : GroupState X Y m) (P : Finpartition m)
    (a : GroupAction A m) : S.toGeneralizedLIMDP.cutoffStateTransition s P a =
      S.toGeneralizedLIMDP.subgroupTransition m s a := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : ∀ i, Fintype (Y i) := fun _ ↦ Fintype.ofFinite _
  ext s'; rw [GeneralizedLIMDP.cutoffStateTransition, partProdPMF_apply,
    S.subgroupTransition_eq_prodPMF, ProbabilityTheory.prodPMF_apply]
  let f (i : N) : ℝ≥0∞ :=
    if hi : i ∈ m then S.indepKernel i (s ⟨i, hi⟩) (a ⟨i, hi⟩) (s' ⟨i, hi⟩) else 1
  have hR : (∏ i : m, S.indepKernel i.1 (s i) (a i) (s' i)) = ∏ i ∈ m, f i := by
    rw [← prod_coe_sort m]; exact prod_congr rfl fun i _ ↦ by simp [f, i.2]
  have hL : (∏ p ∈ P.parts.attach, S.toGeneralizedLIMDP.subgroupTransition p.1
      (rGS (P.subset p.2) s) (rGA (P.subset p.2) a) (fun i ↦ s' ⟨i.1, P.subset p.2 i.2⟩)) =
      ∏ p ∈ P.parts, ∏ i ∈ p, f i := by
    rw [← prod_attach (s := P.parts) (f := fun p ↦ ∏ i ∈ p, f i)]; refine prod_congr rfl fun p _ ↦
      by rw [S.subgroupTransition_eq_prodPMF, ProbabilityTheory.prodPMF_apply, ← prod_coe_sort p.1]
         exact prod_congr rfl fun i _ ↦ by simp [f, P.subset p.2 i.2]
  rw [hL, hR]; conv_rhs => rw [← P.biUnion_parts]
  exact (prod_biUnion P.disjoint).symm
end StandardLIMDP
end Papers.arxiv_2506_04215
