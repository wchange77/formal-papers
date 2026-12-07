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

public import Papers.arxiv_2506_04215.Scalability
public import Papers.arxiv_2506_04215.StandardLemmas
public import Papers.arxiv_2506_04215.SimpleMemory

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples for Corollary 7 (`arXiv:2506.04215v1`)

Concrete deterministic finite `StandardLIMDP` counterexamples on `ChebyshevGrid` satisfying every
standing and local assumption of `arXiv:2506.04215v1` (`S.R < V_exec`) for
`## Formalization Notes` Item 2:
- `exists_cor7_tildeRPart_counterexample`: refutes Corollary 7 (`appendix.tex:619`) with the
  literal intra-partition reward bound `\tilde r_{\mathcal P_z}` (`tildeRPart (splitPartition hz)`).
- `exists_cor7_tildeRCompl_counterexample`: refutes Corollary 7 (`appendix.tex:704`) with the
  cross-partition reward bound `\tilde r_{\mathcal P_z}^c` (`tildeRCompl (splitPartition hz)`).

## Main declarations

- `Papers.arxiv_2506_04215.exists_cor7_tildeRPart_counterexample`
- `Papers.arxiv_2506_04215.exists_cor7_tildeRCompl_counterexample`

## Source correspondence

- `appendix.tex:615-620, 704`: Corollary 7.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_04215
open Finset ProbabilityTheory

local notation:max s:max "°" => StandardLIMDP.toGeneralizedLIMDP s
local notation "FP" => Finpartition
local notation "GS" => GroupState
local notation "GA" => GroupAction
local notation "gDP" => groupDistPartition
local notation "sP" => splitPartition
local notation "vB" => visBuffer
local notation "cNP" => cutoffNextPartition
local notation "cSV" => GeneralizedLIMDP.cutoffStepsVal
local notation "cGV" => GeneralizedLIMDP.cutoffGroupValue
local notation "cMGV" => GeneralizedLIMDP.cutoffMismatchGroupValue
local notation "rGS" => restrictGroupState
local notation "rGA" => restrictGroupAction

local instance instNonemptyChebyshevGridCor7 {L : ℕ} [NeZero L] : Nonempty (ChebyshevGrid L) :=
  ⟨⟨0, 0⟩⟩

/-! ### Shared Grid, Partition, and Bellman Helpers -/

section Helpers

private def pt {L : ℕ} (x y : ℕ) (hx : x < L := by omega)
    (hy : y < L := by omega) : ChebyshevGrid L :=
  ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

private lemma dist_pt {L : ℕ} {x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : x₁ < L) (hy₁ : y₁ < L) (hx₂ : x₂ < L) (hy₂ : y₂ < L) :
    dist (pt x₁ y₁ hx₁ hy₁) (pt x₂ y₂ hx₂ hy₂) =
      max |(x₁ : ℝ) - x₂| |(y₁ : ℝ) - y₂| := by
  rw [dist_chebyshevGrid_eq]; rfl

private lemma pmf_eq_pure_iffC {α : Type*} {ν : PMF α} {x : α} : ν = PMF.pure x ↔ ν x = 1 := by
  refine ⟨by rintro rfl; exact PMF.pure_apply_self x, fun hx ↦ ?_⟩
  classical
  ext y; by_cases hy : y = x
  · subst hy; rw [hx, PMF.pure_apply_self]
  · have hle : ∑ z ∈ ({x, y} : Finset α), ν z ≤ ∑' z, ν z := sum_le_tsum {x, y}
    rw [PMF.pure_apply_of_ne _ _ hy]
    rw [Finset.sum_pair (Ne.symm hy), hx, ν.tsum_coe] at hle
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (by simpa))

private lemma pairRewardMax_le_of_boundC {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) (i j : N) {B : ℝ}
    (hB : ∀ s_i a_i s_j a_j, |M.pairReward i j s_i a_i s_j a_j| ≤ B) :
    M.pairRewardMax i j ≤ B := by
  rw [M.pairRewardMax_def]
  exact Finset.sup'_le Finset.univ_nonempty
    (fun q : (X × Y i) × A i × (X × Y j) × A j ↦ |M.pairReward i j q.1 q.2.1 q.2.2.1 q.2.2.2|)
    fun q _ ↦ hB q.1 q.2.1 q.2.2.1 q.2.2.2

private lemma subgroupTransition_det_stdC {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Finite X] {Y A : N → Type*} [∀ i, Finite (Y i)]
    (S : StandardLIMDP N X Y A) {p : Finset N} {s_p : GS X Y p} {a_p : GA A p}
    {s'_p : GS X Y p} (h : ∀ i : p, S.indepKernel i.1 (s_p i) (a_p i) = PMF.pure (s'_p i)) :
    S.toGeneralizedLIMDP.subgroupTransition p s_p a_p = PMF.pure s'_p := by
  let : Fintype X := Fintype.ofFinite X
  let : ∀ i, Fintype (Y i) := fun i ↦ Fintype.ofFinite (Y i)
  rw [S.subgroupTransition_eq_prodPMF]
  refine pmf_eq_pure_iffC.2 ?_
  rw [prodPMF_apply]
  exact Finset.prod_eq_one fun i _ ↦ by rw [h i, PMF.pure_apply_self]

private lemma optCutoffStepsGroupVal_det_constC {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) (V : ℝ) (k : ℕ) (p : Finset N) (s_p s'_p : GS X Y p)
    {r₀ : ℝ} (hrew : ∀ a_p, M.subgroupReward p s_p a_p = r₀)
    (htr : ∀ a_p, M.subgroupTransition p s_p a_p = PMF.pure s'_p) :
    M.optCutoffStepsGroupVal V (k + 1) p s_p =
      r₀ + M.γ * ∑ z ∈ (gDP V p s'_p).parts.attach,
        M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p s'_p).subset z.2) s'_p) := by
  classical
  rw [M.optCutoffStepsGroupVal_succ]
  have hconst : ∀ a_p : GA A p,
      M.subgroupReward p s_p a_p + M.γ * ∑ u : GS X Y p,
        (M.subgroupTransition p s_p a_p u).toReal *
          ∑ z ∈ (gDP V p u).parts.attach,
            M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p u).subset z.2) u) =
      r₀ + M.γ * ∑ z ∈ (gDP V p s'_p).parts.attach,
        M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p s'_p).subset z.2) s'_p) := by
    intro a_p; rw [hrew a_p, htr a_p]
    rw [Fintype.sum_eq_single s'_p fun u hu ↦ by rw [PMF.pure_apply_of_ne _ _ hu]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  refine le_antisymm (Finset.sup'_le univ_nonempty _ fun a _ ↦ (hconst a).le) ?_
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (GA A p))
  exact (hconst a₀).symm.le.trans (Finset.le_sup' (fun a_p : GA A p ↦
    M.subgroupReward p s_p a_p + M.γ * ∑ u : GS X Y p,
      (M.subgroupTransition p s_p a_p u).toReal *
        ∑ z ∈ (gDP V p u).parts.attach,
          M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p u).subset z.2) u))
    (mem_univ a₀))

private lemma optCutoffStepsGroupVal_ge_of_detC {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) (V : ℝ) (k : ℕ) (p : Finset N) (s_p s'_p : GS X Y p)
    (a_p : GA A p) (htr : M.subgroupTransition p s_p a_p = PMF.pure s'_p) :
    M.subgroupReward p s_p a_p + M.γ * ∑ z ∈ (gDP V p s'_p).parts.attach,
        M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p s'_p).subset z.2) s'_p) ≤
      M.optCutoffStepsGroupVal V (k + 1) p s_p := by
  classical
  rw [M.optCutoffStepsGroupVal_succ]
  refine le_trans ?_ (Finset.le_sup' _ (mem_univ a_p))
  rw [htr, Fintype.sum_eq_single s'_p fun u hu ↦ by rw [PMF.pure_apply_of_ne _ _ hu]; simp,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

private lemma sum_attach_topC {N : Type*} [DecidableEq N] {X : Type*} {Y : N → Type*}
    {p : Finset N} (hp : p.Nonempty) {s : GS X Y p} (f : ∀ q : Finset N, GS X Y q → ℝ) :
    ∑ z ∈ (⊤ : Finpartition p).parts.attach,
      f z.1 (rGS ((⊤ : Finpartition p).subset z.2) s) = f p (rGS Subset.rfl s) := by
  obtain ⟨q, hq⟩ := (⊤ : Finpartition p).parts_nonempty hp.ne_empty
  have hqp : q = p := mem_singleton.1 (Finpartition.parts_top_subset p hq)
  subst q
  have hparts : (⊤ : Finpartition p).parts = {p} :=
    Subset.antisymm (Finpartition.parts_top_subset p) (singleton_subset_iff.2 hq)
  rw [Finset.sum_eq_single ⟨p, hq⟩
    (fun z _ hz ↦ (hz (Subtype.ext (mem_singleton.1 (hparts ▸ z.2)))).elim)
    (fun h ↦ (h (mem_attach _ _)).elim)]

private lemma partProdPMF_topC {N : Type*} [DecidableEq N] {m : Finset N} (hm : m.Nonempty)
    {Θ : N → Type*} [∀ i, Finite (Θ i)]
    (μ : ∀ q ∈ (⊤ : Finpartition m).parts, PMF (∀ i : q, Θ i.1))
    (ν : PMF (∀ i : m, Θ i.1))
    (hν : ∀ hm' : m ∈ (⊤ : Finpartition m).parts, μ m hm' = ν) :
    partProdPMF (⊤ : Finpartition m) μ = ν := by
  obtain ⟨p, hp⟩ := (⊤ : Finpartition m).parts_nonempty hm.ne_empty
  have hpm : p = m := mem_singleton.1 (Finpartition.parts_top_subset m hp)
  subst p
  have h := map_restrict_partProdPMF (⊤ : Finpartition m) μ hp
  change (partProdPMF (⊤ : Finpartition m) μ).map id = _ at h
  rwa [PMF.map_id, hν hp] at h

private lemma singleton_parts_eqC {N : Type*} [DecidableEq N] {X : Type*} [PseudoMetricSpace X]
    {Y : N → Type*} (V : ℝ) (i : N) (s : GS X Y {i}) :
    (gDP V {i} s).parts = {{i}} := by
  obtain ⟨q, hq⟩ := (gDP V {i} s).parts_nonempty (singleton_ne_empty i)
  obtain ⟨x, hxq⟩ := (gDP V {i} s).nonempty_of_mem_parts hq
  have hxi : x = i := mem_singleton.1 ((gDP V {i} s).subset hq hxq)
  subst x
  have hq_eq : q = {i} :=
    Subset.antisymm ((gDP V {i} s).subset hq) (singleton_subset_iff.2 hxq)
  subst q
  refine Subset.antisymm (fun r hr ↦ mem_singleton.2 ?_) (singleton_subset_iff.2 hq)
  obtain ⟨y, hyr⟩ := (gDP V {i} s).nonempty_of_mem_parts hr
  have hyi : y = i := mem_singleton.1 ((gDP V {i} s).subset hr hyr)
  subst y
  exact Subset.antisymm ((gDP V {i} s).subset hr) (singleton_subset_iff.2 hyr)

private lemma sum_attach_singleton_gDPC {N : Type*} [DecidableEq N] {X : Type*}
    [PseudoMetricSpace X] {Y : N → Type*} (V : ℝ) (i : N) (s : GS X Y {i})
    (f : ∀ q : Finset N, q ⊆ {i} → ℝ) :
    ∑ z ∈ (gDP V {i} s).parts.attach, f z.1 ((gDP V {i} s).subset z.2) =
      f {i} Subset.rfl := by
  have hparts := singleton_parts_eqC V i s
  have hmem : ({i} : Finset N) ∈ (gDP V {i} s).parts := by rw [hparts]; exact mem_singleton_self _
  rw [Finset.sum_eq_single ⟨{i}, hmem⟩
    (fun z _ hz ↦ (hz (Subtype.ext (mem_singleton.1 (hparts ▸ z.2)))).elim)
    (fun h ↦ (h (mem_attach _ _)).elim)]

private lemma optCutoffStepsGroupVal_zero_of_invC {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) (V : ℝ) (Inv : ∀ p : Finset N, GS X Y p → Prop)
    (hrew : ∀ p s_p a_p, Inv p s_p → M.subgroupReward p s_p a_p = 0)
    (hstep : ∀ p s_p a_p s'_p, Inv p s_p → s'_p ∈ (M.subgroupTransition p s_p a_p).support →
      ∀ (z : Finset N) (hz : z ∈ (gDP V p s'_p).parts),
        Inv z (rGS ((gDP V p s'_p).subset hz) s'_p)) :
    ∀ k p s_p, Inv p s_p → M.optCutoffStepsGroupVal V k p s_p = 0
  | 0, _, _, _ => M.optCutoffStepsGroupVal_zero V _ _
  | k + 1, p, s_p, hp => by
    rw [M.optCutoffStepsGroupVal_succ]
    have hconst : ∀ a_p : GA A p, M.subgroupReward p s_p a_p + M.γ * ∑ s'_p : GS X Y p,
        (M.subgroupTransition p s_p a_p s'_p).toReal * ∑ z ∈ (gDP V p s'_p).parts.attach,
          M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p s'_p).subset z.2) s'_p) = 0 := by
      intro a_p; rw [hrew p s_p a_p hp, zero_add]
      have hs : ∑ s'_p : GS X Y p, (M.subgroupTransition p s_p a_p s'_p).toReal *
          ∑ z ∈ (gDP V p s'_p).parts.attach,
            M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p s'_p).subset z.2) s'_p) = 0 := by
        refine Finset.sum_eq_zero fun s'_p _ ↦ ?_
        by_cases hmem : s'_p ∈ (M.subgroupTransition p s_p a_p).support
        · have hz0 : ∑ z ∈ (gDP V p s'_p).parts.attach,
              M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p s'_p).subset z.2) s'_p) = 0 :=
            Finset.sum_eq_zero fun z _ ↦ optCutoffStepsGroupVal_zero_of_invC M V Inv hrew hstep k
              z.1 _ (hstep p s_p a_p s'_p hp hmem z.1 z.2)
          rw [hz0, mul_zero]
        · have h0 : M.subgroupTransition p s_p a_p s'_p = 0 :=
            not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 hmem)
          simp [h0]
      rw [hs, mul_zero]
    refine le_antisymm (Finset.sup'_le univ_nonempty _ fun a_p _ ↦ (hconst a_p).le) ?_
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (GA A p))
    exact (hconst a₀).symm.le.trans (Finset.le_sup' (fun a_p : GA A p ↦
      M.subgroupReward p s_p a_p + M.γ * ∑ s'_p : GS X Y p,
        (M.subgroupTransition p s_p a_p s'_p).toReal * ∑ z ∈ (gDP V p s'_p).parts.attach,
          M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p s'_p).subset z.2) s'_p))
      (mem_univ a₀))

private lemma groupDistPartition_fin2_eq_botC {X : Type*} [PseudoMetricSpace X]
    {Y : Fin 2 → Type*} {V : ℝ} {p : Finset (Fin 2)} {s : GS X Y p}
    (h0 : (0 : Fin 2) ∈ p) (h1 : (1 : Fin 2) ∈ p)
    (hgt : V < stateDist (s ⟨0, h0⟩) (s ⟨1, h1⟩)) :
    gDP V p s = ⊥ := by
  refine le_antisymm (fun q hq ↦ ?_) bot_le
  obtain ⟨i, hiq⟩ := (gDP V p s).nonempty_of_mem_parts hq
  have hsingle : ∀ j ∈ q, j = i := by
    intro j hjq
    have hrel := ((same_part_groupDistPartition_iff hq hiq).1 hjq).2
    have heqv : ∀ {u v : Fin 2}, Relation.EqvGen (DistStepRel V s) u v → u = v := by
      intro u v huv; induction huv with
      | rel u v hstep =>
        obtain ⟨hu, hv, hd⟩ := distStepRel_iff.1 hstep
        fin_cases u <;> fin_cases v
        · rfl
        · exact absurd (lt_of_lt_of_le hgt hd) (lt_irrefl _)
        · rw [stateDist_comm] at hd; exact absurd (lt_of_lt_of_le hgt hd) (lt_irrefl _)
        · rfl
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (heqv hrel).symm
  exact ⟨{i}, (Finpartition.parts_bot p).symm ▸ Finset.mem_map.2
    ⟨i, (gDP V p s).subset hq hiq, rfl⟩, fun j hj ↦ mem_singleton.2 (hsingle j hj)⟩

private lemma groupDistPartition_fin3_eq_topC {X : Type*} [PseudoMetricSpace X]
    {Y : Fin 3 → Type*} {V : ℝ} {p : Finset (Fin 3)} {s : GS X Y p}
    (hp : p = univ) (h01 : stateDist (s ⟨0, hp ▸ mem_univ 0⟩) (s ⟨1, hp ▸ mem_univ 1⟩) ≤ V)
    (h12 : stateDist (s ⟨1, hp ▸ mem_univ 1⟩) (s ⟨2, hp ▸ mem_univ 2⟩) ≤ V) :
    gDP V p s = ⊤ := by
  subst hp
  refine le_antisymm le_top fun q hq ↦ ?_
  obtain rfl : q = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hq)
  obtain ⟨r, hr, h1r⟩ := (gDP V univ s).exists_mem (mem_univ (1 : Fin 3))
  have h0r : (0 : Fin 3) ∈ r :=
    same_part_of_stateDist_le hr h1r (mem_univ 0) ((stateDist_comm _ _).trans_le h01)
  have h2r : (2 : Fin 3) ∈ r := same_part_of_stateDist_le hr h1r (mem_univ 2) h12
  refine ⟨r, hr, fun j _ ↦ ?_⟩
  fin_cases j <;> assumption

private lemma bot_parts_mem_fin2C (i : Fin 2) :
    ({i} : Finset (Fin 2)) ∈ (⊥ : Finpartition (univ : Finset (Fin 2))).parts := by
  simp only [Finpartition.parts_bot, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨i, mem_univ i, rfl⟩

private lemma cutoffStepsVal_zero_of_invC {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] (S : StandardLIMDP N X Y A)
    (V : ℝ) {m g : Finset N} (μ : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m)
    (Inv : GS X Y m → FP m → Prop)
    (hrew : ∀ s P a, Inv s P → S°.cutoffSubReward hg s P a = 0)
    (hstep : ∀ s P a s', Inv s P → s' ∈ (S°.cutoffStateTransition s P a).support →
      Inv s' (cNP V P s')) :
    ∀ k h s P P', Inv s P → cSV S° V μ hg h k s P P' = 0
  | 0, _, _, _, _, _ => S°.cutoffStepsVal_zero V μ hg _ _ _ _
  | k + 1, h, s, P, P', hs => by
    rw [S°.cutoffStepsVal_succ]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hrew s P a hs, zero_add]
    have hcont : ∑ s' : GS X Y m, (S°.cutoffStateTransition s P a s').toReal *
        cSV S° V μ hg (h + 1) k s' (cNP V P s') (cNP V P' s') = 0 := by
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      by_cases hs' : s' ∈ (S°.cutoffStateTransition s P a).support
      · rw [cutoffStepsVal_zero_of_invC S V μ hg Inv hrew hstep k (h + 1) s' _ _
          (hstep s P a s' hs hs'), mul_zero]
      · have h0 : S°.cutoffStateTransition s P a s' = 0 :=
          not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 hs')
        simp [h0]
    rw [hcont, mul_zero, mul_zero]

end Helpers

/-! ### Corollary 7 (`appendix.tex:619`): `tildeRPart` Counterexample -/

section Cor7PartCounterexample

private def stepCor7Part (i : Fin 2) (st : ChebyshevGrid 7 × Fin 4) (a_i : Bool) :
    ChebyshevGrid 7 × Fin 4 :=
  if i = 0 then
    if st.1 = pt 0 0 ∧ st.2 = 0 then
      if a_i then (pt 1 0, 1) else (pt 0 0, 3)
    else if st.2 = 1 then
      if h : st.1.fst.1 < 5 then (⟨⟨st.1.fst.1 + 1, by omega⟩, st.1.snd⟩, 1) else st
    else st
  else st

private def limdpCor7Part :
    StandardLIMDP (Fin 2) (ChebyshevGrid 7) (fun _ ↦ Fin 4) (fun _ ↦ Bool) where
  R := 0
  R_nonneg := le_rfl
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward i j s_i a_i s_j _ :=
    if i = 0 ∧ j = 0 ∧ s_i.1 = s_j.1 ∧ s_i.1 = pt 0 0 ∧ s_i.2 = 0 ∧ a_i = true then 1
    else if i = 0 ∧ j = 1 ∧ s_i.1 = s_j.1 ∧ s_i.2 = 1 then -100
    else 0
  reward_local _ _ s_i _ s_j _ hd := by
    rw [stateDist_apply] at hd
    split_ifs with h1 h2
    · rw [h1.2.2.1, dist_self] at hd; exact (lt_irrefl 0 hd).elim
    · rw [h2.2.2.1, dist_self] at hd; exact (lt_irrefl 0 hd).elim
    · rfl
  indepKernel i s_i a_i := PMF.pure (stepCor7Part i s_i a_i)
  speed_limit i s_i a_i s'_i hd := by
    rw [PMF.pure_apply]; split_ifs with heq
    · subst heq; rw [stateDist_apply] at hd; refine (not_le_of_gt hd ?_).elim
      dsimp [stepCor7Part]
      split_ifs with hi hc ha hc1 hlt
      · rw [hc.1, dist_pt]; simp
      · rw [hc.1, dist_self]; exact zero_le_one
      · rw [dist_chebyshevGrid_eq]; push_cast; simp
      · rw [dist_self]; exact zero_le_one
      · rw [dist_self]; exact zero_le_one
      · rw [dist_self]; exact zero_le_one
    · rfl

private def cor7Part_s₀ : GS (ChebyshevGrid 7) (fun _ : Fin 2 ↦ Fin 4) univ :=
  fun i ↦ if i.1 = 0 then (pt 0 0, 0) else (pt 5 0, 0)

private lemma cor7Part_htr {p : Finset (Fin 2)} (s_p : GS (ChebyshevGrid 7) (fun _ ↦ Fin 4) p)
    (a_p : GA (fun _ ↦ Bool) p) :
    limdpCor7Part°.subgroupTransition p s_p a_p =
      PMF.pure (fun i : p ↦ stepCor7Part i.1 (s_p i) (a_p i)) :=
  subgroupTransition_det_stdC limdpCor7Part fun _ ↦ rfl

private lemma cor7Part_hz_opt :
    limdpCor7Part°.optCutoffStepsGroupVal 6 7 {0}
      (rGS (subset_univ ({0} : Finset (Fin 2))) cor7Part_s₀) = 1 := by
  let S := limdpCor7Part
  let M := S.toGeneralizedLIMDP
  let V_comp : ℝ := 6
  let z : Finset (Fin 2) := {0}
  have hz : z ⊆ univ := subset_univ z
  have hrew_eq_z : ∀ (u : GS (ChebyshevGrid 7) (fun _ ↦ Fin 4) z)
      (a_z : GA (fun _ ↦ Bool) z), M.subgroupReward z u a_z =
        if (u ⟨0, mem_singleton_self 0⟩).1 = pt 0 0 ∧ (u ⟨0, mem_singleton_self 0⟩).2 = 0 ∧
            a_z ⟨0, mem_singleton_self 0⟩ = true then 1 else 0 := by
    intro u a_z
    rw [S.subgroupReward_eq_sum_pairs]
    have hsumz : ∀ f : z → ℝ, (∑ i : z, f i) = f ⟨0, mem_singleton_self 0⟩ := fun f ↦
      Fintype.sum_eq_single ⟨0, mem_singleton_self 0⟩ fun x hx ↦
        (hx (Subtype.ext (mem_singleton.1 x.2))).elim
    rw [hsumz]; simp only [hsumz]
    dsimp [S, limdpCor7Part]; split_ifs <;> simp_all [z]
  have hz_ne0 : ∀ (u : GS (ChebyshevGrid 7) (fun _ ↦ Fin 4) z) (k : ℕ),
      (u ⟨0, mem_singleton_self 0⟩).2 ≠ 0 → M.optCutoffStepsGroupVal V_comp k z u = 0 := by
    intro u k hu
    refine optCutoffStepsGroupVal_zero_of_invC M V_comp
      (fun p s_p ↦ (1 : Fin 2) ∉ p ∧ ∀ h0 : (0 : Fin 2) ∈ p, (s_p ⟨0, h0⟩).2 ≠ 0)
      (fun p s_p a_p ⟨h1not, hp⟩ ↦ ?_)
      (fun p s_p a_p s'_p ⟨h1not, hp⟩ hs' q hq ↦ ?_) k z u ⟨by decide, fun _ ↦ hu⟩
    · rw [S.subgroupReward_eq_sum_pairs]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp [S, limdpCor7Part]; split_ifs with h1 h2
      · have h0p : (0 : Fin 2) ∈ p := h1.1 ▸ i.2
        have hi : i = ⟨0, h0p⟩ := Subtype.ext h1.1
        rw [hi] at h1; exact absurd h1.2.2.2.2.1 (hp h0p)
      · exact absurd (h2.2.1 ▸ j.2) h1not
      · rfl
    · rw [cor7Part_htr, PMF.support_pure, Set.mem_singleton_iff] at hs'; subst hs'
      refine ⟨fun h1q ↦ h1not ((gDP V_comp p _).subset hq h1q), fun h0q ↦ ?_⟩
      have h0p : (0 : Fin 2) ∈ p := (gDP V_comp p _).subset hq h0q
      have h0ne := hp h0p
      rw [restrictGroupState_apply]; dsimp [stepCor7Part]
      split_ifs <;> simp_all
  let mk0 (x : ℕ) (hx : x < 7) (y : Fin 4) : GS (ChebyshevGrid 7) (fun _ ↦ Fin 4) z :=
    fun _ ↦ (pt x 0 hx, y)
  have hge : 1 ≤ M.optCutoffStepsGroupVal V_comp 7 z (rGS hz cor7Part_s₀) := by
    let a_t : GA (fun _ ↦ Bool) z := fun _ ↦ true
    have hsub := optCutoffStepsGroupVal_ge_of_detC M V_comp 6 z (rGS hz cor7Part_s₀)
      (mk0 1 (by omega) 1) a_t
      (subgroupTransition_det_stdC S fun ⟨i, hi⟩ ↦ by
        obtain rfl : i = 0 := mem_singleton.1 hi
        rw [restrictGroupState_apply]
        simp [S, limdpCor7Part, stepCor7Part, cor7Part_s₀, a_t, mk0])
    have hrew1 : M.subgroupReward z (rGS hz cor7Part_s₀) a_t = 1 := by
      rw [hrew_eq_z]; simp [restrictGroupState_apply, cor7Part_s₀, a_t]
    have hnext0 : ∑ q ∈ (gDP V_comp z (mk0 1 (by omega) 1)).parts.attach,
        M.optCutoffStepsGroupVal V_comp 6 q.1
          (rGS ((gDP V_comp z (mk0 1 (by omega) 1)).subset q.2) (mk0 1 (by omega) 1)) = 0 := by
      rw [sum_attach_singleton_gDPC V_comp 0 _ fun q hq ↦
        M.optCutoffStepsGroupVal V_comp 6 q (rGS hq (mk0 1 (by omega) 1))]
      exact hz_ne0 _ 6 (by simp [restrictGroupState_apply, mk0])
    rw [hrew1, hnext0, mul_zero, add_zero] at hsub
    exact hsub
  refine le_antisymm ?_ hge
  rw [M.optCutoffStepsGroupVal_succ]
  refine Finset.sup'_le univ_nonempty _ fun a_p _ ↦ ?_
  let s'_z : GS (ChebyshevGrid 7) (fun _ : Fin 2 ↦ Fin 4) z :=
    fun i ↦ stepCor7Part i.1 (rGS hz cor7Part_s₀ i) (a_p i)
  rw [cor7Part_htr, Fintype.sum_eq_single s'_z fun u hu ↦ by rw [PMF.pure_apply_of_ne _ _ hu]; simp,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hrew_eq_z]
  have hsum0 : ∑ q ∈ (gDP V_comp z s'_z).parts.attach,
      M.optCutoffStepsGroupVal V_comp 6 q.1
        (rGS ((gDP V_comp z s'_z).subset q.2) s'_z) = 0 := by
    rw [sum_attach_singleton_gDPC V_comp 0 s'_z fun q hq ↦
      M.optCutoffStepsGroupVal V_comp 6 q (rGS hq s'_z)]
    refine hz_ne0 _ 6 ?_
    simp only [restrictGroupState_apply, s'_z]
    dsimp [stepCor7Part, cor7Part_s₀]; split_ifs <;> simp_all [pt]
  rw [hsum0, mul_zero, add_zero]; split_ifs <;> norm_num

private lemma cor7Part_ha_false :
    limdpCor7Part°.optCutoffDetAction 6 6 0 univ (rGS (Subset.refl univ) cor7Part_s₀)
      ⟨0, mem_univ 0⟩ = false := by
  let S := limdpCor7Part
  let M := S.toGeneralizedLIMDP
  let V_comp : ℝ := 6
  let H : ℕ := 6
  let u₀ : GS (ChebyshevGrid 7) (fun _ : Fin 2 ↦ Fin 4) univ := cor7Part_s₀
  have hsum2 : ∀ f : ↥(univ : Finset (Fin 2)) → ℝ,
      (∑ i : ↥(univ : Finset (Fin 2)), f i) = f ⟨0, mem_univ 0⟩ + f ⟨1, mem_univ 1⟩ := fun f ↦ by
    rw [Fintype.sum_equiv
      { toFun := Subtype.val, invFun := fun i ↦ ⟨i, mem_univ i⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      f (fun i ↦ f ⟨i, mem_univ i⟩) (fun _ ↦ rfl), Fin.sum_univ_two]
  have hrew_univ : ∀ (u : GS (ChebyshevGrid 7) (fun _ ↦ Fin 4) univ)
      (a_p : GA (fun _ ↦ Bool) univ),
      M.subgroupReward univ u a_p =
        (if (u ⟨0, mem_univ 0⟩).1 = pt 0 0 ∧ (u ⟨0, mem_univ 0⟩).2 = 0 ∧
            a_p ⟨0, mem_univ 0⟩ = true then 1 else 0) +
        (if (u ⟨0, mem_univ 0⟩).1 = (u ⟨1, mem_univ 1⟩).1 ∧
            (u ⟨0, mem_univ 0⟩).2 = 1 then -100 else 0) := by
    intro u a_p
    rw [S.subgroupReward_eq_sum_pairs, hsum2]; simp only [hsum2]
    dsimp [S, limdpCor7Part]; split_ifs <;> simp_all
  let st1 (x : ℕ) (hx : x < 7) : GS (ChebyshevGrid 7) (fun _ : Fin 2 ↦ Fin 4) univ :=
    fun i ↦ if i.1 = 0 then (pt x 0 hx, 1) else (pt 5 0, 0)
  have hst1_top : ∀ (x : ℕ) (hx : x < 7), gDP V_comp univ (st1 x hx) = ⊤ := fun x hx ↦ by
    refine le_antisymm le_top fun q hq ↦ ?_
    obtain rfl : q = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hq)
    obtain ⟨r, hr, h0r⟩ := (gDP V_comp univ (st1 x hx)).exists_mem (mem_univ (0 : Fin 2))
    refine ⟨r, hr, fun j _ ↦ ?_⟩; fin_cases j
    · exact h0r
    · refine same_part_of_stateDist_le hr h0r (mem_univ 1) ?_
      simp [st1, stateDist_apply, dist_pt, V_comp, abs_le]
      constructor <;> linarith [show (x : ℝ) ≤ 6 by exact_mod_cast (by omega : x ≤ 6),
        show (0 : ℝ) ≤ x by exact Nat.cast_nonneg x]
  have hst1_step : ∀ (x : ℕ) (hx : x < 5) (hx7 : x < 7) (hx' : x + 1 < 7)
      (a_p : GA (fun _ ↦ Bool) univ),
      M.subgroupTransition univ (st1 x hx7) a_p = PMF.pure (st1 (x + 1) hx') := by
    intro x hx hx7 hx' a_p
    refine subgroupTransition_det_stdC S fun i ↦ ?_
    rcases i with ⟨i, hi⟩; fin_cases i
    · simp [S, limdpCor7Part, st1, stepCor7Part, hx, pt]
    · dsimp [st1, stepCor7Part]; rfl
  have hst1_5_step : ∀ (a_p : GA (fun _ ↦ Bool) univ),
      M.subgroupTransition univ (st1 5 (by omega)) a_p = PMF.pure (st1 5 (by omega)) := by
    intro a_p; refine subgroupTransition_det_stdC S fun i ↦ ?_
    rcases i with ⟨i, hi⟩; fin_cases i
    · simp [S, limdpCor7Part, st1, stepCor7Part, pt]
    · dsimp [st1, stepCor7Part]; rfl
  have hst1_5_val : M.optCutoffStepsGroupVal V_comp 2 univ (st1 5 (by omega)) = -150 := by
    have h1 : M.optCutoffStepsGroupVal V_comp 1 univ (st1 5 (by omega)) = -100 := by
      rw [optCutoffStepsGroupVal_det_constC M V_comp 0 univ _ (st1 5 (by omega)) (r₀ := -100)
        (fun a ↦ by rw [hrew_univ]; simp [st1]) hst1_5_step]
      simp
    rw [optCutoffStepsGroupVal_det_constC M V_comp 1 univ _ (st1 5 (by omega)) (r₀ := -100)
      (fun a ↦ by rw [hrew_univ]; simp [st1]) hst1_5_step,
      hst1_top, sum_attach_topC univ_nonempty]
    simp only [restrictGroupState_refl, h1, show M.γ = 1 / 2 from S.toGeneralizedLIMDP_γ]
    norm_num
  have hst1_4_val : M.optCutoffStepsGroupVal V_comp 3 univ (st1 4 (by omega)) = -75 := by
    rw [optCutoffStepsGroupVal_det_constC M V_comp 2 univ _ (st1 5 (by omega)) (r₀ := 0)
      (fun a ↦ by rw [hrew_univ]; simp [st1, pt]) (hst1_step 4 (by omega) _ _),
      hst1_top, sum_attach_topC univ_nonempty]
    simp only [restrictGroupState_refl, hst1_5_val, show M.γ = 1 / 2 from S.toGeneralizedLIMDP_γ]
    norm_num
  have hst1_3_val : M.optCutoffStepsGroupVal V_comp 4 univ (st1 3 (by omega)) = -75 / 2 := by
    rw [optCutoffStepsGroupVal_det_constC M V_comp 3 univ _ (st1 4 (by omega)) (r₀ := 0)
      (fun a ↦ by rw [hrew_univ]; simp [st1, pt]) (hst1_step 3 (by omega) _ _),
      hst1_top, sum_attach_topC univ_nonempty]
    simp only [restrictGroupState_refl, hst1_4_val, show M.γ = 1 / 2 from S.toGeneralizedLIMDP_γ]
    norm_num
  have hst1_2_val : M.optCutoffStepsGroupVal V_comp 5 univ (st1 2 (by omega)) = -75 / 4 := by
    rw [optCutoffStepsGroupVal_det_constC M V_comp 4 univ _ (st1 3 (by omega)) (r₀ := 0)
      (fun a ↦ by rw [hrew_univ]; simp [st1, pt]) (hst1_step 2 (by omega) _ _),
      hst1_top, sum_attach_topC univ_nonempty]
    simp only [restrictGroupState_refl, hst1_3_val, show M.γ = 1 / 2 from S.toGeneralizedLIMDP_γ]
    norm_num
  have hst1_1_val : M.optCutoffStepsGroupVal V_comp 6 univ (st1 1 (by omega)) = -75 / 8 := by
    rw [optCutoffStepsGroupVal_det_constC M V_comp 5 univ _ (st1 2 (by omega)) (r₀ := 0)
      (fun a ↦ by rw [hrew_univ]; simp [st1, pt]) (hst1_step 1 (by omega) _ _),
      hst1_top, sum_attach_topC univ_nonempty]
    simp only [restrictGroupState_refl, hst1_2_val, show M.γ = 1 / 2 from S.toGeneralizedLIMDP_γ]
    norm_num
  let a_opt := M.optCutoffDetAction V_comp H 0 univ (rGS (Subset.refl univ) u₀)
  by_contra htrue
  have ha0 : a_opt ⟨0, mem_univ 0⟩ = true := Bool.eq_true_of_not_eq_false htrue
  have hbell := M.bellman_optCutoffDetAction V_comp H 0 univ (rGS (Subset.refl univ) u₀)
  change M.subgroupReward univ (rGS le_rfl u₀) a_opt +
      M.γ * ∑ s'_p, (M.subgroupTransition univ (rGS le_rfl u₀) a_opt s'_p).toReal *
        ∑ q ∈ (gDP V_comp univ s'_p).parts.attach,
          M.optCutoffStepsGroupVal V_comp 6 q.1 (rGS ((gDP V_comp univ s'_p).subset q.2) s'_p) =
    M.optCutoffStepsGroupVal V_comp 7 univ (rGS le_rfl u₀) at hbell
  have hge0 : 0 ≤ M.optCutoffStepsGroupVal V_comp 7 univ (rGS le_rfl u₀) := by
    let a_f : GA (fun _ : Fin 2 ↦ Bool) univ := fun _ ↦ false
    let s_f : GS (ChebyshevGrid 7) (fun _ : Fin 2 ↦ Fin 4) univ :=
      fun i ↦ if i.1 = 0 then (pt 0 0, 3) else (pt 5 0, 0)
    have hsub := optCutoffStepsGroupVal_ge_of_detC M V_comp 6 univ (rGS le_rfl u₀) s_f a_f
      (subgroupTransition_det_stdC S fun ⟨i, _⟩ ↦ by
        fin_cases i <;>
          simp [S, limdpCor7Part, restrictGroupState_apply, u₀, cor7Part_s₀, stepCor7Part, a_f,
            s_f])
    have hrew0 : M.subgroupReward univ (rGS le_rfl u₀) a_f = 0 := by
      rw [hrew_univ]; simp [u₀, cor7Part_s₀, a_f]
    have hnext0 : ∀ (q : Finset (Fin 2)) (hq : q ∈ (gDP V_comp univ s_f).parts),
        M.optCutoffStepsGroupVal V_comp 6 q (rGS ((gDP V_comp univ s_f).subset hq) s_f) = 0 := by
      intro q hq
      refine optCutoffStepsGroupVal_zero_of_invC M V_comp
        (fun p s_p ↦ ∀ h0 : (0 : Fin 2) ∈ p, (s_p ⟨0, h0⟩).2 = 3)
        (fun p s_p a_p hp ↦ ?_) (fun p s_p a_p s'_p hp hs' r hr h0r ↦ ?_) 6 q _ ?_
      · rw [S.subgroupReward_eq_sum_pairs]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp [S, limdpCor7Part]; split_ifs with h1 h2
        · have h0p : (0 : Fin 2) ∈ p := h1.1 ▸ i.2
          have hi : i = ⟨0, h0p⟩ := Subtype.ext h1.1
          rw [hi] at h1; exact absurd h1.2.2.2.2.1 (by simp [hp h0p])
        · have h0p : (0 : Fin 2) ∈ p := h2.1 ▸ i.2
          have hi : i = ⟨0, h0p⟩ := Subtype.ext h2.1
          rw [hi] at h2; exact absurd h2.2.2.2 (by simp [hp h0p])
        · rfl
      · rw [cor7Part_htr, PMF.support_pure, Set.mem_singleton_iff] at hs'; subst hs'
        have h0p : (0 : Fin 2) ∈ p := (gDP V_comp p _).subset hr h0r
        have h03 := hp h0p
        rw [restrictGroupState_apply]; dsimp [stepCor7Part]
        split_ifs with hc1 hc2 <;> simp_all
      · intro h0q; rw [restrictGroupState_apply]; dsimp [s_f]
    have hsum_f : ∑ q ∈ (gDP V_comp univ s_f).parts.attach,
        M.optCutoffStepsGroupVal V_comp 6 q.1 (rGS ((gDP V_comp univ s_f).subset q.2) s_f) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ hnext0 q.1 q.2
    rw [hrew0, hsum_f, mul_zero, add_zero] at hsub; exact hsub
  have htr_opt : M.subgroupTransition univ (rGS le_rfl u₀) a_opt =
      PMF.pure (st1 1 (by omega)) :=
    subgroupTransition_det_stdC S fun ⟨i, _⟩ ↦ by
      fin_cases i
      · simp [S, limdpCor7Part, restrictGroupState_apply, u₀, cor7Part_s₀, stepCor7Part, ha0, st1]
      · simp [S, limdpCor7Part, restrictGroupState_apply, u₀, cor7Part_s₀, stepCor7Part, st1]
  have hrew_opt : M.subgroupReward univ (rGS le_rfl u₀) a_opt = 1 := by
    rw [hrew_univ]; simp [u₀, cor7Part_s₀, ha0]
  classical
  rw [hrew_opt, htr_opt, Fintype.sum_eq_single (st1 1 (by omega)) fun u hu ↦ by
      rw [PMF.pure_apply_of_ne _ _ hu]; simp,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hst1_top, sum_attach_topC univ_nonempty]
    at hbell
  simp only [restrictGroupState_refl, hst1_1_val, show M.γ =
    1 / 2 from S.toGeneralizedLIMDP_γ] at hbell hge0
  linarith

private lemma cor7Part_htr_part (hz : ({0} : Finset (Fin 2)) ⊆ univ) :
    limdpCor7Part°.tildeRPart (sP hz) ≤ 1 := by
  let S := limdpCor7Part
  let M := S.toGeneralizedLIMDP
  rw [GeneralizedLIMDP.tildeRPart_def]
  have h00_le : M.pairRewardMax 0 0 ≤ 1 := pairRewardMax_le_of_boundC M 0 0 fun s_i a_i s_j _ ↦ by
    rw [S.toGeneralizedLIMDP_pairReward]; dsimp [S, limdpCor7Part]; split_ifs <;> norm_num
  have h11_le : M.pairRewardMax 1 1 ≤ 0 := pairRewardMax_le_of_boundC M 1 1 fun s_i a_i s_j _ ↦ by
    rw [S.toGeneralizedLIMDP_pairReward]; dsimp [S, limdpCor7Part]; norm_num
  have hpe : partEdges (sP hz) ⊆ ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) := by
    rintro ⟨e1, e2⟩ he
    obtain ⟨q, hq, h1q, h2q⟩ := mem_partEdges_iff.1 he
    rcases (part_closed_iff_le_splitPartition hz).2 le_rfl q hq with hqz | hdz
    · obtain rfl : e1 = 0 := mem_singleton.1 (hqz h1q)
      obtain rfl : e2 = 0 := mem_singleton.1 (hqz h2q)
      simp
    · have h1ne0 : e1 ≠ 0 := fun h ↦ disjoint_left.1 hdz h1q (mem_singleton.2 h)
      have h2ne0 : e2 ≠ 0 := fun h ↦ disjoint_left.1 hdz h2q (mem_singleton.2 h)
      fin_cases e1 <;> fin_cases e2 <;>
        first | exact absurd rfl h1ne0 | exact absurd rfl h2ne0 | decide
  calc ∑ e ∈ partEdges (sP hz), M.pairRewardMax e.1 e.2
      ≤ ∑ e ∈ ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)), M.pairRewardMax e.1 e.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hpe fun e _ _ ↦ M.pairRewardMax_nonneg e.1 e.2
    _ = M.pairRewardMax 0 0 + M.pairRewardMax 1 1 :=
        Finset.sum_pair (by decide)
    _ ≤ 1 + 0 := add_le_add h00_le h11_le
    _ = 1 := add_zero 1

/-- Counterexample showing that Corollary 7 (`appendix.tex:619`) fails with the literal
intra-partition reward bound `\tilde r_{\mathcal P_z}` (`tildeRPart (splitPartition hz)`),
because cross-partition penalties (`pairReward 0 1 = -100`) induce `\pi_{comp}` to act
differently under `\mathcal P` vs. `\mathcal P \cap \mathcal P_z`
(`## Formalization Notes` Item 2). -/
theorem exists_cor7_tildeRPart_counterexample :
    ∃ (S : StandardLIMDP (Fin 2) (ChebyshevGrid 7) (fun _ ↦ Fin 4) (fun _ ↦ Bool))
      (V_exec V_comp : ℝ) (H : ℕ)
      (π : ProperCutoffHorizon (Fin 2) (ChebyshevGrid 7) (fun _ ↦ Fin 4) (fun _ ↦ Bool))
      (m : Finset (Fin 2)) (calT : ℕ)
      (s_traj : ℕ → GS (ChebyshevGrid 7) (fun _ ↦ Fin 4) m)
      (T δ : ℕ) (P : FP m) (z : Finset (Fin 2))
      (hz_mem : z ∈ (gDP V_exec m (s_traj (T - δ))).parts) (h : ℕ),
      S.IsDeterministic ∧
      0 ≤ S.R ∧ S.R < V_exec ∧ V_exec ≤ V_comp ∧
      S°.IsConsistentPerformancePolicy V_comp H π ∧
      IsGroupLocalMovementTraj m calT s_traj ∧
      T ≤ calT ∧ δ ≤ T ∧ δ ≤ vB V_exec S.R ∧
      P ≤ gDP V_comp m (s_traj T) ∧
      h ∈ ({0, 1} : Set ℕ) ∧
      let hz : z ⊆ m := (gDP V_exec m (s_traj (T - δ))).subset hz_mem
      |cGV S° V_comp π H h hz (s_traj T) (P ⊓ sP hz) -
          cMGV S° V_comp π H h hz (s_traj T) (P ⊓ sP hz) P| >
        2 * S.γ ^ (vB V_exec S.R + 1 - δ - h) / (1 - S.γ) * S°.tildeRPart (sP hz) := by
  let S := limdpCor7Part
  let M := S.toGeneralizedLIMDP
  let V_exec : ℝ := 4
  let V_comp : ℝ := 6
  let H : ℕ := 6
  let π := M.optCutoffPolicy V_comp H
  let s₀ := cor7Part_s₀
  let s_traj : ℕ → GS (ChebyshevGrid 7) (fun _ : Fin 2 ↦ Fin 4) univ := fun _ ↦ s₀
  let P : FP (univ : Finset (Fin 2)) := ⊤
  let z : Finset (Fin 2) := {0}
  have hgdp4 : gDP V_exec univ s₀ = ⊥ := groupDistPartition_fin2_eq_botC (mem_univ 0) (mem_univ 1)
    (by simp [s₀, cor7Part_s₀, V_exec, stateDist_apply, dist_pt]; norm_num)
  have hgdp6 : gDP V_comp univ s₀ = ⊤ := by
    refine le_antisymm le_top fun q hq ↦ ?_
    obtain rfl : q = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hq)
    obtain ⟨r, hr, h0r⟩ := (gDP V_comp univ s₀).exists_mem (mem_univ (0 : Fin 2))
    refine ⟨r, hr, fun j _ ↦ ?_⟩; fin_cases j
    · exact h0r
    · exact same_part_of_stateDist_le hr h0r (mem_univ 1)
        (by simp [s₀, cor7Part_s₀, V_comp, stateDist_apply, dist_pt]; norm_num)
  have hz_mem : z ∈ (gDP V_exec univ (s_traj (0 - 0))).parts := by
    change z ∈ (gDP V_exec univ s₀).parts
    rw [hgdp4]; exact bot_parts_mem_fin2C 0
  have hz : z ⊆ univ := (gDP V_exec univ (s_traj (0 - 0))).subset hz_mem
  have hP_inf_mem : z ∈ (P ⊓ sP hz).parts := by
    rw [show P ⊓ sP hz = sP hz from top_inf_eq _]
    exact mem_parts_splitPartition_of_nonempty hz ⟨0, mem_singleton_self 0⟩
  have hcGV_val : cGV S° V_comp π H 0 hz (s_traj 0) (P ⊓ sP hz) = 1 := by
    have hval := M.cutoffGroupValue_optCutoffPolicy_of_mem_parts V_comp (Nat.zero_le H)
      (s_traj 0) hP_inf_mem
    change cGV S° V_comp π H 0 hz (s_traj 0) (P ⊓ sP hz) =
      M.optCutoffStepsGroupVal V_comp (H + 1 - 0) z
        (rGS ((P ⊓ sP hz).subset hP_inf_mem) (s_traj 0)) at hval
    rw [hval]
    exact cor7Part_hz_opt
  have hcMGV_val : cMGV S° V_comp π H 0 hz (s_traj 0) (P ⊓ sP hz) P = 0 := by
    rw [S°.cutoffMismatchGroupValue_def, S°.cutoffSubValue_def]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, H]
    rw [S°.cutoffStepsVal_succ]
    simp only [ProperCutoffHorizon.toGeneral_apply, ProperCutoffStationary.act_def]
    have hact_top : partProdPMF (Θ := fun _ ↦ Bool) P
        (fun p hp ↦ π 0 p (rGS (P.subset hp) (s_traj 0))) =
        PMF.pure (M.optCutoffDetAction V_comp 6 0 univ (rGS le_rfl s₀)) :=
      partProdPMF_topC univ_nonempty (Θ := fun _ ↦ Bool) _ _ fun _ ↦ by
        simp only [π, H, M.optCutoffPolicy_apply, s_traj]
    classical
    rw [hact_top, Fintype.sum_eq_single _ fun a ha ↦ by rw [PMF.pure_apply_of_ne _ _ ha]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    let a_opt := M.optCutoffDetAction V_comp 6 0 univ (rGS le_rfl s₀)
    have ha_eq : a_opt ⟨0, mem_univ 0⟩ = false := cor7Part_ha_false
    have hrew0 : M.cutoffSubReward hz (s_traj 0) (P ⊓ sP hz) a_opt = 0 := by
      rw [M.cutoffSubReward_def]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [S.subgroupReward_eq_sum_pairs]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp [S, limdpCor7Part]; split_ifs with h1 h2
      · exact absurd h1.2.2.2.2.2 (by
          rw [restrictGroupAction_apply,
            show (⟨i.1, _⟩ : ↥(univ : Finset (Fin 2))) = ⟨0, mem_univ 0⟩ from Subtype.ext h1.1,
            ha_eq]
          decide)
      · exfalso
        have h1z : (1 : Fin 2) ∈ z :=
          ((P ⊓ sP hz).restrict hz).subset q.2 (h2.2.1 ▸ j.2)
        exact absurd (mem_singleton.1 h1z) (by decide)
      · rfl
    let s₁ : GS (ChebyshevGrid 7) (fun _ : Fin 2 ↦ Fin 4) univ :=
      fun i ↦ if i.1 = 0 then (pt 0 0, 3) else (pt 5 0, 0)
    have htr_p : M.cutoffStateTransition (s_traj 0) (P ⊓ sP hz) a_opt = PMF.pure s₁ := by
      rw [S.cutoffStateTransition_eq_subgroupTransition]
      exact subgroupTransition_det_stdC S fun ⟨i, _⟩ ↦ by
        fin_cases i
        · simp [S, limdpCor7Part, s_traj, s₀, cor7Part_s₀, stepCor7Part, ha_eq, s₁]
        · rfl
    have hcont0 : ∑ s' : GS (ChebyshevGrid 7) (fun _ ↦ Fin 4) univ,
        (M.cutoffStateTransition (s_traj 0) (P ⊓ sP hz) a_opt s').toReal *
          cSV S° V_comp (π.toGeneral univ) hz 1 6 s' (cNP V_comp (P ⊓ sP hz) s')
            (cNP V_comp P s') = 0 := by
      rw [htr_p, Fintype.sum_eq_single s₁ fun s' hs' ↦ by rw [PMF.pure_apply_of_ne _ _ hs']; simp,
        PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      refine cutoffStepsVal_zero_of_invC S V_comp (π.toGeneral univ) hz
        (fun s Q ↦ (s ⟨0, mem_univ 0⟩).2 = 3 ∧ ∀ q ∈ Q.parts, q ⊆ z ∨ Disjoint q z)
        (fun s Q a ⟨hs0, hcl⟩ ↦ ?_) (fun s Q a s' ⟨hs0, hcl⟩ hs' ↦ ?_)
        6 1 s₁ (cNP V_comp (P ⊓ sP hz) s₁) (cNP V_comp P s₁) ⟨rfl, fun q hq ↦ ?_⟩
      · rw [M.cutoffSubReward_def]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [S.subgroupReward_eq_sum_pairs]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp [S, limdpCor7Part]; split_ifs with h1 h2
        · exact absurd h1.2.2.2.2.1 (by
            rw [restrictGroupState_apply,
              show (⟨i.1, _⟩ : ↥(univ : Finset (Fin 2))) = ⟨0, mem_univ 0⟩ from Subtype.ext h1.1,
              hs0]
            decide)
        · exfalso
          have h1z : (1 : Fin 2) ∈ z := ((Q.restrict hz).subset q.2) (h2.2.1 ▸ j.2)
          exact absurd (mem_singleton.1 h1z) (by decide)
        · rfl
      · rw [S.cutoffStateTransition_eq_subgroupTransition] at hs'
        have h0s : stepCor7Part 0 (s ⟨0, mem_univ 0⟩) (a ⟨0, mem_univ 0⟩) = s' ⟨0, mem_univ 0⟩ := by
          by_contra hne
          have h0 : (M.subgroupTransition univ s a) s' = 0 := by
            rw [S.subgroupTransition_eq_prodPMF, prodPMF_apply]
            refine Finset.prod_eq_zero (mem_univ ⟨0, mem_univ 0⟩) ?_
            simp [S, limdpCor7Part, PMF.pure_apply_of_ne _ _ (Ne.symm hne)]
          exact (PMF.mem_support_iff _ _).1 hs' h0
        refine ⟨?_, (part_closed_iff_le_splitPartition hz).2
          ((cutoffNextPartition_le_self V_comp Q s').trans
            ((part_closed_iff_le_splitPartition hz).1 hcl))⟩
        rw [← h0s]; dsimp [stepCor7Part]; split_ifs <;> simp_all
      · exact (part_closed_iff_le_splitPartition hz).2
          ((cutoffNextPartition_le_self V_comp (P ⊓ sP hz) s₁).trans inf_le_right) q hq
    rw [hrew0, hcont0, mul_zero, add_zero]
  have htr_part : M.tildeRPart (sP hz) ≤ 1 := cor7Part_htr_part hz
  refine ⟨S, V_exec, V_comp, H, π, univ, 0, s_traj, 0, 0, P, z, hz_mem, 0,
    StandardLIMDP.isDeterministic_iff.2 fun i s_i a_i ↦ ⟨stepCor7Part i s_i a_i, rfl⟩,
    le_rfl, by norm_num [S, limdpCor7Part, V_exec], by norm_num [V_exec, V_comp],
    M.isConsistentPerformancePolicy_optCutoffPolicy V_comp H,
    isGroupLocalMovementTraj_iff.2 fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim,
    le_rfl, le_rfl, Nat.zero_le _, hgdp6 ▸ le_rfl, Or.inl rfl, ?_⟩
  change |cGV S° V_comp π H 0 hz (s_traj 0) (P ⊓ sP hz) -
      cMGV S° V_comp π H 0 hz (s_traj 0) (P ⊓ sP hz) P| >
    2 * S.γ ^ (vB V_exec S.R + 1 - 0 - 0) / (1 - S.γ) * S°.tildeRPart (sP hz)
  rw [hcGV_val, hcMGV_val]
  have hvb : vB V_exec S.R = 2 := by norm_num [visBuffer_def, V_exec, S, limdpCor7Part]
  have hγ : S.γ = 1 / 2 := rfl
  rw [hvb, hγ]
  have hrhs : 2 * (1 / 2 : ℝ) ^ (2 + 1 - 0 - 0) / (1 - 1 / 2) * S°.tildeRPart (sP hz) ≤ 1 / 2 := by
    nlinarith [htr_part]
  norm_num at hrhs ⊢; linarith

end Cor7PartCounterexample

/-! ### Corollary 7 (`appendix.tex:704`): `tildeRCompl` Counterexample -/

section Cor7ComplCounterexample

private def stepCor7Compl (i : Fin 3) (st : ChebyshevGrid 11 × Fin 2) (a_i : Bool) :
    ChebyshevGrid 11 × Fin 2 :=
  if i = 0 then
    if st.1 = pt 1 0 ∧ st.2 = 0 then
      if a_i then (pt 2 0, 0) else (pt 1 0, 1)
    else if hc0 : st.2 = 0 ∧ st.1.fst.1 < 5 then
      (pt (st.1.fst.1 + 1) st.1.snd.1 (by omega) st.1.snd.2, 0)
    else st
  else if i = 2 then
    if 5 < st.1.fst.1 then
      (pt (st.1.fst.1 - 1) st.1.snd.1 (by omega) st.1.snd.2, 0)
    else st
  else st

private def limdpCor7Compl :
    StandardLIMDP (Fin 3) (ChebyshevGrid 11) (fun _ ↦ Fin 2) (fun _ ↦ Bool) where
  R := 0
  R_nonneg := le_rfl
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward i j s_i a_i s_j _ :=
    if i = 0 ∧ j = 0 ∧ s_i.1 = s_j.1 ∧ s_i.1 = pt 1 0 ∧ s_i.2 = 0 ∧ a_i = false then 1
    else if i = 0 ∧ j = 2 ∧ s_i.1 = s_j.1 ∧ s_i.1 = pt 5 0 then 100
    else 0
  reward_local _ _ s_i _ s_j _ hd := by
    rw [stateDist_apply] at hd
    split_ifs with h1 h2
    · rw [h1.2.2.1, dist_self] at hd; exact (lt_irrefl 0 hd).elim
    · rw [h2.2.2.1, dist_self] at hd; exact (lt_irrefl 0 hd).elim
    · rfl
  indepKernel i s_i a_i := PMF.pure (stepCor7Compl i s_i a_i)
  speed_limit i s_i a_i s'_i hd := by
    rw [PMF.pure_apply]; split_ifs with heq
    · subst heq; rw [stateDist_apply] at hd; refine (not_le_of_gt hd ?_).elim
      dsimp [stepCor7Compl]
      split_ifs with hi hc ha hc0 h2 hlt
      · rw [hc.1, dist_pt]; simp; norm_num
      · rw [hc.1, dist_self]; exact zero_le_one
      · rw [dist_chebyshevGrid_eq]; push_cast; simp [pt]
      · rw [dist_self]; exact zero_le_one
      · rw [dist_chebyshevGrid_eq]; dsimp [pt]
        rw [Nat.cast_sub (by omega : 1 ≤ s_i.1.fst.1)]; push_cast; simp
      · rw [dist_self]; exact zero_le_one
      · rw [dist_self]; exact zero_le_one
    · rfl

/-- Counterexample showing that Corollary 7 (`appendix.tex:704`) also fails with the
cross-partition reward bound `\tilde r_{\mathcal P_z}^c` (`tildeRCompl (splitPartition hz)`),
because under blockwise `cutoffNextPartition`, cutting out an external bridge agent `1 ∈ m \ z`
severs `0, 2 ∈ z` (`## Formalization Notes` Item 2). -/
theorem exists_cor7_tildeRCompl_counterexample :
    ∃ (S : StandardLIMDP (Fin 3) (ChebyshevGrid 11) (fun _ ↦ Fin 2) (fun _ ↦ Bool))
      (V_exec V_comp : ℝ) (H : ℕ)
      (π : ProperCutoffHorizon (Fin 3) (ChebyshevGrid 11) (fun _ ↦ Fin 2) (fun _ ↦ Bool))
      (m : Finset (Fin 3)) (calT : ℕ)
      (s_traj : ℕ → GS (ChebyshevGrid 11) (fun _ ↦ Fin 2) m)
      (T δ : ℕ) (P : FP m) (z : Finset (Fin 3))
      (hz_mem : z ∈ (gDP V_exec m (s_traj (T - δ))).parts) (h : ℕ),
      S.IsDeterministic ∧
      0 ≤ S.R ∧ S.R < V_exec ∧ V_exec ≤ V_comp ∧
      S°.IsConsistentPerformancePolicy V_comp H π ∧
      IsGroupLocalMovementTraj m calT s_traj ∧
      T ≤ calT ∧ δ ≤ T ∧ δ ≤ vB V_exec S.R ∧
      P ≤ gDP V_comp m (s_traj T) ∧
      h ∈ ({0, 1} : Set ℕ) ∧
      let hz : z ⊆ m := (gDP V_exec m (s_traj (T - δ))).subset hz_mem
      |cGV S° V_comp π H h hz (s_traj T) (P ⊓ sP hz) -
          cMGV S° V_comp π H h hz (s_traj T) (P ⊓ sP hz) P| >
        2 * S.γ ^ (vB V_exec S.R + 1 - δ - h) / (1 - S.γ) * S°.tildeRCompl (sP hz) := by
  let S := limdpCor7Compl
  let M := S.toGeneralizedLIMDP
  let V_exec : ℝ := 4
  let V_comp : ℝ := 5
  let H : ℕ := 4
  let π := M.optCutoffPolicy V_comp H
  let s₀ : GS (ChebyshevGrid 11) (fun _ : Fin 3 ↦ Fin 2) univ := fun i ↦
    if i.1 = 0 then (pt 3 2, 0) else if i.1 = 1 then (pt 5 7, 0) else (pt 7 2, 0)
  let s₁ : GS (ChebyshevGrid 11) (fun _ : Fin 3 ↦ Fin 2) univ := fun i ↦
    if i.1 = 0 then (pt 2 1, 0) else if i.1 = 1 then (pt 5 6, 0) else (pt 8 1, 0)
  let s₂ : GS (ChebyshevGrid 11) (fun _ : Fin 3 ↦ Fin 2) univ := fun i ↦
    if i.1 = 0 then (pt 1 0, 0) else if i.1 = 1 then (pt 5 5, 0) else (pt 9 0, 0)
  let s_traj : ℕ → GS (ChebyshevGrid 11) (fun _ : Fin 3 ↦ Fin 2) univ := fun t ↦
    if t = 0 then s₀ else if t = 1 then s₁ else s₂
  let P : FP (univ : Finset (Fin 3)) := ⊤
  let z : Finset (Fin 3) := {0, 2}
  have hz_mem : z ∈ (gDP V_exec univ (s_traj (2 - 2))).parts := by
    change z ∈ (gDP V_exec univ s₀).parts
    obtain ⟨r, hr, h0r⟩ := (gDP V_exec univ s₀).exists_mem (mem_univ (0 : Fin 3))
    have h2r : (2 : Fin 3) ∈ r := same_part_of_stateDist_le hr h0r (mem_univ 2)
      (by simp [s₀, V_exec, stateDist_apply, dist_pt]; norm_num)
    have hsub : r ⊆ z := by
      intro j hjr
      have hrel := ((same_part_groupDistPartition_iff hr h0r).1 hjr).2
      have hne1 : ∀ {u v : Fin 3}, Relation.EqvGen (DistStepRel V_exec s₀) u v →
          (u = 1 ↔ v = 1) := by
        intro u v huv; induction huv with
        | rel u v hstep =>
          obtain ⟨_, _, hd⟩ := distStepRel_iff.1 hstep
          fin_cases u <;> fin_cases v <;> first | exact Iff.rfl | decide |
            (simp [s₀, V_exec, stateDist_apply, dist_pt] at hd; norm_num at hd)
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      have hj1 : j ≠ 1 := fun hj ↦ absurd ((hne1 hrel).2 hj) (by decide)
      fin_cases j <;> simp_all [z]
    have hreq : r = z := Subset.antisymm hsub fun j hj ↦ by
      rcases mem_insert.1 hj with rfl | hj2
      · exact h0r
      · rw [mem_singleton.1 hj2]; exact h2r
    rwa [← hreq]
  have hz : z ⊆ univ := (gDP V_exec univ (s_traj (2 - 2))).subset hz_mem
  have hP_le : P ≤ gDP V_comp univ (s_traj 2) := by
    change (⊤ : FP univ) ≤ gDP V_comp univ s₂
    rw [groupDistPartition_fin3_eq_topC rfl
      (by simp [s₂, V_comp, stateDist_apply, dist_pt]; norm_num)
      (by simp [s₂, V_comp, stateDist_apply, dist_pt]; norm_num)]
  have htr : ∀ {p : Finset (Fin 3)} (s_p : GS (ChebyshevGrid 11) (fun _ ↦ Fin 2) p)
      (a_p : GA (fun _ ↦ Bool) p),
      M.subgroupTransition p s_p a_p =
        PMF.pure (fun i : p ↦ stepCor7Compl i.1 (s_p i) (a_p i)) := fun s_p a_p ↦
    subgroupTransition_det_stdC S fun _ ↦ rfl
  have hP_inf_mem : z ∈ (P ⊓ sP hz).parts := by
    rw [show P ⊓ sP hz = sP hz from top_inf_eq _]
    exact mem_parts_splitPartition_of_nonempty hz ⟨0, by decide⟩
  have hstep_z_split : ∀ (a_z : GA (fun _ ↦ Bool) z) (s' : GS (ChebyshevGrid 11) (fun _ ↦ Fin 2) z),
      s' = (fun i : z ↦ stepCor7Compl i.1 (rGS hz s₂ i) (a_z i)) →
      gDP V_comp z s' = ⊥ ∧ M.optCutoffStepsGroupVal V_comp 4 {0}
        (rGS (singleton_subset_iff.2 (by decide : (0 : Fin 3) ∈ z)) s') = 0 ∧
      M.optCutoffStepsGroupVal V_comp 4 {2}
        (rGS (singleton_subset_iff.2 (by decide : (2 : Fin 3) ∈ z)) s') = 0 := by
    intro a_z s' hs'; subst hs'
    let s'_z : GS (ChebyshevGrid 11) (fun _ : Fin 3 ↦ Fin 2) z :=
      fun i ↦ stepCor7Compl i.1 (rGS hz s₂ i) (a_z i)
    have hbot : gDP V_comp z s'_z = ⊥ := by
      refine le_antisymm (fun q hq ↦ ?_) bot_le
      obtain ⟨i, hiq⟩ := (gDP V_comp z _).nonempty_of_mem_parts hq
      have hsingle : ∀ j ∈ q, j = i := by
        intro j hjq
        have hrel := ((same_part_groupDistPartition_iff hq hiq).1 hjq).2
        have heqv : ∀ {u v : Fin 3}, Relation.EqvGen (DistStepRel V_comp s'_z) u v → u = v := by
          intro u v huv; induction huv with
          | rel u v hstep =>
            obtain ⟨hu, hv, hd⟩ := distStepRel_iff.1 hstep
            have hu02 : u = 0 ∨ u = 2 := by simpa [z] using hu
            have hv02 : v = 0 ∨ v = 2 := by simpa [z] using hv
            rcases hu02 with rfl | rfl <;> rcases hv02 with rfl | rfl
            · rfl
            · simp only [s'_z, restrictGroupState_apply] at hd
              dsimp [s₂, stepCor7Compl] at hd
              split_ifs at hd <;>
                · rw [stateDist_apply, dist_chebyshevGrid_eq] at hd
                  dsimp [V_comp, pt] at hd
                  norm_num at hd
            · simp only [s'_z, restrictGroupState_apply] at hd
              dsimp [s₂, stepCor7Compl] at hd
              split_ifs at hd <;>
                · rw [stateDist_apply, dist_chebyshevGrid_eq] at hd
                  dsimp [V_comp, pt] at hd
                  norm_num at hd
            · rfl
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        exact (heqv hrel).symm
      exact ⟨{i}, (Finpartition.parts_bot z).symm ▸ Finset.mem_map.2
        ⟨i, (gDP V_comp z _).subset hq hiq, rfl⟩, fun j hj ↦ mem_singleton.2 (hsingle j hj)⟩
    have hz0 : M.optCutoffStepsGroupVal V_comp 4 {0}
        (rGS (singleton_subset_iff.2 (by decide : (0 : Fin 3) ∈ z)) s'_z) = 0 := by
      let Inv0 : ∀ p : Finset (Fin 3), GS (ChebyshevGrid 11) (fun _ ↦ Fin 2) p → Prop :=
        fun p s_p ↦ (∀ h2 : (2 : Fin 3) ∈ p, False) ∧
          ∀ h0 : (0 : Fin 3) ∈ p, 2 ≤ (s_p ⟨0, h0⟩).1.fst.1 ∨ (s_p ⟨0, h0⟩).2 ≠ 0
      have hrew0 : ∀ p s_p a_p, Inv0 p s_p → M.subgroupReward p s_p a_p = 0 := by
        intro p s_p a_p ⟨hn2, hn0⟩
        rw [S.subgroupReward_eq_sum_pairs]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp [S, limdpCor7Compl]; split_ifs with h1 h2
        · have h0p : (0 : Fin 3) ∈ p := h1.1 ▸ i.2
          have hi : i = ⟨0, h0p⟩ := Subtype.ext h1.1
          rw [hi] at h1
          rcases hn0 h0p with hge2 | hne0
          · have hx := congrArg (fun g : ChebyshevGrid 11 ↦ g.fst.1) h1.2.2.2.1
            dsimp [pt] at hx; omega
          · exact absurd h1.2.2.2.2.1 hne0
        · exact (hn2 (h2.2.1 ▸ j.2)).elim
        · rfl
      have hstep0 : ∀ p s_p a_p s'_p, Inv0 p s_p →
          s'_p ∈ (M.subgroupTransition p s_p a_p).support →
          ∀ (r : Finset (Fin 3)) (hr : r ∈ (gDP V_comp p s'_p).parts),
            Inv0 r (rGS ((gDP V_comp p s'_p).subset hr) s'_p) := by
        intro p s_p a_p s'_p ⟨hn2, hn0⟩ hs' r hr
        rw [htr, PMF.support_pure, Set.mem_singleton_iff] at hs'; subst hs'
        refine ⟨fun h2r ↦ hn2 ((gDP V_comp p _).subset hr h2r), fun h0r ↦ ?_⟩
        have h0p : (0 : Fin 3) ∈ p := (gDP V_comp p _).subset hr h0r
        rcases hn0 h0p with hge2 | hne0
        · rw [restrictGroupState_apply]; dsimp [stepCor7Compl]
          split_ifs with hc1 hc2 hc0
          · have hx := congrArg (fun g : ChebyshevGrid 11 ↦ g.fst.1) hc1.1
            dsimp [pt] at hx; omega
          · have hx := congrArg (fun g : ChebyshevGrid 11 ↦ g.fst.1) hc1.1
            dsimp [pt] at hx; omega
          · exact Or.inl (by dsimp [pt]; omega)
          · exact Or.inl hge2
        · rw [restrictGroupState_apply]; dsimp [stepCor7Compl]
          split_ifs with hc1 hc2 hc0
          · exact absurd hc1.2 hne0
          · exact Or.inr (by simp)
          · exact absurd hc0.1 hne0
          · exact Or.inr hne0
      have hinit0 :
          Inv0 {0} (rGS (singleton_subset_iff.2 (by decide : (0 : Fin 3) ∈ z)) s'_z) := by
        refine ⟨fun h ↦ absurd (mem_singleton.1 h) (by decide), fun h0 ↦ ?_⟩
        rw [restrictGroupState_apply]
        dsimp [s'_z]
        rw [restrictGroupState_apply]
        dsimp [s₂, stepCor7Compl]
        by_cases ha : a_z ⟨0, by decide⟩ = true
        · left; simp [ha, pt]
        · right; simp [ha, pt]
      exact optCutoffStepsGroupVal_zero_of_invC M V_comp Inv0 hrew0 hstep0 4 {0} _ hinit0
    have hz2 : M.optCutoffStepsGroupVal V_comp 4 {2}
        (rGS (singleton_subset_iff.2 (by decide : (2 : Fin 3) ∈ z)) s'_z) = 0 := by
      refine optCutoffStepsGroupVal_zero_of_invC M V_comp
        (fun p _ ↦ ∀ h0 : (0 : Fin 3) ∈ p, False) (fun p s_p a_p hn0 ↦ ?_)
        (fun p _ _ _ hn0 _ r hr h0r ↦ hn0 ((gDP V_comp p _).subset hr h0r)) 4 {2} _
        (fun h ↦ absurd (mem_singleton.1 h) (by decide))
      rw [S.subgroupReward_eq_sum_pairs]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp [S, limdpCor7Compl]; split_ifs with h1 h2
      · exact (hn0 (h1.1 ▸ i.2)).elim
      · exact (hn0 (h2.1 ▸ i.2)).elim
      · rfl
    exact ⟨hbot, hz0, hz2⟩
  have hsumz_parts : ∀ (s' : GS (ChebyshevGrid 11) (fun _ ↦ Fin 2) z), gDP V_comp z s' = ⊥ →
      ∑ q ∈ (gDP V_comp z s').parts.attach,
        M.optCutoffStepsGroupVal V_comp 4 q.1 (rGS ((gDP V_comp z s').subset q.2) s') =
      M.optCutoffStepsGroupVal V_comp 4 {0}
        (rGS (singleton_subset_iff.2 (by decide : (0 : Fin 3) ∈ z)) s') +
      M.optCutoffStepsGroupVal V_comp 4 {2}
        (rGS (singleton_subset_iff.2 (by decide : (2 : Fin 3) ∈ z)) s') := by
    intro s' hbot
    have hparts_eq : (gDP V_comp z s').parts = {{0}, {2}} := by
      rw [hbot]; ext q
      simp only [Finpartition.parts_bot, Finset.mem_map, Function.Embedding.coeFn_mk,
        mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩; have hi02 : i = 0 ∨ i = 2 := by simpa [z] using hi
        rcases hi02 with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    have h0m : ({0} : Finset (Fin 3)) ∈ (gDP V_comp z s').parts := by rw [hparts_eq]; simp
    have h2m : ({2} : Finset (Fin 3)) ∈ (gDP V_comp z s').parts := by rw [hparts_eq]; simp
    have heq_f : ∑ q ∈ (gDP V_comp z s').parts.attach,
        M.optCutoffStepsGroupVal V_comp 4 q.1 (rGS ((gDP V_comp z s').subset q.2) s') =
      ∑ q ∈ ({⟨{0}, h0m⟩, ⟨{2}, h2m⟩} : Finset (gDP V_comp z s').parts),
        M.optCutoffStepsGroupVal V_comp 4 q.1 (rGS ((gDP V_comp z s').subset q.2) s') := by
      refine Finset.sum_congr (Finset.ext fun q ↦ ?_) fun _ _ ↦ rfl
      have hqp : q.1 ∈ ({({0} : Finset (Fin 3)), {2}} : Finset _) := hparts_eq ▸ q.2
      simp only [mem_attach, mem_insert, mem_singleton, Subtype.ext_iff, true_iff]
      simpa using hqp
    rw [heq_f, Finset.sum_pair (fun h ↦ by
      have h02 : ({0} : Finset (Fin 3)) = {2} := congrArg Subtype.val h
      have : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := h02 ▸ mem_singleton_self 0
      exact absurd (mem_singleton.1 this) (by decide))]
  have hcGV_val : cGV S° V_comp π H 0 hz (s_traj 2) (P ⊓ sP hz) = 1 := by
    have hval := M.cutoffGroupValue_optCutoffPolicy_of_mem_parts V_comp (Nat.zero_le H)
      (s_traj 2) hP_inf_mem
    change cGV S° V_comp π H 0 hz (s_traj 2) (P ⊓ sP hz) =
      M.optCutoffStepsGroupVal V_comp (H + 1 - 0) z
        (rGS ((P ⊓ sP hz).subset hP_inf_mem) (s_traj 2)) at hval
    rw [hval]
    have hrew_z : ∀ (a_z : GA (fun _ ↦ Bool) z),
        M.subgroupReward z (rGS ((P ⊓ sP hz).subset hP_inf_mem) (s_traj 2)) a_z =
          if a_z ⟨0, by decide⟩ = false then 1 else 0 := by
      intro a_z; rw [S.subgroupReward_eq_sum_pairs]
      have hz_sum : ∀ f : z → ℝ, (∑ i : z, f i) =
          f ⟨0, by decide⟩ + f ⟨2, by decide⟩ := fun f ↦ by
        have hzu : (univ : Finset z) = {⟨0, by decide⟩, ⟨2, by decide⟩} := by
          ext ⟨i, hi⟩; fin_cases i <;> simp [z] at hi ⊢
        rw [hzu, Finset.sum_pair (fun h ↦ absurd (congrArg Subtype.val h) (by decide))]
      rw [hz_sum]; simp only [hz_sum]
      simp only [restrictGroupState_apply]
      dsimp [S, limdpCor7Compl, s_traj, s₂]
      split_ifs <;> simp_all [pt]
    have hge :
        1 ≤ M.optCutoffStepsGroupVal V_comp 5 z (rGS ((P ⊓ sP hz).subset hP_inf_mem) s₂) := by
      let a_f : GA (fun _ ↦ Bool) z := fun _ ↦ false
      have hsub := optCutoffStepsGroupVal_ge_of_detC M V_comp 4 z
        (rGS ((P ⊓ sP hz).subset hP_inf_mem) s₂) _ a_f (htr _ _)
      obtain ⟨hbot, hz0, hz2⟩ := hstep_z_split a_f _ rfl
      rw [hsumz_parts _ hbot] at hsub
      have hrw : M.subgroupReward z (rGS ((P ⊓ sP hz).subset hP_inf_mem) s₂) a_f = 1 := by
        simpa [s_traj, a_f] using hrew_z a_f
      rw [hrw] at hsub
      have hz0' : M.optCutoffStepsGroupVal V_comp 4 {0} _ = 0 := hz0
      have hz2' : M.optCutoffStepsGroupVal V_comp 4 {2} _ = 0 := hz2
      rw [hz0', hz2', add_zero, mul_zero, add_zero] at hsub
      exact hsub
    refine le_antisymm ?_ (by simpa [H, s_traj] using hge)
    change M.optCutoffStepsGroupVal V_comp 5 z (rGS ((P ⊓ sP hz).subset hP_inf_mem) s₂) ≤ 1
    rw [M.optCutoffStepsGroupVal_succ]
    refine Finset.sup'_le univ_nonempty _ fun a_z _ ↦ ?_
    rw [htr, Fintype.sum_eq_single _ fun u hu ↦ by rw [PMF.pure_apply_of_ne _ _ hu]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    obtain ⟨hbot, hz0, hz2⟩ := hstep_z_split a_z _ rfl
    rw [hsumz_parts _ hbot]
    have hrw := hrew_z a_z; dsimp [s_traj] at hrw
    rw [hrw, hz0, hz2, add_zero, mul_zero, add_zero]
    split_ifs <;> norm_num
  have ha_true : M.optCutoffDetAction V_comp H 0 univ (rGS le_rfl (s_traj 2)) ⟨0, mem_univ 0⟩ =
      true := by
    let a_opt := M.optCutoffDetAction V_comp H 0 univ (rGS le_rfl (s_traj 2))
    by_contra hfalse
    have ha0 : a_opt ⟨0, mem_univ 0⟩ = false := Bool.eq_false_of_not_eq_true hfalse
    have hbell := M.bellman_optCutoffDetAction V_comp H 0 univ (rGS le_rfl (s_traj 2))
    change M.subgroupReward univ (rGS le_rfl s₂) a_opt +
        M.γ * ∑ s'_p, (M.subgroupTransition univ (rGS le_rfl s₂) a_opt s'_p).toReal *
          ∑ q ∈ (gDP V_comp univ s'_p).parts.attach,
            M.optCutoffStepsGroupVal V_comp 4 q.1 (rGS ((gDP V_comp univ s'_p).subset q.2) s'_p) =
      M.optCutoffStepsGroupVal V_comp 5 univ (rGS le_rfl s₂) at hbell
    have hsum3 : ∀ f : ↥(univ : Finset (Fin 3)) → ℝ,
        (∑ i : ↥(univ : Finset (Fin 3)), f i) =
          f ⟨0, mem_univ 0⟩ + f ⟨1, mem_univ 1⟩ + f ⟨2, mem_univ 2⟩ := fun f ↦ by
      rw [Fintype.sum_equiv
        { toFun := Subtype.val, invFun := fun i ↦ ⟨i, mem_univ i⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        f (fun i ↦ f ⟨i, mem_univ i⟩) (fun _ ↦ rfl), Fin.sum_univ_three]
    have hrew_u : ∀ (u : GS (ChebyshevGrid 11) (fun _ ↦ Fin 2) univ)
        (a_p : GA (fun _ ↦ Bool) univ), M.subgroupReward univ u a_p =
          (if (u ⟨0, mem_univ 0⟩).1 = pt 1 0 ∧ (u ⟨0, mem_univ 0⟩).2 = 0 ∧
              a_p ⟨0, mem_univ 0⟩ = false then 1 else 0) +
          (if (u ⟨0, mem_univ 0⟩).1 = (u ⟨2, mem_univ 2⟩).1 ∧
              (u ⟨0, mem_univ 0⟩).1 = pt 5 0 then 100 else 0) := by
      intro u a_p; rw [S.subgroupReward_eq_sum_pairs, hsum3]; simp only [hsum3]
      dsimp [S, limdpCor7Compl]; simp
    let tSt (x0 x2 : ℕ) (hx0 : x0 < 11) (hx2 : x2 < 11) :
        GS (ChebyshevGrid 11) (fun _ : Fin 3 ↦ Fin 2) univ := fun i ↦
      if i.1 = 0 then (pt x0 0 hx0, 0) else if i.1 = 1 then (pt 5 5, 0) else (pt x2 0 hx2, 0)
    have htSt_top : ∀ (x0 x2 : ℕ) (hx0 : x0 < 11) (hx2 : x2 < 11),
        1 ≤ x0 → x0 ≤ 9 → 1 ≤ x2 → x2 ≤ 9 → gDP V_comp univ (tSt x0 x2 hx0 hx2) = ⊤ :=
      fun x0 x2 hx0 hx2 h0l h0u h2l h2u ↦ groupDistPartition_fin3_eq_topC rfl
        (by
          have h : |(x0 : ℝ) - 5| ≤ 5 := by
            rw [abs_le]; constructor <;>
              linarith [show (1 : ℝ) ≤ x0 by exact_mod_cast h0l,
                show (x0 : ℝ) ≤ 9 by exact_mod_cast h0u]
          simp [tSt, V_comp, stateDist_apply, dist_pt, h])
        (by
          have h : |5 - (x2 : ℝ)| ≤ 5 := by
            rw [abs_le]; constructor <;>
              linarith [show (1 : ℝ) ≤ x2 by exact_mod_cast h2l,
                show (x2 : ℝ) ≤ 9 by exact_mod_cast h2u]
          simp [tSt, V_comp, stateDist_apply, dist_pt, h])
    have hge25 : 25 / 4 ≤ M.optCutoffStepsGroupVal V_comp 5 univ (rGS le_rfl s₂) := by
      let a_t : GA (fun _ : Fin 3 ↦ Bool) univ := fun _ ↦ true
      have hs23 : M.subgroupTransition univ (tSt 2 8 (by omega) (by omega)) a_t =
          PMF.pure (tSt 3 7 (by omega) (by omega)) :=
        subgroupTransition_det_stdC S fun ⟨i, _⟩ ↦ by
          fin_cases i <;> simp [S, limdpCor7Compl, tSt, stepCor7Compl, pt]
      have hs34 : M.subgroupTransition univ (tSt 3 7 (by omega) (by omega)) a_t =
          PMF.pure (tSt 4 6 (by omega) (by omega)) :=
        subgroupTransition_det_stdC S fun ⟨i, _⟩ ↦ by
          fin_cases i <;> simp [S, limdpCor7Compl, tSt, stepCor7Compl, pt]
      have hs45 : M.subgroupTransition univ (tSt 4 6 (by omega) (by omega)) a_t =
          PMF.pure (tSt 5 5 (by omega) (by omega)) :=
        subgroupTransition_det_stdC S fun ⟨i, _⟩ ↦ by
          fin_cases i <;> simp [S, limdpCor7Compl, tSt, stepCor7Compl, pt]
      have hs02 : M.subgroupTransition univ (rGS le_rfl s₂) a_t =
          PMF.pure (tSt 2 8 (by omega) (by omega)) :=
        subgroupTransition_det_stdC S fun ⟨i, _⟩ ↦ by
          fin_cases i <;>
            simp [S, limdpCor7Compl, restrictGroupState_apply, s₂, tSt, stepCor7Compl, a_t, pt]
      have hrew_tSt : ∀ (x0 x2 : ℕ) (hx0 : x0 < 11) (hx2 : x2 < 11),
          x0 ≠ 1 → x0 ≠ 5 → M.subgroupReward univ (tSt x0 x2 hx0 hx2) a_t = 0 := by
        intro x0 x2 hx0 hx2 hx0ne hx0ne5
        have h5 : (⟨x0, hx0⟩ : Fin 11) ≠ 5 := fun h ↦ hx0ne5 (congrArg Fin.val h)
        rw [hrew_u]; simp [tSt, a_t, pt, hx0ne, h5]
      have v5 : 100 ≤ M.optCutoffStepsGroupVal V_comp 1 univ (tSt 5 5 (by omega) (by omega)) := by
        rw [M.optCutoffStepsGroupVal_succ]
        refine le_trans ?_ (Finset.le_sup' _ (mem_univ a_t))
        simp [hrew_u, tSt, M.optCutoffStepsGroupVal_zero]
      have v4 : 50 ≤ M.optCutoffStepsGroupVal V_comp 2 univ (tSt 4 6 (by omega) (by omega)) := by
        have h := optCutoffStepsGroupVal_ge_of_detC M V_comp 1 univ _ _ a_t hs45
        rw [htSt_top 5 5 _ _ (by omega) (by omega) (by omega) (by omega),
          sum_attach_topC univ_nonempty, hrew_tSt 4 6 _ _ (by omega) (by omega),
          restrictGroupState_refl, show M.γ = 1 / 2 from S.toGeneralizedLIMDP_γ] at h
        linarith
      have v3 : 25 ≤ M.optCutoffStepsGroupVal V_comp 3 univ (tSt 3 7 (by omega) (by omega)) := by
        have h := optCutoffStepsGroupVal_ge_of_detC M V_comp 2 univ _ _ a_t hs34
        rw [htSt_top 4 6 _ _ (by omega) (by omega) (by omega) (by omega),
          sum_attach_topC univ_nonempty, hrew_tSt 3 7 _ _ (by omega) (by omega),
          restrictGroupState_refl, show M.γ = 1 / 2 from S.toGeneralizedLIMDP_γ] at h
        linarith
      have v2 :
          25 / 2 ≤ M.optCutoffStepsGroupVal V_comp 4 univ (tSt 2 8 (by omega) (by omega)) := by
        have h := optCutoffStepsGroupVal_ge_of_detC M V_comp 3 univ _ _ a_t hs23
        rw [htSt_top 3 7 _ _ (by omega) (by omega) (by omega) (by omega),
          sum_attach_topC univ_nonempty, hrew_tSt 2 8 _ _ (by omega) (by omega),
          restrictGroupState_refl, show M.γ = 1 / 2 from S.toGeneralizedLIMDP_γ] at h
        linarith
      have v1 := optCutoffStepsGroupVal_ge_of_detC M V_comp 4 univ _ _ a_t hs02
      rw [htSt_top 2 8 _ _ (by omega) (by omega) (by omega) (by omega),
        sum_attach_topC univ_nonempty, show M.γ = 1 / 2 from S.toGeneralizedLIMDP_γ] at v1
      simp only [restrictGroupState_refl] at v1 ⊢
      have hrew_nn : 0 ≤ M.subgroupReward univ s₂ a_t := by
        rw [hrew_u]; split_ifs <;> norm_num
      linarith
    let s'_f : GS (ChebyshevGrid 11) (fun _ : Fin 3 ↦ Fin 2) univ :=
      fun i ↦ if i.1 = 0 then (pt 1 0, 1) else if i.1 = 1 then (pt 5 5, 0) else (pt 8 0, 0)
    have htr_f : M.subgroupTransition univ (rGS le_rfl s₂) a_opt = PMF.pure s'_f :=
      subgroupTransition_det_stdC S fun ⟨i, _⟩ ↦ by
        fin_cases i <;>
          simp [S, limdpCor7Compl, restrictGroupState_apply, s₂, stepCor7Compl, ha0, s'_f, pt]
    have hcont0 : ∀ (q : Finset (Fin 3)) (hq : q ∈ (gDP V_comp univ s'_f).parts),
        M.optCutoffStepsGroupVal V_comp 4 q (rGS ((gDP V_comp univ s'_f).subset hq) s'_f) = 0 := by
      intro q hq
      refine optCutoffStepsGroupVal_zero_of_invC M V_comp
        (fun p s_p ↦ ∀ h0 : (0 : Fin 3) ∈ p, (s_p ⟨0, h0⟩).1 = pt 1 0 ∧ (s_p ⟨0, h0⟩).2 = 1)
        (fun p s_p a_p hp ↦ ?_) (fun p s_p a_p s'_p hp hs' r hr h0r ↦ ?_) 4 q _ ?_
      · rw [S.subgroupReward_eq_sum_pairs]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp [S, limdpCor7Compl]; split_ifs with h1 h2
        · have h0p : (0 : Fin 3) ∈ p := h1.1 ▸ i.2
          have hi : i = ⟨0, h0p⟩ := Subtype.ext h1.1
          rw [hi] at h1; exact absurd h1.2.2.2.2.1 (by simp [(hp h0p).2])
        · have h0p : (0 : Fin 3) ∈ p := h2.1 ▸ i.2
          have hi : i = ⟨0, h0p⟩ := Subtype.ext h2.1
          rw [hi] at h2
          have hx1 := (hp h0p).1
          have heq := hx1.symm.trans h2.2.2.2
          exact absurd (congrArg (fun g : ChebyshevGrid 11 ↦ g.fst.1) heq) (by decide)
        · rfl
      · rw [htr, PMF.support_pure, Set.mem_singleton_iff] at hs'; subst hs'
        have h0p : (0 : Fin 3) ∈ p := (gDP V_comp p _).subset hr h0r
        obtain ⟨hx1, hy1⟩ := hp h0p
        rw [restrictGroupState_apply]; dsimp [stepCor7Compl]
        split_ifs with hc1 hc2 <;> simp_all
      · intro h0q; rw [restrictGroupState_apply]; dsimp [s'_f]; simp
    have hrew_f : M.subgroupReward univ (rGS le_rfl s₂) a_opt = 1 := by
      rw [hrew_u]; simp [s₂, ha0, pt]
    classical
    rw [hrew_f, htr_f, Fintype.sum_eq_single s'_f fun u hu ↦ by
        rw [PMF.pure_apply_of_ne _ _ hu]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      Finset.sum_eq_zero fun q _ ↦ hcont0 q.1 q.2, mul_zero, add_zero] at hbell
    linarith
  have hcMGV_val : cMGV S° V_comp π H 0 hz (s_traj 2) (P ⊓ sP hz) P = 0 := by
    rw [S°.cutoffMismatchGroupValue_def, S°.cutoffSubValue_def]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, H]
    rw [S°.cutoffStepsVal_succ]
    simp only [ProperCutoffHorizon.toGeneral_apply, ProperCutoffStationary.act_def]
    have hact_top : partProdPMF (Θ := fun _ ↦ Bool) P
        (fun p hp ↦ π 0 p (rGS (P.subset hp) (s_traj 2))) =
        PMF.pure (M.optCutoffDetAction V_comp 4 0 univ (rGS le_rfl (s_traj 2))) :=
      partProdPMF_topC univ_nonempty (Θ := fun _ ↦ Bool) _ _ fun _ ↦ by
        simp only [π, H, M.optCutoffPolicy_apply]
    classical
    rw [hact_top, Fintype.sum_eq_single _ fun a ha ↦ by rw [PMF.pure_apply_of_ne _ _ ha]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    let a_opt := M.optCutoffDetAction V_comp 4 0 univ (rGS le_rfl (s_traj 2))
    have ha_eq : a_opt ⟨0, mem_univ 0⟩ = true := ha_true
    have hrew0 : M.cutoffSubReward hz (s_traj 2) (P ⊓ sP hz) a_opt = 0 := by
      rw [M.cutoffSubReward_def]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [S.subgroupReward_eq_sum_pairs]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp [S, limdpCor7Compl]; split_ifs with h1 h2
      · exact absurd h1.2.2.2.2.2 (by
          rw [restrictGroupAction_apply,
            show (⟨i.1, _⟩ : ↥(univ : Finset (Fin 3))) = ⟨0, mem_univ 0⟩ from Subtype.ext h1.1,
            ha_eq]
          decide)
      · exfalso
        have h01 := h2.2.2.1
        rw [restrictGroupState_apply, restrictGroupState_apply,
          show (⟨i.1, _⟩ : ↥(univ : Finset (Fin 3))) = ⟨0, mem_univ 0⟩ from Subtype.ext h2.1,
          show (⟨j.1, _⟩ : ↥(univ : Finset (Fin 3))) = ⟨2, mem_univ 2⟩ from Subtype.ext h2.2.1]
          at h01
        simp only [s_traj, s₂] at h01
        exact absurd (congrArg (fun g : ChebyshevGrid 11 ↦ g.fst.1) h01) (by decide)
      · rfl
    let s'_next : GS (ChebyshevGrid 11) (fun _ : Fin 3 ↦ Fin 2) univ := fun i ↦
      if i.1 = 0 then (pt 2 0, 0) else if i.1 = 1 then (pt 5 5, 0) else (pt 8 0, 0)
    have htr_p : M.cutoffStateTransition (s_traj 2) (P ⊓ sP hz) a_opt = PMF.pure s'_next := by
      rw [S.cutoffStateTransition_eq_subgroupTransition]
      exact subgroupTransition_det_stdC S fun ⟨i, _⟩ ↦ by
        fin_cases i <;> simp [S, limdpCor7Compl, s_traj, s₂, stepCor7Compl, ha_eq, s'_next, pt]
    have hsep_next : ¬ ∃ q ∈ (cNP V_comp (P ⊓ sP hz) s'_next).parts,
        (0 : Fin 3) ∈ q ∧ (2 : Fin 3) ∈ q := by
      rintro ⟨q, hq, h0q, h2q⟩
      rw [cutoffNextPartition_def] at hq
      obtain ⟨r, hr, hqr⟩ := Finpartition.mem_bind.1 hq
      have h0r : (0 : Fin 3) ∈ r := (gDP V_comp r _).subset hqr h0q
      have h2r : (2 : Fin 3) ∈ r := (gDP V_comp r _).subset hqr h2q
      have hz_part : z ∈ (P ⊓ sP hz).parts := hP_inf_mem
      have hrz : r = z := (P ⊓ sP hz).eq_of_mem_parts hr hz_part h0r (by decide)
      subst hrz
      have hrel := ((same_part_groupDistPartition_iff hqr h0q).1 h2q).2
      have hsep_rel : ∀ {u v : Fin 3}, Relation.EqvGen (DistStepRel V_comp
          (rGS ((P ⊓ sP hz).subset hr) s'_next)) u v → u = v := by
        intro u v huv; induction huv with
        | rel u v hstep =>
          obtain ⟨hu, hv, hd⟩ := distStepRel_iff.1 hstep
          have hu02 : u = 0 ∨ u = 2 := by simpa [z] using hu
          have hv02 : v = 0 ∨ v = 2 := by simpa [z] using hv
          rcases hu02 with rfl | rfl <;> rcases hv02 with rfl | rfl
          · rfl
          · simp [restrictGroupState_apply, s'_next, V_comp, stateDist_apply, dist_pt] at hd
            norm_num at hd
          · simp [restrictGroupState_apply, s'_next, V_comp, stateDist_apply, dist_pt] at hd
            norm_num at hd
          · rfl
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact absurd (hsep_rel hrel) (by decide)
    have hcont0 : ∑ s' : GS (ChebyshevGrid 11) (fun _ ↦ Fin 2) univ,
        (M.cutoffStateTransition (s_traj 2) (P ⊓ sP hz) a_opt s').toReal *
          cSV S° V_comp (π.toGeneral univ) hz 1 4 s' (cNP V_comp (P ⊓ sP hz) s')
            (cNP V_comp P s') = 0 := by
      rw [htr_p, Fintype.sum_eq_single s'_next fun s' hs' ↦ by
          rw [PMF.pure_apply_of_ne _ _ hs']; simp,
        PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      refine cutoffStepsVal_zero_of_invC S V_comp (π.toGeneral univ) hz
        (fun s Q ↦ 2 ≤ (s ⟨0, mem_univ 0⟩).1.fst.1 ∧
          ¬ ∃ q ∈ Q.parts, (0 : Fin 3) ∈ q ∧ (2 : Fin 3) ∈ q)
        (fun s Q a ⟨hx0, hsep⟩ ↦ ?_) (fun s Q a s' ⟨hx0, hsep⟩ hs' ↦ ?_)
        4 1 s'_next _ _ ⟨by simp [s'_next, pt], hsep_next⟩
      · rw [M.cutoffSubReward_def]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [S.subgroupReward_eq_sum_pairs]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp [S, limdpCor7Compl]; split_ifs with h1 h2
        · have hxeq := congrArg (fun g : ChebyshevGrid 11 ↦ g.fst.1) h1.2.2.2.1
          rw [restrictGroupState_apply,
            show (⟨i.1, _⟩ : ↥(univ : Finset (Fin 3))) = ⟨0, mem_univ 0⟩ from Subtype.ext h1.1]
            at hxeq
          dsimp [pt] at hxeq; omega
        · rcases mem_image.1 (mem_erase.1 q.2).2 with ⟨p, hp, hpq⟩
          exact (hsep ⟨p, hp, inter_subset_left (by rw [hpq, ← h2.1]; exact i.2),
            inter_subset_left (by rw [hpq, ← h2.2.1]; exact j.2)⟩).elim
        · rfl
      · rw [S.cutoffStateTransition_eq_subgroupTransition] at hs'
        have h0s :
            stepCor7Compl 0 (s ⟨0, mem_univ 0⟩) (a ⟨0, mem_univ 0⟩) = s' ⟨0, mem_univ 0⟩ := by
          by_contra hne
          have h0 : (M.subgroupTransition univ s a) s' = 0 := by
            rw [S.subgroupTransition_eq_prodPMF, prodPMF_apply]
            refine Finset.prod_eq_zero (mem_univ ⟨0, mem_univ 0⟩) ?_
            simp [S, limdpCor7Compl, PMF.pure_apply_of_ne _ _ (Ne.symm hne)]
          exact (PMF.mem_support_iff _ _).1 hs' h0
        refine ⟨?_, fun ⟨q, hq, h0q, h2q⟩ ↦ ?_⟩
        · rw [← h0s]; dsimp [stepCor7Compl]
          split_ifs with hc1 hc2
          · exfalso; have hx1 := congrArg (fun g : ChebyshevGrid 11 ↦ g.fst.1) hc1.1
            dsimp [pt] at hx1; omega
          · exfalso; have hx1 := congrArg (fun g : ChebyshevGrid 11 ↦ g.fst.1) hc1.1
            dsimp [pt] at hx1; omega
          · dsimp [pt]; omega
          · exact hx0
        · rw [cutoffNextPartition_def] at hq
          obtain ⟨p, hp, hqp⟩ := Finpartition.mem_bind.1 hq
          exact hsep ⟨p, hp, (gDP V_comp p _).subset hqp h0q, (gDP V_comp p _).subset hqp h2q⟩
    rw [hrew0, hcont0, mul_zero, add_zero]
  have htc0 : M.tildeRCompl (sP hz) = 0 := by
    rw [GeneralizedLIMDP.tildeRCompl_def]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    refine le_antisymm (pairRewardMax_le_of_boundC M e.1 e.2 fun _ _ _ _ ↦ ?_)
      (M.pairRewardMax_nonneg e.1 e.2)
    rw [S.toGeneralizedLIMDP_pairReward]; dsimp [S, limdpCor7Compl]
    split_ifs with h1 h2
    · exfalso; exact (mem_partComplEdges_iff.1 he).2.2
        ⟨z, mem_parts_splitPartition_of_nonempty hz ⟨0, by decide⟩,
          by simp [z, h1.1], by simp [z, h1.2.1]⟩
    · exfalso; exact (mem_partComplEdges_iff.1 he).2.2
        ⟨z, mem_parts_splitPartition_of_nonempty hz ⟨0, by decide⟩,
          by simp [z, h2.1], by simp [z, h2.2.1]⟩
    · simp
  refine ⟨S, V_exec, V_comp, H, π, univ, 2, s_traj, 2, 2, P, z, hz_mem, 0,
    StandardLIMDP.isDeterministic_iff.2 fun i s_i a_i ↦ ⟨stepCor7Compl i s_i a_i, rfl⟩,
    le_rfl, by norm_num [S, limdpCor7Compl, V_exec], by norm_num [V_exec, V_comp],
    M.isConsistentPerformancePolicy_optCutoffPolicy V_comp H, ?_, le_rfl, le_rfl,
    by norm_num [visBuffer_def, V_exec, S, limdpCor7Compl], hP_le, Or.inl rfl, ?_⟩
  · refine isGroupLocalMovementTraj_iff.2 fun t ht i ↦ ?_
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl <;> fin_cases i <;>
      simp [s_traj, s₀, s₁, s₂, stateDist_apply, dist_pt] <;> norm_num
  · change |cGV S° V_comp π H 0 hz (s_traj 2) (P ⊓ sP hz) -
        cMGV S° V_comp π H 0 hz (s_traj 2) (P ⊓ sP hz) P| >
      2 * S.γ ^ (vB V_exec S.R + 1 - 2 - 0) / (1 - S.γ) * S°.tildeRCompl (sP hz)
    rw [hcGV_val, hcMGV_val, htc0, mul_zero]; norm_num

end Cor7ComplCounterexample

end Papers.arxiv_2506_04215
