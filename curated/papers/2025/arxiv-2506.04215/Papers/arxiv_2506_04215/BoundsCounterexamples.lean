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
public import Papers.arxiv_2506_04215.StandardBounds
public import Papers.arxiv_2506_04215.GeneralizedBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples for Corollary 7 and Non-Disjoint Standard Constant `4` (`arXiv:2506.04215v1`)

Concrete finite `StandardLIMDP` counterexamples on canonical metric carriers satisfying every
standing and local assumption of `arXiv:2506.04215v1` (`S.R < V_exec`) for `## Formalization Notes`
Item 2:
- Corollary 7 (`appendix.tex:619`, `\tilde r_{\mathcal P_z}` and `appendix.tex:704`,
  `\tilde r_{\mathcal P_z}^c`);
- Standard Lemma 9 (`appendix.tex:675`), Theorem 2 (`main.tex:331-332`), and Theorem 1
  (`main.tex:322-323`) with `n`-free constant `4` for non-disjoint `IsValidExtraction`.

## Main declarations

- `Papers.arxiv_2506_04215.exists_cor7_tildeRPart_counterexample`: refutes Corollary 7 with
  `\tilde r_{\mathcal P_z}` (`appendix.tex:619`).
- `Papers.arxiv_2506_04215.exists_cor7_tildeRCompl_counterexample`: refutes Corollary 7 with
  `\tilde r_{\mathcal P_z}^c` (`appendix.tex:704`).
- `Papers.arxiv_2506_04215.exists_lemma9_nonDisjoint_const4_counterexample`,
  `exists_thm2_nonDisjoint_const4_counterexample`, `exists_thm1_nonDisjoint_const4_counterexample`:
  refute the `n`-free constant `4` in Standard Lemma 9, Theorem 2, and Theorem 1 (with `\tilde r`
  restored) for general non-disjoint `IsValidExtraction`.

## Source correspondence

- `appendix.tex:615-620, 704`: Corollary 7 counterexamples.
- `main.tex:319-333`, `appendix.tex:668-678`: non-disjoint `4` vs `2|\mathcal N|` counterexamples.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_04215
open Finset ProbabilityTheory

local instance instNonemptyChebyshevGridPosB {L : ℕ} [NeZero L] : Nonempty (ChebyshevGrid L) :=
  ⟨⟨0, 0⟩⟩

/-! ### Shared Grid, Partition, and Bellman Helpers -/

local notation "FP" => Finpartition
local notation "GS" => GroupState
local notation "GA" => GroupAction
local notation "JS" => JointState
local notation "gDP" => groupDistPartition
local notation "dP" => distPartition
local notation "sP" => splitPartition
local notation "vB" => visBuffer
local notation "cNP" => cutoffNextPartition
local notation "cSV" => GeneralizedLIMDP.cutoffStepsVal
local notation "cGV" => GeneralizedLIMDP.cutoffGroupValue
local notation "cMGV" => GeneralizedLIMDP.cutoffMismatchGroupValue
local notation "cJV" => GeneralizedLIMDP.cutoffJointValue
local notation "rGS" => restrictGroupState
local notation "rGA" => restrictGroupAction
local notation "rSt" => restrictState

private lemma pmf_eq_pure_iffB {α : Type*} {ν : PMF α} {x : α} : ν = PMF.pure x ↔ ν x = 1 := by
  refine ⟨by rintro rfl; exact PMF.pure_apply_self x, fun hx ↦ ?_⟩
  classical
  ext y; by_cases hy : y = x
  · subst hy; rw [hx, PMF.pure_apply_self]
  · have hle : ∑ z ∈ ({x, y} : Finset α), ν z ≤ ∑' z, ν z := sum_le_tsum {x, y}
    rw [PMF.pure_apply_of_ne _ _ hy]
    rw [Finset.sum_pair (Ne.symm hy), hx, ν.tsum_coe] at hle
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (by simpa))

private lemma pairRewardMax_le_of_boundB {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) (i j : N) {B : ℝ}
    (hB : ∀ s_i a_i s_j a_j, |M.pairReward i j s_i a_i s_j a_j| ≤ B) :
    M.pairRewardMax i j ≤ B := by
  rw [M.pairRewardMax_def]
  exact Finset.sup'_le Finset.univ_nonempty
    (fun q : (X × Y i) × A i × (X × Y j) × A j ↦ |M.pairReward i j q.1 q.2.1 q.2.2.1 q.2.2.2|)
    fun q _ ↦ hB q.1 q.2.1 q.2.2.1 q.2.2.2

private lemma subgroupTransition_det_std {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Finite X] {Y A : N → Type*} [∀ i, Finite (Y i)]
    (S : StandardLIMDP N X Y A) {p : Finset N} {s_p : GS X Y p} {a_p : GA A p}
    {s'_p : GS X Y p} (h : ∀ i : p, S.indepKernel i.1 (s_p i) (a_p i) = PMF.pure (s'_p i)) :
    S.toGeneralizedLIMDP.subgroupTransition p s_p a_p = PMF.pure s'_p := by
  let : Fintype X := Fintype.ofFinite X
  let : ∀ i, Fintype (Y i) := fun i ↦ Fintype.ofFinite (Y i)
  rw [S.subgroupTransition_eq_prodPMF]
  refine pmf_eq_pure_iffB.2 ?_
  rw [prodPMF_apply]
  exact Finset.prod_eq_one fun i _ ↦ by rw [h i, PMF.pure_apply_self]

private lemma optCutoffStepsGroupVal_det_const {N : Type*} [Fintype N] [DecidableEq N]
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
    M.subgroupReward p s_p a_p + M.γ * ∑ s'_p : GS X Y p,
      (M.subgroupTransition p s_p a_p s'_p).toReal *
        ∑ z ∈ (gDP V p s'_p).parts.attach,
          M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V p s'_p).subset z.2) s'_p))
    (mem_univ a₀))

private lemma optCutoffStepsGroupVal_ge_of_det {N : Type*} [Fintype N] [DecidableEq N]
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

private lemma sum_attach_top {N : Type*} [DecidableEq N] {p : Finset N} (hp : p.Nonempty)
    (f : ∀ q : Finset N, q ⊆ p → ℝ) :
    ∑ z ∈ (⊤ : Finpartition p).parts.attach, f z.1 ((⊤ : Finpartition p).subset z.2) =
      f p Subset.rfl := by
  obtain ⟨q, hq⟩ := (⊤ : Finpartition p).parts_nonempty hp.ne_empty
  have hqp : q = p := mem_singleton.1 (Finpartition.parts_top_subset p hq)
  subst q
  have hparts : (⊤ : Finpartition p).parts = {p} :=
    Subset.antisymm (Finpartition.parts_top_subset p) (singleton_subset_iff.2 hq)
  rw [Finset.sum_eq_single ⟨p, hq⟩
    (fun z _ hz ↦ (hz (Subtype.ext (mem_singleton.1 (hparts ▸ z.2)))).elim)
    (fun h ↦ (h (mem_attach _ _)).elim)]

private lemma singleton_parts_eq {N : Type*} [DecidableEq N] {X : Type*} [PseudoMetricSpace X]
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

private lemma sum_attach_singleton_gDP {N : Type*} [DecidableEq N] {X : Type*} [PseudoMetricSpace X]
    {Y : N → Type*} (V : ℝ) (i : N) (s : GS X Y {i}) (f : ∀ q : Finset N, q ⊆ {i} → ℝ) :
    ∑ z ∈ (gDP V {i} s).parts.attach, f z.1 ((gDP V {i} s).subset z.2) =
      f {i} Subset.rfl := by
  have hparts := singleton_parts_eq V i s
  have hmem : ({i} : Finset N) ∈ (gDP V {i} s).parts := by rw [hparts]; exact mem_singleton_self _
  rw [Finset.sum_eq_single ⟨{i}, hmem⟩
    (fun z _ hz ↦ (hz (Subtype.ext (mem_singleton.1 (hparts ▸ z.2)))).elim)
    (fun h ↦ (h (mem_attach _ _)).elim)]

private lemma optCutoffStepsGroupVal_zero_of_inv {N : Type*} [Fintype N] [DecidableEq N]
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
            Finset.sum_eq_zero fun z _ ↦ optCutoffStepsGroupVal_zero_of_inv M V Inv hrew hstep k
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

private lemma optCutoffStepsGroupVal_singleton_le_geom {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) (V : ℝ) (i : N) (B : ℝ)
    (hrew : ∀ s_i a_i, M.subgroupReward {i} s_i a_i ≤ B) :
    ∀ k s_i, M.optCutoffStepsGroupVal V k {i} s_i ≤ (∑ t ∈ Finset.range k, M.γ ^ t) * B
  | 0, _ => by simp
  | k + 1, s_i => by
    rw [M.optCutoffStepsGroupVal_succ]
    refine Finset.sup'_le univ_nonempty _ fun a_i _ ↦ ?_
    have hcont : ∑ s' : GS X Y {i}, (M.subgroupTransition {i} s_i a_i s').toReal *
        ∑ z ∈ (gDP V {i} s').parts.attach,
          M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V {i} s').subset z.2) s') ≤
        (∑ t ∈ Finset.range k, M.γ ^ t) * B := by
      have hbd : ∀ s' : GS X Y {i}, ∑ z ∈ (gDP V {i} s').parts.attach,
          M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V {i} s').subset z.2) s') ≤
            (∑ t ∈ Finset.range k, M.γ ^ t) * B := fun s' ↦ by
        rw [sum_attach_singleton_gDP V i s'
          fun q hq ↦ M.optCutoffStepsGroupVal V k q (rGS hq s')]
        exact optCutoffStepsGroupVal_singleton_le_geom M V i B hrew k _
      calc ∑ s' : GS X Y {i}, (M.subgroupTransition {i} s_i a_i s').toReal *
              ∑ z ∈ (gDP V {i} s').parts.attach,
                M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V {i} s').subset z.2) s')
          ≤ ∑ s' : GS X Y {i}, (M.subgroupTransition {i} s_i a_i s').toReal *
              ((∑ t ∈ Finset.range k, M.γ ^ t) * B) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hbd s') ENNReal.toReal_nonneg
        _ = (∑ t ∈ Finset.range k, M.γ ^ t) * B := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc M.subgroupReward {i} s_i a_i + M.γ * ∑ s' : GS X Y {i},
            (M.subgroupTransition {i} s_i a_i s').toReal * ∑ z ∈ (gDP V {i} s').parts.attach,
              M.optCutoffStepsGroupVal V k z.1 (rGS ((gDP V {i} s').subset z.2) s')
        ≤ B + M.γ * ((∑ t ∈ Finset.range k, M.γ ^ t) * B) :=
          add_le_add (hrew s_i a_i) (mul_le_mul_of_nonneg_left hcont M.γ_nonneg)
      _ = (1 + ∑ t ∈ Finset.range k, M.γ ^ (t + 1)) * B := by
          rw [← mul_assoc, Finset.mul_sum]; simp_rw [← pow_succ']; ring
      _ = (∑ t ∈ Finset.range (k + 1), M.γ ^ t) * B := by
          rw [Finset.sum_range_succ', pow_zero, add_comm]
/-! ### Non-Disjoint `IsValidExtraction`: Constant `4` vs. `2 |N|` Counterexamples -/

local notation "nND" => (100000 : ℕ)
local notation "LND" => (600022 : ℕ)

private def ptND (x y : ℕ) (hx : x < LND := by omega) (hy : y < LND := by omega) :
    ChebyshevGrid LND :=
  ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

private lemma dist_ptND {x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : x₁ < LND) (hy₁ : y₁ < LND) (hx₂ : x₂ < LND) (hy₂ : y₂ < LND) :
    dist (ptND x₁ y₁ hx₁ hy₁) (ptND x₂ y₂ hx₂ hy₂) = max |(x₁ : ℝ) - x₂| |(y₁ : ℝ) - y₂| := by
  rw [dist_chebyshevGrid_eq]; rfl

private def stepND (i : Fin (nND + 2)) (s_i : ChebyshevGrid LND × Fin 3) (a_i : Bool) :
    ChebyshevGrid LND × Fin 3 :=
  if i.1 = 0 then
    if s_i.2 = 1 then
      (ptND (min (s_i.1.fst.1 + 1) (LND - 1)) s_i.1.snd.1 (by omega) s_i.1.snd.2, 2)
    else if h : s_i.2 = 2 ∧ s_i.1.snd.1 < 3 then
      (ptND (min (s_i.1.fst.1 + 1) (LND - 1)) (s_i.1.snd.1 + 1) (by omega) (by omega), 2)
    else s_i
  else if i.1 = 1 then
    if s_i.2 = 1 then
      (ptND (s_i.1.fst.1 - 1) s_i.1.snd.1 (by have := s_i.1.fst.2; omega) s_i.1.snd.2, 2)
    else if h : s_i.2 = 2 ∧ s_i.1.snd.1 < 3 then
      (ptND (s_i.1.fst.1 - 1) (s_i.1.snd.1 + 1) (by have := s_i.1.fst.2; omega) (by omega), 2)
    else s_i
  else
    if s_i.2 = 0 then
      if a_i then
        (ptND s_i.1.fst.1 (min (s_i.1.snd.1 + 1) (LND - 1)) s_i.1.fst.2 (by omega), 1)
      else (s_i.1, 2)
    else s_i

private def limdpND :
    StandardLIMDP (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) (fun _ ↦ Bool) where
  R := 0
  R_nonneg := le_rfl
  γ := 1 / 6
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward i j s_i a_i s_j _ :=
    if i.1 = 0 ∧ j.1 = 1 ∧ s_i.1 = s_j.1 ∧ s_i.2 = 2 ∧ s_j.2 = 2 then 2000
    else if 2 ≤ i.1 ∧ i = j ∧ s_i.1 = s_j.1 ∧ ((s_i.2 = 0 ∧ a_i = true) ∨ s_i.2 = 1) then 1
    else 0
  reward_local _ _ s_i _ s_j _ hd := by
    rw [stateDist_apply] at hd
    split_ifs with h1 h2
    · rw [h1.2.2.1, dist_self] at hd; exact (lt_irrefl 0 hd).elim
    · rw [h2.2.2.1, dist_self] at hd; exact (lt_irrefl 0 hd).elim
    · rfl
  indepKernel i s_i a_i := PMF.pure (stepND i s_i a_i)
  speed_limit i s_i a_i s'_i hd := by
    rw [PMF.pure_apply]; split_ifs with heq
    · subst heq; rw [stateDist_apply] at hd; refine (not_le_of_gt hd ?_).elim
      have hunit : ∀ {a b : ℕ}, a ≤ b + 1 → b ≤ a + 1 → |(a : ℝ) - b| ≤ 1 := fun {a b} h1 h2 ↦ by
        have h1' : (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast h1
        have h2' : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast h2
        rw [abs_le]; constructor <;> linarith
      have hx := s_i.1.fst.2; have hy := s_i.1.snd.2
      dsimp [stepND]
      split_ifs <;>
        first
        | (rw [dist_self]; exact zero_le_one)
        | (rw [dist_chebyshevGrid_eq]; dsimp [ptND]
           exact max_le (hunit (by omega) (by omega)) (hunit (by omega) (by omega)))
    · rfl

private def s0ND : JS (ChebyshevGrid LND) (fun _ : Fin (nND + 2) ↦ Fin 3) := fun i ↦
  if i.1 < 2 then (ptND 0 0, 0) else (ptND (6 * i.1) 5 (by omega) (by omega), 0)

private def s1DeadND : JS (ChebyshevGrid LND) (fun _ : Fin (nND + 2) ↦ Fin 3) := fun i ↦
  if i.1 < 2 then (ptND 0 0, 0) else (ptND (6 * i.1) 5 (by omega) (by omega), 2)

private def bStateND (k : Fin (nND + 2)) (hk : 2 ≤ k.1) :
    GS (ChebyshevGrid LND) (fun _ : Fin (nND + 2) ↦ Fin 3) {0, 1, k} := fun i ↦
  if i.1 = 0 then (ptND (6 * k.1 - 4) 0 (by omega) (by omega), 1)
  else if i.1 = 1 then (ptND (6 * k.1 + 4) 0 (by omega) (by omega), 1)
  else (ptND (6 * k.1) 5 (by omega) (by omega), 0)

private lemma bStateND_valid_exec (k : Fin (nND + 2)) (hk : 2 ≤ k.1) :
    ({k} : Finset (Fin (nND + 2))) ∈ (gDP 4 {0, 1, k} (bStateND k hk)).parts := by
  have hk0 : k ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hk1 : k ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  obtain ⟨r, hr, hkr⟩ := (gDP 4 {0, 1, k} (bStateND k hk)).exists_mem
    (by simp : k ∈ ({0, 1, k} : Finset _))
  have hsingle : ∀ j ∈ r, j = k := by
    intro j hjr
    have hrel := ((same_part_groupDistPartition_iff hr hkr).1 hjr).2
    have heqv : ∀ {u v : Fin (nND + 2)},
        Relation.EqvGen (DistStepRel 4 (bStateND k hk)) u v → (u = k ↔ v = k) := by
      intro u v huv; induction huv with
      | rel u v hstep =>
        obtain ⟨hu, hv, hd⟩ := distStepRel_iff.1 hstep
        have hd_k : ∀ {w : Fin (nND + 2)} (hw : w ∈ ({0, 1, k} : Finset _)), w ≠ k →
            ¬ stateDist (bStateND k hk ⟨w, hw⟩) (bStateND k hk ⟨k, by simp⟩) ≤ 4 := by
          intro w hw hwk hle
          have hw01 : w = 0 ∨ w = 1 := by
            rcases mem_insert.1 hw with rfl | hw'
            · exact Or.inl rfl
            · rcases mem_insert.1 hw' with rfl | hw''
              · exact Or.inr rfl
              · exact (hwk (mem_singleton.1 hw'')).elim
          rcases hw01 with rfl | rfl <;>
            · simp only [bStateND, hk0, hk1, one_ne_zero, ↓reduceIte, stateDist_apply,
                dist_ptND] at hle
              have := (le_max_right _ _).trans hle
              norm_num at this
        refine ⟨fun huk ↦ ?_, fun hvk ↦ ?_⟩
        · subst huk; by_contra hvk
          exact hd_k hv hvk ((stateDist_comm _ _).trans_le hd)
        · subst hvk; by_contra huk
          exact hd_k hu huk hd
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (heqv hrel).1 rfl
  have hr_eq : r = {k} :=
    Subset.antisymm (fun j hj ↦ mem_singleton.2 (hsingle j hj)) (singleton_subset_iff.2 hkr)
  exact hr_eq ▸ hr

private lemma bStateND_valid_comp (k : Fin (nND + 2)) (hk : 2 ≤ k.1) :
    (⊤ : Finpartition ({0, 1, k} : Finset (Fin (nND + 2)))) ≤ gDP 5 {0, 1, k} (bStateND k hk) := by
  have hk0 : k ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hk1 : k ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  intro q hq
  obtain rfl : q = {0, 1, k} := mem_singleton.1 (Finpartition.parts_top_subset _ hq)
  obtain ⟨r, hr, hkr⟩ := (gDP 5 {0, 1, k} (bStateND k hk)).exists_mem
    (by simp : k ∈ ({0, 1, k} : Finset _))
  have h0r : (0 : Fin (nND + 2)) ∈ r := same_part_of_stateDist_le hr hkr (by simp) (by
    simp only [bStateND, hk0, hk1, ↓reduceIte, stateDist_apply, dist_ptND,
      Nat.cast_sub (by omega : 4 ≤ 6 * k.1)]
    push_cast; norm_num)
  have h1r : (1 : Fin (nND + 2)) ∈ r := same_part_of_stateDist_le hr hkr (by simp) (by
    simp only [bStateND, hk0, hk1, one_ne_zero, ↓reduceIte, stateDist_apply, dist_ptND]
    push_cast; norm_num)
  refine ⟨r, hr, fun j hj ↦ ?_⟩
  rcases mem_insert.1 hj with rfl | hj'
  · exact h0r
  · rcases mem_insert.1 hj' with rfl | hj''
    · exact h1r
    · rw [mem_singleton.1 hj'']; exact hkr

private noncomputable def rhoND :
    ExtractionStrategy (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) 5 :=
  fun z H s_z ↦
    if h : ∃ (k : Fin (nND + 2)) (hk : k ∈ z), 2 ≤ k.1 ∧ z = {k} ∧ s_z ⟨k, hk⟩ = s0ND k then
      PMF.pure ⟨{0, 1, h.choose}, bStateND h.choose h.choose_spec.2.1,
        bStateND_valid_comp h.choose h.choose_spec.2.1⟩
    else trivialExtraction 5 z H s_z

private lemma bStateND_self (k : Fin (nND + 2)) (hk : 2 ≤ k.1)
    (hk_mem : k ∈ ({0, 1, k} : Finset (Fin (nND + 2)))) :
    bStateND k hk ⟨k, hk_mem⟩ = s0ND k := by
  have hk0 : k ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hk1 : k ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hlt2 : ¬ k.1 < 2 := by omega
  dsimp only [bStateND, s0ND]
  simp only [hk0, hk1, hlt2, ↓reduceIte]

private lemma isValidExtraction_rhoND :
    IsValidExtraction 4 5 (fun _ ↦ Bool) rhoND := by
  rw [isValidExtraction_iff]
  intro t τ z hz b hb
  by_cases hex : ∃ (k : Fin (nND + 2)) (hk : k ∈ z),
      2 ≤ k.1 ∧ z = {k} ∧ restrictState z τ.currentState ⟨k, hk⟩ = s0ND k
  · have hrho : rhoND z (infoHistory 4 τ z) (restrictState z τ.currentState) =
        PMF.pure ⟨{0, 1, hex.choose}, bStateND hex.choose hex.choose_spec.2.1,
          bStateND_valid_comp hex.choose hex.choose_spec.2.1⟩ := by
      dsimp only [rhoND]; exact dite_eq_left hex
    rw [hrho, PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    obtain ⟨hk, hk2, hzk, hsk⟩ := hex.choose_spec
    have hsub : z ⊆ ({0, 1, hex.choose} : Finset _) := by
      intro x hx
      have hx_eq : x = hex.choose := mem_singleton.1 (hzk ▸ hx)
      rw [hx_eq]; simp
    refine ⟨hsub, ?_, ?_⟩
    · exact Eq.subst
        (motive := fun S ↦ S ∈ (gDP 4 {0, 1, hex.choose} (bStateND hex.choose hk2)).parts)
        hzk.symm (bStateND_valid_exec hex.choose hk2)
    · funext ⟨i, hi⟩
      have hik : i = hex.choose := mem_singleton.1 (hzk ▸ hi)
      subst hik
      rw [restrictGroupState_apply]
      exact (bStateND_self hex.choose hk2 (hsub hi)).trans hsk.symm
  · have hrho : rhoND z (infoHistory 4 τ z) (restrictState z τ.currentState) =
        trivialExtraction 5 z (infoHistory 4 τ z) (restrictState z τ.currentState) := by
      dsimp only [rhoND]; exact dite_eq_right hex
    rw [hrho] at hb
    exact (isValidExtraction_iff.1
      (isValidExtraction_trivialExtraction (by norm_num : (4 : ℝ) ≤ 5) (fun _ ↦ Bool)))
      t τ hz b hb

private lemma parts_gDP_s0_like (V : ℝ) (hV : V ≤ 5)
    (s : JS (ChebyshevGrid LND) (fun _ : Fin (nND + 2) ↦ Fin 3))
    (hs01 : s 0 = (ptND 0 0, s 0 |>.2)) (hs1 : s 1 = (ptND 0 0, s 1 |>.2))
    (hsk : ∀ k : Fin (nND + 2), 2 ≤ k.1 → s k = (ptND (6 * k.1) 5 (by omega) (by omega), (s k).2))
    (h01V : 0 ≤ V) :
    (gDP V univ (rSt univ s)).parts =
      insert ({0, 1} : Finset (Fin (nND + 2)))
        ((univ.filter fun k : Fin (nND + 2) ↦ 2 ≤ k.1).image singleton) := by
  have hd_ge6 : ∀ i j : Fin (nND + 2), ¬ (i.1 < 2 ∧ j.1 < 2) → i ≠ j →
      V < stateDist (s i) (s j) := by
    intro i j hnot hij
    have hgt5 : ∀ a b : Fin (nND + 2), 2 ≤ a.1 → a ≠ b → 5 < stateDist (s a) (s b) := by
      intro a b ha hab
      rw [hsk a ha, stateDist_apply]
      by_cases hb : b.1 < 2
      · have hb01 : b = 0 ∨ b = 1 := (by omega : b.1 = 0 ∨ b.1 = 1).elim
          (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr (Fin.ext h))
        rcases hb01 with rfl | rfl <;> [rw [hs01]; rw [hs1]] <;> (
          dsimp only; rw [dist_ptND]
          simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, sub_zero]
          have : (2 : ℝ) ≤ a.1 := by exact_mod_cast ha
          exact lt_max_of_lt_left (by linarith [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * a.1)]))
      · rw [hsk b (by omega)]; dsimp only; rw [dist_ptND]
        have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
        have : (6 : ℝ) ≤ |6 * (a.1 : ℝ) - 6 * (b.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hba : ((a.1 : ℝ) + 1) ≤ b.1 := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have hab' : ((b.1 : ℝ) + 1) ≤ a.1 := by exact_mod_cast hlt
            rw [abs_of_pos (by linarith)]; linarith
        exact lt_max_of_lt_left (by push_cast; linarith)
    by_cases hi : 2 ≤ i.1
    · exact lt_of_le_of_lt hV (hgt5 i j hi hij)
    · rw [stateDist_comm]; exact lt_of_le_of_lt hV (hgt5 j i (by omega) hij.symm)
  have h01_mem : ({0, 1} : Finset (Fin (nND + 2))) ∈ (gDP V univ (rSt univ s)).parts := by
    obtain ⟨r, hr, h0r⟩ := (gDP V univ (rSt univ s)).exists_mem (mem_univ (0 : Fin (nND + 2)))
    have h1r : (1 : Fin (nND + 2)) ∈ r := same_part_of_stateDist_le hr h0r (mem_univ 1) (by
      rw [restrictState_apply, restrictState_apply, stateDist_apply, hs01, hs1]
      dsimp only; rw [dist_self]; exact h01V)
    have hr_sub : r ⊆ {0, 1} := by
      intro j hjr
      have hrel := ((same_part_groupDistPartition_iff hr h0r).1 hjr).2
      have hlt2 : ∀ {u v : Fin (nND + 2)},
          Relation.EqvGen (DistStepRel V (rSt univ s)) u v → (u.1 < 2 ↔ v.1 < 2) := by
        intro u v huv; induction huv with
        | rel u v hstep =>
          obtain ⟨_, _, hd⟩ := distStepRel_iff.1 hstep
          by_cases hu : u.1 < 2 <;> by_cases hv : v.1 < 2
          · simp [hu, hv]
          · exact absurd hd (not_le_of_gt (by
              simpa [restrictState_apply] using hd_ge6 u v (fun h ↦ hv h.2) (fun h ↦ hv (h ▸ hu))))
          · exact absurd hd (not_le_of_gt (by
              simpa [restrictState_apply] using hd_ge6 u v (fun h ↦ hu h.1) (fun h ↦ hu (h ▸ hv))))
          · simp [hu, hv]
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      have hj2 : j.1 < 2 := (hlt2 hrel).1 (by decide)
      rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h | h <;> simp [Fin.ext_iff, h]
    have hreq : r = {0, 1} := Subset.antisymm hr_sub fun j hj ↦ by
      rcases mem_insert.1 hj with rfl | hj1
      · exact h0r
      · rw [mem_singleton.1 hj1]; exact h1r
    rwa [← hreq]
  have hk_mem : ∀ k : Fin (nND + 2), 2 ≤ k.1 →
      ({k} : Finset (Fin (nND + 2))) ∈ (gDP V univ (rSt univ s)).parts := by
    intro k hk
    obtain ⟨r, hr, hkr⟩ := (gDP V univ (rSt univ s)).exists_mem (mem_univ k)
    have hr_sub : r ⊆ {k} := by
      intro j hjr
      have hrel := ((same_part_groupDistPartition_iff hr hkr).1 hjr).2
      have heq : ∀ {u v : Fin (nND + 2)},
          Relation.EqvGen (DistStepRel V (rSt univ s)) u v → (u = k ↔ v = k) := by
        intro u v huv; induction huv with
        | rel u v hstep =>
          obtain ⟨_, _, hd⟩ := distStepRel_iff.1 hstep
          refine ⟨fun huk ↦ ?_, fun hvk ↦ ?_⟩
          · subst huk; by_contra hvk
            exact not_lt_of_ge hd (by
              simpa [restrictState_apply] using hd_ge6 u v (fun h ↦ absurd hk (not_le_of_gt h.1))
                (Ne.symm hvk))
          · subst hvk; by_contra huk
            exact not_lt_of_ge hd (by
              simpa [restrictState_apply] using hd_ge6 u v (fun h ↦ absurd hk (not_le_of_gt h.2))
                huk)
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact mem_singleton.2 ((heq hrel).1 rfl)
    have hreq : r = {k} := Subset.antisymm hr_sub (singleton_subset_iff.2 hkr)
    rwa [← hreq]
  ext p; simp only [mem_insert, Finset.mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro hp
    obtain ⟨i, hip⟩ := (gDP V univ (rSt univ s)).nonempty_of_mem_parts hp
    by_cases hi2 : i.1 < 2
    · have hi01 : i ∈ ({0, 1} : Finset _) := by
        have h01 : i = 0 ∨ i = 1 := by
          have : i.1 = 0 ∨ i.1 = 1 := by omega
          rcases this with h | h <;> [left; right] <;> exact Fin.ext h
        rcases h01 with rfl | rfl <;> simp
      exact Or.inl ((gDP V univ (rSt univ s)).eq_of_mem_parts hp h01_mem hip hi01)
    · have hik : 2 ≤ i.1 := by omega
      exact Or.inr ⟨i, hik, ((gDP V univ (rSt univ s)).eq_of_mem_parts hp
        (hk_mem i hik) hip (mem_singleton_self i)).symm⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact h01_mem
    · exact hk_mem k hk

private lemma sum_parts_gDP_s0_like (V : ℝ) (hV0 : 0 ≤ V) (hV5 : V ≤ 5)
    (s : JS (ChebyshevGrid LND) (fun _ : Fin (nND + 2) ↦ Fin 3))
    (hs01 : s 0 = (ptND 0 0, (s 0).2)) (hs1 : s 1 = (ptND 0 0, (s 1).2))
    (hsk : ∀ k : Fin (nND + 2), 2 ≤ k.1 →
      s k = (ptND (6 * k.1) 5 (by omega) (by omega), (s k).2))
    (f : Finset (Fin (nND + 2)) → ℝ) :
    ∑ p ∈ (gDP V univ (rSt univ s)).parts.attach, f p.1 =
      f {0, 1} + ∑ k ∈ univ.filter (fun k : Fin (nND + 2) ↦ 2 ≤ k.1), f {k} := by
  have hparts := parts_gDP_s0_like V hV5 s hs01 hs1 hsk hV0
  rw [Finset.sum_attach (gDP V univ (rSt univ s)).parts f, hparts,
    Finset.sum_insert (fun hmem ↦ by
      rcases Finset.mem_image.1 hmem with ⟨k, _, hk⟩
      have h0 : (0 : Fin (nND + 2)) ∈ ({k} : Finset _) := hk ▸ by simp
      have h1 : (1 : Fin (nND + 2)) ∈ ({k} : Finset _) := hk ▸ by simp
      rw [mem_singleton] at h0 h1; exact absurd (h0.trans h1.symm) (by decide)),
    Finset.sum_image (fun _ _ _ _ hab ↦ Finset.singleton_injective hab)]

private lemma card_filter_ge2_ND :
    (univ.filter fun k : Fin (nND + 2) ↦ 2 ≤ k.1).card = nND := by
  have hsplit : univ.filter (fun k : Fin (nND + 2) ↦ 2 ≤ k.1) =
      univ \ ({0, 1} : Finset (Fin (nND + 2))) := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton,
      Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
  rw [hsplit, Finset.card_sdiff, Finset.inter_eq_left.2 (subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_pair (by decide)]

private lemma tildeR_limdpND_le : limdpND.toGeneralizedLIMDP.tildeR ≤ nND + 2000 := by
  let S := limdpND; let M := S.toGeneralizedLIMDP
  rw [M.tildeR_def]
  have h01 : M.pairRewardMax 0 1 ≤ 2000 := pairRewardMax_le_of_boundB M 0 1 fun _ _ _ _ ↦ by
    rw [S.toGeneralizedLIMDP_pairReward]; dsimp [S, limdpND]; split_ifs <;> norm_num
  have hkk : ∀ k : Fin (nND + 2), 2 ≤ k.1 → M.pairRewardMax k k ≤ 1 := fun k hk ↦
    pairRewardMax_le_of_boundB M k k fun _ _ _ _ ↦ by
      rw [S.toGeneralizedLIMDP_pairReward]; dsimp [S, limdpND]
      split_ifs with h1 <;> [omega; norm_num; norm_num]
  have hzero : ∀ i j : Fin (nND + 2), ¬ (i = 0 ∧ j = 1) → ¬ (2 ≤ i.1 ∧ i = j) →
      M.pairRewardMax i j ≤ 0 := fun i j h01' hkk' ↦
    pairRewardMax_le_of_boundB M i j fun _ _ _ _ ↦ by
      rw [S.toGeneralizedLIMDP_pairReward]; dsimp [S, limdpND]; split_ifs with hc1 hc2
      · exact (h01' ⟨Fin.ext hc1.1, Fin.ext hc1.2.1⟩).elim
      · exact (hkk' ⟨hc2.1, hc2.2.1⟩).elim
      · norm_num
  have hrow0 : ∑ j : Fin (nND + 2), M.pairRewardMax 0 j ≤ 2000 :=
    (Finset.sum_le_sum fun j _ ↦ show M.pairRewardMax 0 j ≤ if j = 1 then 2000 else 0 by
      split_ifs with hj1
      · exact hj1 ▸ h01
      · exact hzero 0 j (fun h ↦ hj1 h.2) (by simp)).trans_eq (by simp)
  have hrow1 : ∑ j : Fin (nND + 2), M.pairRewardMax 1 j ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ hzero 1 j (fun h ↦ absurd h.1 (by decide)) (by simp)
  have hrowk : ∀ k : Fin (nND + 2), 2 ≤ k.1 → ∑ j : Fin (nND + 2), M.pairRewardMax k j ≤ 1 :=
    fun k hk ↦ (Finset.sum_le_sum fun j _ ↦ show M.pairRewardMax k j ≤ if k = j then 1 else 0 by
      split_ifs with hkj
      · exact hkj ▸ hkk k hk
      · exact hzero k j (fun h ↦ by have := congrArg Fin.val h.1; simp at this; omega)
          (fun h ↦ hkj h.2)).trans_eq (by simp)
  have hu : (univ : Finset (Fin (nND + 2))) =
      insert 0 (insert 1 (univ.filter fun k : Fin (nND + 2) ↦ 2 ≤ k.1)) := by
    ext i; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff, Fin.ext_iff,
      Fin.val_zero, Fin.val_one]; omega
  nth_rw 1 [hu]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hsum_ge2 : (∑ k ∈ univ.filter (fun k : Fin (nND + 2) ↦ 2 ≤ k.1),
      ∑ j : Fin (nND + 2), M.pairRewardMax k j) ≤ nND :=
    (Finset.sum_le_sum fun k hk ↦ hrowk k (mem_filter.1 hk).2).trans_eq
      (by simp [card_filter_ge2_ND])
  linarith

private lemma optJointValue_s0ND_ge :
    (nND : ℝ) * (6 / 5) ≤ limdpND.toGeneralizedLIMDP.optJointValue s0ND := by
  let S := limdpND; let M := S.toGeneralizedLIMDP
  let π_opt : StationaryPolicy (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3)
      (fun _ ↦ Bool) := fun _ ↦ PMF.pure (fun _ ↦ true)
  let s1Star : JS (ChebyshevGrid LND) (fun _ : Fin (nND + 2) ↦ Fin 3) := fun i ↦
    if i.1 < 2 then (ptND 0 0, 0) else (ptND (6 * i.1) 6 (by omega) (by omega), 1)
  have htr_s0 : M.jointTransition s0ND (fun _ ↦ true) = PMF.pure s1Star := by
    rw [S.jointTransition_eq_prodPMF]; refine pmf_eq_pure_iffB.2 ?_; rw [prodPMF_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    change PMF.pure (stepND i (s0ND i) true) (s1Star i) = 1
    rw [show stepND i (s0ND i) true = s1Star i by
      dsimp [stepND, s0ND, s1Star]
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · by_cases hi1 : i.1 = 1 <;>
          [simp [hi1]; simp [hi0, hi1, show ¬ i.1 < 2 by omega, ptND]], PMF.pure_apply_self]
  have htr_s1 : M.jointTransition s1Star (fun _ ↦ true) = PMF.pure s1Star := by
    rw [S.jointTransition_eq_prodPMF]; refine pmf_eq_pure_iffB.2 ?_; rw [prodPMF_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    change PMF.pure (stepND i (s1Star i) true) (s1Star i) = 1
    rw [show stepND i (s1Star i) true = s1Star i by
      dsimp [stepND, s1Star]
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · by_cases hi1 : i.1 = 1 <;> [simp [hi1]; simp [hi0, hi1, show ¬ i.1 < 2 by omega]],
      PMF.pure_apply_self]
  have hrew_sum : ∀ (u : JS (ChebyshevGrid LND) (fun _ ↦ Fin 3))
      (hu0 : (u 0).2 = 0) (huk : ∀ k : Fin (nND + 2), 2 ≤ k.1 → (u k).2 = 0 ∨ (u k).2 = 1),
      M.jointReward u (fun _ ↦ true) = nND := by
    intro u hu0 huk
    rw [S.jointReward_eq_sum_pairs]
    have hdiag : ∀ i : Fin (nND + 2),
        (∑ j : Fin (nND + 2), S.pairReward i j (u i) true (u j) true) =
          if 2 ≤ i.1 then 1 else 0 := fun i ↦ by
      by_cases hi2 : 2 ≤ i.1
      · simp only [hi2, ↓reduceIte]
        rw [Fintype.sum_eq_single i fun j hj ↦ by
          dsimp [S, limdpND]; split_ifs with hc1 hc2
          · omega
          · exact (hj hc2.2.1.symm).elim
          · rfl]
        dsimp [S, limdpND]
        split_ifs <;> simp_all
      · simp only [hi2, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp [S, limdpND]; split_ifs with hc1 hc2
        · have h0 : i = 0 := Fin.ext hc1.1
          rw [h0] at hc1; rw [hu0] at hc1; exact absurd hc1.2.2.2.1 (by decide)
        · omega
        · rfl
    simp_rw [hdiag, ← Finset.sum_filter (p := fun i : Fin (nND + 2) ↦ 2 ≤ i.1)]
    simp [card_filter_ge2_ND]
  have hbell : ∀ u, M.stationaryValue π_opt u =
      M.jointReward u (fun _ ↦ true) +
        (1 / 6 : ℝ) * ∑ s', (M.jointTransition u (fun _ ↦ true) s').toReal *
          M.stationaryValue π_opt s' := by
    intro u; classical
    have hb := congrFun (randPolicyBellmanOp_randPolicyValue M.jointTransition M.jointReward
      M.γ_nonneg M.γ_lt_one π_opt).symm u
    rw [← M.stationaryValue_def, randPolicyBellmanOp_apply,
      Fintype.sum_eq_single (fun _ ↦ true) fun _ h ↦ by simp [π_opt, PMF.pure_apply_of_ne _ _ h],
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, bellmanActionVal_def,
      S.toGeneralizedLIMDP_γ] at hb
    exact hb
  have hv1 : M.stationaryValue π_opt s1Star = nND * (6 / 5) := by
    have hb := hbell s1Star
    rw [htr_s1,
      Fintype.sum_eq_single s1Star fun s' hs' ↦ by rw [PMF.pure_apply_of_ne _ _ hs']; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      hrew_sum s1Star (by simp [s1Star]) (fun k hk ↦ Or.inr (by
        have hlt : ¬ k.1 < 2 := by omega
        simp only [s1Star, hlt, ↓reduceIte]))]
      at hb
    linarith
  have hv0 : M.stationaryValue π_opt s0ND = nND * (6 / 5) := by
    have hb := hbell s0ND
    rw [htr_s0,
      Fintype.sum_eq_single s1Star fun s' hs' ↦ by rw [PMF.pure_apply_of_ne _ _ hs']; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hv1,
      hrew_sum s0ND (by simp [s0ND]) (fun k hk ↦ Or.inl (by
        have hlt : ¬ k.1 < 2 := by omega
        simp only [s0ND, hlt, ↓reduceIte]))]
      at hb
    linarith
  linarith [M.nonMarkovValue_le_optJointValue (NonMarkovPolicy.ofStationary π_opt) s0ND,
    congrFun (M.nonMarkovValue_ofStationary π_opt) s0ND, hv0]

private lemma optCutoffDetAction_bStateND_false (k : Fin (nND + 2)) (hk : 2 ≤ k.1) :
    limdpND.toGeneralizedLIMDP.optCutoffDetAction 5 4 0 {0, 1, k} (bStateND k hk) ⟨k, by simp⟩ =
      false := by
  let S := limdpND; let M := S.toGeneralizedLIMDP
  let p : Finset (Fin (nND + 2)) := {0, 1, k}
  have hk0 : k ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hk1 : k ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have htr : ∀ (s_p : GS (ChebyshevGrid LND) (fun _ ↦ Fin 3) p)
      (a_p : GA (fun _ ↦ Bool) p),
      M.subgroupTransition p s_p a_p =
        PMF.pure (fun i : p ↦ stepND i.1 (s_p i) (a_p i)) := fun _ _ ↦
    subgroupTransition_det_std S fun _ ↦ rfl
  have hsum_p : ∀ (f : p → ℝ), (∑ i : p, f i) =
      f ⟨0, by simp [p]⟩ + f ⟨1, by simp [p]⟩ + f ⟨k, by simp [p]⟩ := fun f ↦ by
    have hu : (univ : Finset p) =
      insert ⟨0, by simp [p]⟩ (insert ⟨1, by simp [p]⟩ {⟨k, by simp [p]⟩}) := by
      ext ⟨i, hi⟩; simp only [mem_univ, mem_insert, mem_singleton, Subtype.ext_iff, true_iff]
      simpa [p] using hi
    rw [hu, Finset.sum_insert (by simp [Subtype.ext_iff, hk0.symm]),
      Finset.sum_insert (by simp [Subtype.ext_iff, hk1.symm]), Finset.sum_singleton, add_assoc]
  have hrew_p : ∀ (u : GS (ChebyshevGrid LND) (fun _ ↦ Fin 3) p)
      (a_p : GA (fun _ ↦ Bool) p), M.subgroupReward p u a_p =
        (if (u ⟨0, by simp [p]⟩).1 = (u ⟨1, by simp [p]⟩).1 ∧
            (u ⟨0, by simp [p]⟩).2 = 2 ∧ (u ⟨1, by simp [p]⟩).2 = 2 then 2000 else 0) +
        (if (u ⟨k, by simp [p]⟩).2 = 0 ∧ a_p ⟨k, by simp [p]⟩ = true ∨
            (u ⟨k, by simp [p]⟩).2 = 1 then 1 else 0) := by
    intro u a_p; rw [S.subgroupReward_eq_sum_pairs, hsum_p]; simp only [hsum_p]
    dsimp [S, limdpND]
    have hkn0 : k.1 ≠ 0 := by omega
    have hkn1 : k.1 ≠ 1 := by omega
    simp only [hkn0, hkn1, hk, hk0, hk1, false_and, true_and, and_self, ↓reduceIte]
    ring
  let mkP (x0 y0 : ℕ) (z0 : Fin 3) (x1 y1 : ℕ) (z1 : Fin 3) (yk : ℕ) (zk : Fin 3)
      (hx0 : x0 < LND := by omega) (hy0 : y0 < LND := by omega)
      (hx1 : x1 < LND := by omega) (hy1 : y1 < LND := by omega)
      (hyk : yk < LND := by omega) : GS (ChebyshevGrid LND) (fun _ ↦ Fin 3) p := fun i ↦
    if i.1 = 0 then (ptND x0 y0 hx0 hy0, z0)
    else if i.1 = 1 then (ptND x1 y1 hx1 hy1, z1)
    else (ptND (6 * k.1) yk (by omega) hyk, zk)
  have htop_p : ∀ (x0 y0 x1 y1 : ℕ) (z0 z1 zk : Fin 3)
      (hx0 : x0 < LND) (hy0 : y0 < LND) (hx1 : x1 < LND) (hy1 : y1 < LND),
      |(x0 : ℝ) - 6 * k.1| ≤ 5 → |(y0 : ℝ) - 5| ≤ 5 →
      |(x1 : ℝ) - 6 * k.1| ≤ 5 → |(y1 : ℝ) - 5| ≤ 5 →
      gDP 5 p (mkP x0 y0 z0 x1 y1 z1 5 zk hx0 hy0 hx1 hy1) = ⊤ := by
    intro x0 y0 x1 y1 z0 z1 zk hx0 hy0 hx1 hy1 hdx0 hdy0 hdx1 hdy1
    refine le_antisymm le_top fun q hq ↦ ?_
    obtain rfl : q = p := mem_singleton.1 (Finpartition.parts_top_subset p hq)
    obtain ⟨r, hr, hkr⟩ :=
      (gDP 5 p (mkP x0 y0 z0 x1 y1 z1 5 zk hx0 hy0 hx1 hy1)).exists_mem (by simp [p] : k ∈ p)
    have h0r : (0 : Fin (nND + 2)) ∈ r := same_part_of_stateDist_le hr hkr (by simp [p]) (by
      dsimp [mkP]
      simp only [hk0, hk1, ↓reduceIte, stateDist_apply, dist_ptND]
      exact max_le (by simpa [abs_sub_comm] using hdx0) (by simpa [abs_sub_comm] using hdy0))
    have h1r : (1 : Fin (nND + 2)) ∈ r := same_part_of_stateDist_le hr hkr (by simp [p]) (by
      dsimp [mkP]
      simp only [hk0, hk1, ↓reduceIte, stateDist_apply, dist_ptND]
      exact max_le (by simpa [abs_sub_comm] using hdx1) (by simpa [abs_sub_comm] using hdy1))
    refine ⟨r, hr, fun j hj ↦ ?_⟩
    rcases mem_insert.1 hj with rfl | hj'
    · exact h0r
    · rcases mem_insert.1 hj' with rfl | hj''
      · exact h1r
      · rw [mem_singleton.1 hj'']; exact hkr
  have hge_2000 : 2000 / 1296 ≤ M.optCutoffStepsGroupVal 5 5 p (bStateND k hk) := by
    let s₁ := mkP (6 * k.1 - 3) 0 2 (6 * k.1 + 3) 0 2 5 2
    let s₂ := mkP (6 * k.1 - 2) 1 2 (6 * k.1 + 2) 1 2 5 2
    let s₃ := mkP (6 * k.1 - 1) 2 2 (6 * k.1 + 1) 2 2 5 2
    let s₄ := mkP (6 * k.1) 3 2 (6 * k.1) 3 2 5 2
    let a_f : GA (fun _ ↦ Bool) p := fun _ ↦ false
    have hkn0 : k.1 ≠ 0 := by omega
    have hkn1 : k.1 ≠ 1 := by omega
    have hstep0 : ∀ {x y x' : ℕ} (hx : x < LND) (hy0 : y < LND) (hx' : x' < LND)
        (hy' : y + 1 < LND), y < 3 → x' = x + 1 → ∀ a,
        stepND 0 (ptND x y hx hy0, 2) a = (ptND x' (y + 1) hx' hy', 2) :=
      fun hx hy0 hx' hy' hy hex _ ↦ by
        dsimp only [stepND]
        rw [ite_eq_left (Fin.val_zero _), ite_eq_right (by decide)]
        split_ifs with h
        · refine Prod.ext (ChebyshevGrid.ext (Fin.ext ?_) (Fin.ext rfl)) rfl
          dsimp only [ptND]; omega
        · dsimp only [ptND] at h; exact (h ⟨rfl, hy⟩).elim
    have hstep1 : ∀ {x y : ℕ} (hx : x < LND) (hy0 : y < LND) (hx' : x - 1 < LND)
        (hy' : y + 1 < LND), y < 3 → ∀ a,
        stepND 1 (ptND x y hx hy0, 2) a = (ptND (x - 1) (y + 1) hx' hy', 2) :=
      fun hx hy0 hx' hy' hy _ ↦ by
        dsimp only [stepND]
        rw [ite_eq_right (by rw [Fin.val_one]; exact one_ne_zero),
          ite_eq_left (Fin.val_one _), ite_eq_right (by decide)]
        split_ifs with h
        · rfl
        · dsimp only [ptND] at h; exact (h ⟨rfl, hy⟩).elim
    have hstep_seq : ∀ {u v : GS (ChebyshevGrid LND) (fun _ ↦ Fin 3) p} (a_p : GA (fun _ ↦ Bool) p),
        (∀ a, stepND 0 (u ⟨0, by simp [p]⟩) a = v ⟨0, by simp [p]⟩) →
        (∀ a, stepND 1 (u ⟨1, by simp [p]⟩) a = v ⟨1, by simp [p]⟩) →
        (u ⟨k, by simp [p]⟩).2 = 2 → v ⟨k, by simp [p]⟩ = u ⟨k, by simp [p]⟩ →
        M.subgroupTransition p u a_p = PMF.pure v := fun a_p h0 h1 h2 hk_eq ↦
      subgroupTransition_det_std S fun ⟨i, hi⟩ ↦ by
        simp only [p, mem_insert, mem_singleton] at hi
        rcases hi with hi0 | hi1 | hik
        · subst hi0; exact congrArg PMF.pure (h0 _)
        · subst hi1; exact congrArg PMF.pure (h1 _)
        · subst i; dsimp [S, limdpND, stepND]
          simp only [hkn0, hkn1, h2, hk_eq, ↓reduceIte]; simp
    have h12 : ∀ a_p, M.subgroupTransition p s₁ a_p = PMF.pure s₂ := fun a_p ↦ hstep_seq a_p
      (fun a ↦ by dsimp [s₁, s₂, mkP]; exact hstep0 _ _ _ _ (by omega) (by omega) a)
      (fun a ↦ by dsimp [s₁, s₂, mkP]; exact hstep1 _ _ _ _ (by omega) a)
      (by dsimp [s₁, mkP]; simp [hk0, hk1]) (by dsimp [s₁, s₂, mkP]; simp [hk0, hk1])
    have h23 : ∀ a_p, M.subgroupTransition p s₂ a_p = PMF.pure s₃ := fun a_p ↦ hstep_seq a_p
      (fun a ↦ by dsimp [s₂, s₃, mkP]; exact hstep0 _ _ _ _ (by omega) (by omega) a)
      (fun a ↦ by dsimp [s₂, s₃, mkP]; exact hstep1 _ _ _ _ (by omega) a)
      (by dsimp [s₂, mkP]; simp [hk0, hk1]) (by dsimp [s₂, s₃, mkP]; simp [hk0, hk1])
    have h34 : ∀ a_p, M.subgroupTransition p s₃ a_p = PMF.pure s₄ := fun a_p ↦ hstep_seq a_p
      (fun a ↦ by dsimp [s₃, s₄, mkP]; exact hstep0 _ _ _ _ (by omega) (by omega) a)
      (fun a ↦ by dsimp [s₃, s₄, mkP]; exact hstep1 _ _ _ _ (by omega) a)
      (by dsimp [s₃, mkP]; simp [hk0, hk1]) (by dsimp [s₃, s₄, mkP]; simp [hk0, hk1])
    have h01_f : M.subgroupTransition p (bStateND k hk) a_f = PMF.pure s₁ :=
      subgroupTransition_det_std S fun ⟨i, hi⟩ ↦ by
        simp only [p, mem_insert, mem_singleton] at hi
        rcases hi with hi0 | hi1 | hik
        · subst hi0; dsimp [S, limdpND, bStateND, s₁, mkP, stepND]
          congr 2
          exact ChebyshevGrid.ext (Fin.ext (by dsimp [ptND]; omega)) (Fin.ext rfl)
        · subst hi1; dsimp [S, limdpND, bStateND, s₁, mkP, stepND]
          congr 1
        · subst i; dsimp [S, limdpND, bStateND, s₁, mkP, stepND]
          simp [hk0, hk1, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega]
    have hne_pt : ∀ (d : ℕ) (hd : 1 ≤ d) (hd3 : d ≤ 3),
        ptND (6 * k.1 - d) (3 - d) (by omega) (by omega) ≠
          ptND (6 * k.1 + d) (3 - d) (by omega) (by omega) := fun d _ _ h ↦ by
      have := congrArg (fun g : ChebyshevGrid LND ↦ g.fst.1) h; dsimp [ptND] at this; omega
    have v4 : 2000 ≤ M.optCutoffStepsGroupVal 5 1 p s₄ := by
      rw [M.optCutoffStepsGroupVal_succ]
      refine le_trans ?_ (Finset.le_sup' _ (mem_univ a_f))
      rw [hrew_p]; dsimp [s₄, mkP]; simp [hk0, hk1, M.optCutoffStepsGroupVal_zero]
    have v3 : 2000 * (1 / 6) ≤ M.optCutoffStepsGroupVal 5 2 p s₃ := by
      rw [optCutoffStepsGroupVal_det_const M 5 1 p s₃ s₄ (r₀ := 0)
        (fun a ↦ by rw [hrew_p]; dsimp [s₃, mkP]; simp [hk0, hk1, hne_pt 1 (by omega) (by omega)])
        h34,
        htop_p (6 * k.1) 3 (6 * k.1) 3 2 2 2 _ _ _ _ (by simp) (by norm_num) (by simp)
          (by norm_num),
        sum_attach_top ⟨0, by simp [p]⟩
          (fun q hq ↦ M.optCutoffStepsGroupVal 5 1 q (rGS hq s₄))]
      simp only [restrictGroupState_refl, show M.γ = 1 / 6 from S.toGeneralizedLIMDP_γ]
      linarith
    have v2 : 2000 * (1 / 36) ≤ M.optCutoffStepsGroupVal 5 3 p s₂ := by
      rw [optCutoffStepsGroupVal_det_const M 5 2 p s₂ s₃ (r₀ := 0)
        (fun a ↦ by rw [hrew_p]; dsimp [s₂, mkP]; simp [hk0, hk1, hne_pt 2 (by omega) (by omega)])
        h23,
        htop_p (6 * k.1 - 1) 2 (6 * k.1 + 1) 2 2 2 2 _ _ _ _
          (by rw [Nat.cast_sub (by omega : 1 ≤ 6 * k.1)]; push_cast; norm_num)
          (by norm_num) (by push_cast; norm_num) (by norm_num),
        sum_attach_top ⟨0, by simp [p]⟩
          (fun q hq ↦ M.optCutoffStepsGroupVal 5 2 q (rGS hq s₃))]
      simp only [restrictGroupState_refl, show M.γ = 1 / 6 from S.toGeneralizedLIMDP_γ]
      linarith
    have v1 : 2000 * (1 / 216) ≤ M.optCutoffStepsGroupVal 5 4 p s₁ := by
      rw [optCutoffStepsGroupVal_det_const M 5 3 p s₁ s₂ (r₀ := 0)
        (fun a ↦ by rw [hrew_p]; dsimp [s₁, mkP]; simp [hk0, hk1, hne_pt 3 (by omega) (by omega)])
        h12,
        htop_p (6 * k.1 - 2) 1 (6 * k.1 + 2) 1 2 2 2 _ _ _ _
          (by rw [Nat.cast_sub (by omega : 2 ≤ 6 * k.1)]; push_cast; norm_num)
          (by norm_num) (by push_cast; norm_num) (by norm_num),
        sum_attach_top ⟨0, by simp [p]⟩
          (fun q hq ↦ M.optCutoffStepsGroupVal 5 3 q (rGS hq s₂))]
      simp only [restrictGroupState_refl, show M.γ = 1 / 6 from S.toGeneralizedLIMDP_γ]
      linarith
    have h0' := optCutoffStepsGroupVal_ge_of_det M 5 4 p (bStateND k hk) s₁ a_f h01_f
    rw [htop_p (6 * k.1 - 3) 0 (6 * k.1 + 3) 0 2 2 2 _ _ _ _
        (by rw [Nat.cast_sub (by omega : 3 ≤ 6 * k.1)]; push_cast; norm_num)
        (by norm_num) (by push_cast; norm_num) (by norm_num),
      sum_attach_top ⟨0, by simp [p]⟩
        (fun q hq ↦ M.optCutoffStepsGroupVal 5 4 q (rGS hq s₁))] at h0'
    simp only [restrictGroupState_refl, show M.γ = 1 / 6 from S.toGeneralizedLIMDP_γ] at h0'
    have hrw0 : 0 ≤ M.subgroupReward p (bStateND k hk) a_f := by
      rw [hrew_p]; dsimp [bStateND]; simp [hk0, hk1, a_f]
    exact (by linarith : 2000 / 1296 ≤ M.optCutoffStepsGroupVal 5 (4 + 1) p (bStateND k hk))
  let a_opt := M.optCutoffDetAction 5 4 0 p (bStateND k hk)
  by_contra htrue
  have hak : a_opt ⟨k, by simp [p]⟩ = true := Bool.eq_true_of_not_eq_false htrue
  have hbell := M.bellman_optCutoffDetAction 5 4 0 p (bStateND k hk)
  change M.subgroupReward p (bStateND k hk) a_opt +
      M.γ * ∑ s'_p, (M.subgroupTransition p (bStateND k hk) a_opt s'_p).toReal *
        ∑ q ∈ (gDP 5 p s'_p).parts.attach,
          M.optCutoffStepsGroupVal 5 4 q.1 (rGS ((gDP 5 p s'_p).subset q.2) s'_p) =
    M.optCutoffStepsGroupVal 5 5 p (bStateND k hk) at hbell
  let s₁_t := mkP (6 * k.1 - 3) 0 2 (6 * k.1 + 3) 0 2 6 1
  have htr_t : M.subgroupTransition p (bStateND k hk) a_opt = PMF.pure s₁_t :=
    subgroupTransition_det_std S fun ⟨i, hi⟩ ↦ by
      simp only [p, mem_insert, mem_singleton] at hi
      rcases hi with hi0 | hi1 | hik
      · subst hi0; dsimp [S, limdpND, bStateND, s₁_t, mkP, stepND]
        congr 2
        exact ChebyshevGrid.ext (Fin.ext (by dsimp [ptND]; omega)) (Fin.ext rfl)
      · subst hi1; dsimp [S, limdpND, bStateND, s₁_t, mkP, stepND]
        congr 1
      · subst i; dsimp [S, limdpND, bStateND, s₁_t, mkP, stepND]
        simp only [hk0, hk1, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, hak, ↓reduceIte]; rfl
  have hbot_t : gDP 5 p s₁_t = ⊥ := by
    refine le_antisymm (fun q hq ↦ ?_) bot_le
    obtain ⟨i, hiq⟩ := (gDP 5 p s₁_t).nonempty_of_mem_parts hq
    have hsingle : ∀ j ∈ q, j = i := by
      intro j hjq
      have hrel := ((same_part_groupDistPartition_iff hq hiq).1 hjq).2
      have heqv : ∀ {u v : Fin (nND + 2)},
          Relation.EqvGen (DistStepRel 5 s₁_t) u v → u = v := by
        intro u v huv; induction huv with
        | rel u v hstep =>
          obtain ⟨hu, hv, hd⟩ := distStepRel_iff.1 hstep
          have hu' : u = 0 ∨ u = 1 ∨ u = k := by simpa [p] using hu
          have hv' : v = 0 ∨ v = 1 ∨ v = k := by simpa [p] using hv
          by_contra huv
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
            try exact (huv rfl).elim
          all_goals
            dsimp [s₁_t, mkP, ptND] at hd
            simp only [hk0, hk1, ↓reduceIte, stateDist_apply, dist_chebyshevGrid_eq] at hd
          · rw [Nat.cast_sub (by omega : 3 ≤ 6 * k.1)] at hd; push_cast at hd
            linarith [(le_max_left _ _).trans hd,
              abs_of_neg (by linarith : (6 * (k.1 : ℝ) - 3) - (6 * k.1 + 3) < 0)]
          · exact absurd ((le_max_right _ _).trans hd) (by norm_num)
          · rw [Nat.cast_sub (by omega : 3 ≤ 6 * k.1)] at hd; push_cast at hd
            linarith [(le_max_left _ _).trans hd,
              abs_of_pos (by linarith : 0 < (6 * (k.1 : ℝ) + 3) - (6 * k.1 - 3))]
          all_goals exact absurd ((le_max_right _ _).trans hd) (by norm_num)
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact (heqv hrel).symm
    exact ⟨{i}, (Finpartition.parts_bot p) ▸ Finset.mem_map.2
      ⟨i, (gDP 5 p s₁_t).subset hq hiq, rfl⟩, fun j hj ↦ mem_singleton.2 (hsingle j hj)⟩
  have hzero01 : ∀ (q : Finset (Fin (nND + 2))) (hq : q ∈ (gDP 5 p s₁_t).parts),
      q = {0} ∨ q = {1} →
      M.optCutoffStepsGroupVal 5 4 q (rGS ((gDP 5 p s₁_t).subset hq) s₁_t) = 0 := by
    intro q hq hq01
    refine optCutoffStepsGroupVal_zero_of_inv M 5
      (fun r _ ↦ r = {0} ∨ r = {1})
      (fun r s_r a_r hr01 ↦ ?_)
      (fun r s_r _ _ hr01 _ w hw ↦ ?_) 4 q _ hq01
    · rw [S.subgroupReward_eq_sum_pairs]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hlt2 : ∀ {w : Fin (nND + 2)}, w ∈ r → w.1 < 2 := fun hw ↦ by
        rcases hr01 with rfl | rfl <;> simp [mem_singleton.1 hw]
      have hne01 : ∀ {a b : Fin (nND + 2)}, a ∈ r → b ∈ r → ¬ (a.1 = 0 ∧ b.1 = 1) := by
        intro a b ha hb ⟨ha0, hb1⟩
        rcases hr01 with rfl | rfl
        · have := mem_singleton.1 hb; simp_all
        · have := mem_singleton.1 ha; simp_all
      dsimp [S, limdpND]; split_ifs with hc1 hc2
      · exact (hne01 i.2 j.2 ⟨hc1.1, hc1.2.1⟩).elim
      · exact absurd hc2.1 (not_le_of_gt (hlt2 i.2))
      · rfl
    · obtain ⟨x, hxw⟩ := (gDP 5 r _).nonempty_of_mem_parts hw
      have hsub := (gDP 5 r _).subset hw
      rcases hr01 with rfl | rfl <;> [left; right] <;>
        exact Subset.antisymm hsub (singleton_subset_iff.2 (mem_singleton.1 (hsub hxw) ▸ hxw))
  have hrew1 : M.subgroupReward p (bStateND k hk) a_opt = 1 := by
    rw [hrew_p]; simp [bStateND, hk0, hk1, hak]
  have hparts_eq : (gDP 5 p s₁_t).parts = ({({0} : Finset _), {1}, {k}} : Finset _) := by
    rw [hbot_t, Finpartition.parts_bot p]
    ext q; simp only [mem_map, Function.Embedding.coeFn_mk, p, mem_insert, mem_singleton]
    exact ⟨by rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp, by
      rintro (rfl | rfl | rfl); exacts [⟨0, by simp, rfl⟩, ⟨1, by simp, rfl⟩, ⟨k, by simp, rfl⟩]⟩
  have hq0 : ({0} : Finset _) ∈ (gDP 5 p s₁_t).parts := by rw [hparts_eq]; simp
  have hq1 : ({1} : Finset _) ∈ (gDP 5 p s₁_t).parts := by rw [hparts_eq]; simp
  have hqk : ({k} : Finset _) ∈ (gDP 5 p s₁_t).parts := by rw [hparts_eq]; simp
  have hsum_parts : ∑ q ∈ (gDP 5 p s₁_t).parts.attach,
      M.optCutoffStepsGroupVal 5 4 q.1 (rGS ((gDP 5 p s₁_t).subset q.2) s₁_t) ≤ 2 := by
    have huniv_attach : (gDP 5 p s₁_t).parts.attach =
        insert ⟨{0}, hq0⟩ (insert ⟨{1}, hq1⟩ {⟨{k}, hqk⟩}) := by
      ext ⟨q, hq⟩; simp only [mem_attach, mem_insert, mem_singleton, Subtype.ext_iff, true_iff]
      simpa [hparts_eq] using hq
    rw [huniv_attach, Finset.sum_insert (by simp [Subtype.ext_iff, hk0.symm]),
      Finset.sum_insert (by simp [Subtype.ext_iff, hk1.symm]), Finset.sum_singleton,
      hzero01 {0} hq0 (Or.inl rfl), hzero01 {1} hq1 (Or.inr rfl), zero_add, zero_add]
    refine (optCutoffStepsGroupVal_singleton_le_geom M 5 k 1 (fun s_k a_k ↦ ?_) 4 _).trans ?_
    · rw [S.subgroupReward_eq_sum_pairs, Finset.univ_unique, Finset.sum_singleton,
        Finset.sum_singleton]
      dsimp [S, limdpND]; split_ifs with hc1 <;> [omega; norm_num; norm_num]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        show M.γ = 1 / 6 from S.toGeneralizedLIMDP_γ]
      norm_num
  rw [htr_t, Fintype.sum_eq_single s₁_t fun s' hs' ↦ by rw [PMF.pure_apply_of_ne _ _ hs']; simp,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hrew1, show M.γ =
      1 / 6 from S.toGeneralizedLIMDP_γ] at hbell
  linarith

private lemma isAggregateExtraction_rhoND : IsAggregateExtraction rhoND :=
  isAggregateExtraction_iff.2 fun z H₁ H₂ s_z ↦ by
    by_cases hex : ∃ (k : Fin (nND + 2)) (hk : k ∈ z), 2 ≤ k.1 ∧ z = {k} ∧ s_z ⟨k, hk⟩ = s0ND k
    · dsimp only [rhoND]; rw [dite_eq_left hex, dite_eq_left hex]
    · dsimp only [rhoND]; rw [dite_eq_right hex, dite_eq_right hex]
      exact isAggregateExtraction_iff.1 (isAggregateExtraction_trivialExtraction 5) z H₁ H₂ s_z

private lemma rhoND_eq_pure_of_singleton (k : Fin (nND + 2)) (hk : 2 ≤ k.1)
    (H : Set (GroupObs (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) × ℕ)) :
    rhoND {k} H (rSt {k} s0ND) =
      PMF.pure ⟨{0, 1, k}, bStateND k hk, bStateND_valid_comp k hk⟩ := by
  have hex : ∃ (k' : Fin (nND + 2)) (hk' : k' ∈ ({k} : Finset _)),
      2 ≤ k'.1 ∧ ({k} : Finset _) = {k'} ∧ rSt {k} s0ND ⟨k', hk'⟩ = s0ND k' :=
    ⟨k, mem_singleton_self k, hk, rfl, restrictState_apply _ _ _⟩
  have hrho : rhoND {k} H (rSt {k} s0ND) =
      PMF.pure ⟨{0, 1, hex.choose}, bStateND hex.choose hex.choose_spec.2.1,
        bStateND_valid_comp hex.choose hex.choose_spec.2.1⟩ := by
    dsimp only [rhoND]; exact dite_eq_left hex
  rw [hrho]
  have hcongr : ∀ (k₁ k₂ : Fin (nND + 2)) (hk₁ : 2 ≤ k₁.1) (hk₂ : 2 ≤ k₂.1), k₁ = k₂ →
      (⟨{0, 1, k₁}, bStateND k₁ hk₁, bStateND_valid_comp k₁ hk₁⟩ :
        CompGroupState (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) 5) =
      ⟨{0, 1, k₂}, bStateND k₂ hk₂, bStateND_valid_comp k₂ hk₂⟩ := by
    rintro k₁ k₂ hk₁ hk₂ rfl; rfl
  exact congrArg PMF.pure (hcongr _ _ _ _ (mem_singleton.1 hex.choose_spec.1))

private lemma extractedSubPolicy_rhoND_s0ND (k : Fin (nND + 2)) (hk : 2 ≤ k.1)
    (H : Set (GroupObs (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) × ℕ)) :
    extractedSubPolicy (limdpND.toGeneralizedLIMDP.optCutoffPolicy 5 4 0) rhoND {k} H
      (rSt {k} s0ND) = PMF.pure (fun _ ↦ false) := by
  rw [extractedSubPolicy_def, rhoND_eq_pure_of_singleton k hk H, PMF.pure_bind]
  have hsub : ({k} : Finset (Fin (nND + 2))) ⊆ {0, 1, k} := fun x hx ↦ by
    rw [mem_singleton.1 hx]; simp
  rw [dite_eq_left hsub]; dsimp only
  rw [GeneralizedLIMDP.optCutoffPolicy_apply, PMF.pure_map]
  congr 1; funext ⟨i, hi⟩
  rw [show (⟨i, hi⟩ : ({k} : Finset _)) = ⟨k, mem_singleton_self k⟩ from
    Subtype.ext (mem_singleton.1 hi), restrictGroupAction_apply]
  exact optCutoffDetAction_bStateND_false k hk

private lemma action_false_of_mem_support_extractedPolicy_s0ND {t : ℕ}
    {τ : TrajectoryPrefix (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) (fun _ ↦ Bool) t}
    (htau : τ.currentState = s0ND) {a : JointAction (fun _ : Fin (nND + 2) ↦ Bool)}
    (ha : a ∈ (extractedPolicy 4 (limdpND.toGeneralizedLIMDP.optCutoffPolicy 5 4 0)
      rhoND t τ).support)
    (k : Fin (nND + 2)) (hk : 2 ≤ k.1) : a k = false := by
  have hk_mem : ({k} : Finset (Fin (nND + 2))) ∈ (dP 4 τ.currentState).parts := by
    rw [htau, distPartition_def, parts_gDP_s0_like 4 (by norm_num) s0ND rfl rfl
      (fun j hj ↦ by simp [s0ND, show ¬ j.1 < 2 by omega]) (by norm_num)]
    exact mem_insert_of_mem (Finset.mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ k, hk⟩, rfl⟩)
  have hmap :=
    (PMF.mem_support_map_iff (restrictAction {k}) _ (restrictAction {k} a)).2 ⟨a, ha, rfl⟩
  rw [map_restrictAction_extractedPolicy 4 _ rhoND t τ hk_mem, htau,
    extractedSubPolicy_rhoND_s0ND k hk _, PMF.support_pure, Set.mem_singleton_iff] at hmap
  simpa only [restrictAction_apply] using congrFun hmap ⟨k, mem_singleton_self k⟩

private lemma stepND_s1DeadND (i : Fin (nND + 2)) (a_i : Bool) :
    stepND i (s1DeadND i) a_i = s1DeadND i := by
  dsimp [stepND, s1DeadND]
  by_cases hi0 : i.1 = 0
  · simp [hi0]
  · by_cases hi1 : i.1 = 1
    · simp [hi1]
    · simp [hi0, hi1, show ¬ i.1 < 2 by omega]

private lemma jointTransition_s0ND_of_false {a : JointAction (fun _ : Fin (nND + 2) ↦ Bool)}
    (ha : ∀ k : Fin (nND + 2), 2 ≤ k.1 → a k = false) :
    limdpND.toGeneralizedLIMDP.jointTransition s0ND a = PMF.pure s1DeadND := by
  rw [limdpND.jointTransition_eq_prodPMF]; refine pmf_eq_pure_iffB.2 ?_; rw [prodPMF_apply]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change PMF.pure (stepND i (s0ND i) (a i)) (s1DeadND i) = 1
  have heq : stepND i (s0ND i) (a i) = s1DeadND i := by
    dsimp [stepND, s0ND, s1DeadND]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · by_cases hi1 : i.1 = 1
      · simp [hi1]
      · simp [hi0, hi1, show ¬ i.1 < 2 by omega, ha i (by omega)]
  rw [heq, PMF.pure_apply_self]

private lemma jointReward_s0ND_of_false {a : JointAction (fun _ : Fin (nND + 2) ↦ Bool)}
    (ha : ∀ k : Fin (nND + 2), 2 ≤ k.1 → a k = false) :
    limdpND.toGeneralizedLIMDP.jointReward s0ND a = 0 := by
  rw [limdpND.jointReward_eq_sum_pairs]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  dsimp [limdpND]; split_ifs with h1 h2
  · simp [s0ND, show i.1 < 2 by omega] at h1
  · rcases h2.2.2.2 with ⟨_, hat⟩ | hs1
    · rw [ha i h2.1] at hat; exact absurd hat (by decide)
    · simp [s0ND, show ¬ i.1 < 2 by omega] at hs1
  · rfl

private lemma jointTransition_s1DeadND (a : JointAction (fun _ : Fin (nND + 2) ↦ Bool)) :
    limdpND.toGeneralizedLIMDP.jointTransition s1DeadND a = PMF.pure s1DeadND := by
  rw [limdpND.jointTransition_eq_prodPMF]; refine pmf_eq_pure_iffB.2 ?_; rw [prodPMF_apply]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change PMF.pure (stepND i (s1DeadND i) (a i)) (s1DeadND i) = 1
  rw [stepND_s1DeadND, PMF.pure_apply_self]

private lemma jointReward_s1DeadND (a : JointAction (fun _ : Fin (nND + 2) ↦ Bool)) :
    limdpND.toGeneralizedLIMDP.jointReward s1DeadND a = 0 := by
  rw [limdpND.jointReward_eq_sum_pairs]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  dsimp [limdpND]; split_ifs with h1 h2
  · simp [s1DeadND, show i.1 < 2 by omega] at h1
  · simp [s1DeadND, show ¬ i.1 < 2 by omega] at h2
  · rfl

private lemma trajPrefixPMF_rhoND_dead :
    ∀ (t : ℕ) (τ : TrajectoryPrefix (Fin (nND + 2)) (ChebyshevGrid LND)
      (fun _ ↦ Fin 3) (fun _ ↦ Bool) (t + 1)),
      limdpND.toGeneralizedLIMDP.trajPrefixPMF
        (extractedPolicy 4 (limdpND.toGeneralizedLIMDP.optCutoffPolicy 5 4 0) rhoND)
        s0ND (t + 1) τ ≠ 0 →
      τ.currentState = s1DeadND
  | 0, τ, hne => by
    let π_exec := extractedPolicy 4 (limdpND.toGeneralizedLIMDP.optCutoffPolicy 5 4 0) rhoND
    have hmem : τ ∈ (limdpND.toGeneralizedLIMDP.trajPrefixPMF π_exec s0ND 1).support :=
      (PMF.mem_support_iff _ _).2 hne
    rw [limdpND.toGeneralizedLIMDP.trajPrefixPMF_succ,
      limdpND.toGeneralizedLIMDP.trajPrefixPMF_zero, PMF.pure_bind,
      PMF.mem_support_bind_iff] at hmem
    obtain ⟨a, ha, hmem2⟩ := hmem
    rw [PMF.mem_support_map_iff] at hmem2
    obtain ⟨s', hs', htau⟩ := hmem2
    have ha_false := action_false_of_mem_support_extractedPolicy_s0ND
      (TrajectoryPrefix.currentState_initial s0ND) ha
    rw [TrajectoryPrefix.currentState_initial, jointTransition_s0ND_of_false ha_false,
      PMF.support_pure, Set.mem_singleton_iff] at hs'
    subst hs'; rw [← htau, TrajectoryPrefix.currentState_snoc]
  | t + 1, τ, hne => by
    let π_exec := extractedPolicy 4 (limdpND.toGeneralizedLIMDP.optCutoffPolicy 5 4 0) rhoND
    have hmem : τ ∈ (limdpND.toGeneralizedLIMDP.trajPrefixPMF π_exec s0ND (t + 2)).support :=
      (PMF.mem_support_iff _ _).2 hne
    rw [limdpND.toGeneralizedLIMDP.trajPrefixPMF_succ, PMF.mem_support_bind_iff] at hmem
    obtain ⟨τ₁, hτ₁, hmem1⟩ := hmem; rw [PMF.mem_support_bind_iff] at hmem1
    obtain ⟨a, _, hmem2⟩ := hmem1; rw [PMF.mem_support_map_iff] at hmem2
    obtain ⟨s', hs', htau⟩ := hmem2
    have hdead1 := trajPrefixPMF_rhoND_dead t τ₁ ((PMF.mem_support_iff _ _).1 hτ₁)
    rw [hdead1, jointTransition_s1DeadND, PMF.support_pure, Set.mem_singleton_iff] at hs'
    subst hs'; rw [← htau, TrajectoryPrefix.currentState_snoc]

private lemma expectedStepReward_rhoND_s0ND_eq_zero (t : ℕ) :
    limdpND.toGeneralizedLIMDP.expectedStepReward
      (extractedPolicy 4 (limdpND.toGeneralizedLIMDP.optCutoffPolicy 5 4 0) rhoND) s0ND t = 0 := by
  let π_exec := extractedPolicy 4 (limdpND.toGeneralizedLIMDP.optCutoffPolicy 5 4 0) rhoND
  cases t with
  | zero =>
    rw [limdpND.toGeneralizedLIMDP.expectedStepReward_zero]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : π_exec 0 (TrajectoryPrefix.initial s0ND) a = 0
    · rw [ha, ENNReal.toReal_zero, zero_mul]
    · have ha_false := action_false_of_mem_support_extractedPolicy_s0ND
        (TrajectoryPrefix.currentState_initial s0ND) ((PMF.mem_support_iff _ _).2 ha)
      rw [jointReward_s0ND_of_false ha_false, mul_zero]
  | succ t' =>
    rw [limdpND.toGeneralizedLIMDP.expectedStepReward_def]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτ : limdpND.toGeneralizedLIMDP.trajPrefixPMF π_exec s0ND (t' + 1) τ = 0
    · rw [hτ, ENNReal.toReal_zero, zero_mul]
    · have hdead : τ.currentState = s1DeadND := trajPrefixPMF_rhoND_dead t' τ hτ
      have hrew0 : ∀ a, limdpND.toGeneralizedLIMDP.jointReward τ.currentState a = 0 := by
        rw [hdead]; exact jointReward_s1DeadND
      simp [hrew0]

private lemma nonMarkovValue_rhoND_s0ND_eq_zero :
    limdpND.toGeneralizedLIMDP.nonMarkovValue
      (extractedPolicy 4 (limdpND.toGeneralizedLIMDP.optCutoffPolicy 5 4 0) rhoND) s0ND = 0 := by
  rw [limdpND.toGeneralizedLIMDP.nonMarkovValue_def]
  simp [expectedStepReward_rhoND_s0ND_eq_zero]

private lemma limdpND_optCutoffStepsGroupVal_nonneg (V : ℝ) :
    ∀ (k : ℕ) (p : Finset (Fin (nND + 2))) (s_p : GS (ChebyshevGrid LND) (fun _ ↦ Fin 3) p),
      0 ≤ limdpND.toGeneralizedLIMDP.optCutoffStepsGroupVal V k p s_p
  | 0, _, _ => by simp
  | k + 1, p, s_p => by
    rw [limdpND.toGeneralizedLIMDP.optCutoffStepsGroupVal_succ]
    refine le_trans ?_ (Finset.le_sup' _ (mem_univ (fun _ ↦ false)))
    have hrew_nn : 0 ≤ limdpND.toGeneralizedLIMDP.subgroupReward p s_p (fun _ ↦ false) := by
      rw [limdpND.subgroupReward_eq_sum_pairs]
      refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
      dsimp [limdpND]; split_ifs <;> norm_num
    exact add_nonneg hrew_nn (mul_nonneg limdpND.toGeneralizedLIMDP.γ_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ ↦ limdpND_optCutoffStepsGroupVal_nonneg V k _ _)))

private lemma optCutoffStepsGroupVal_s0ND_singleton_ge (k : Fin (nND + 2)) (hk : 2 ≤ k.1)
    (u₀ : GS (ChebyshevGrid LND) (fun _ ↦ Fin 3) {k})
    (hu₀ : u₀ ⟨k, mem_singleton_self k⟩ = (ptND (6 * k.1) 5 (by omega) (by omega), 0)) :
    (7 / 6 : ℝ) ≤ limdpND.toGeneralizedLIMDP.optCutoffStepsGroupVal 5 5 {k} u₀ := by
  let S := limdpND; let M := S.toGeneralizedLIMDP
  let u₁ : GS (ChebyshevGrid LND) (fun _ ↦ Fin 3) {k} :=
    fun _ ↦ (ptND (6 * k.1) 6 (by omega) (by omega), 1)
  let a_t : GA (fun _ ↦ Bool) {k} := fun _ ↦ true
  have hk0 : k.1 ≠ 0 := by omega
  have hk1 : k.1 ≠ 1 := by omega
  have htr01 : M.subgroupTransition {k} u₀ a_t = PMF.pure u₁ :=
    subgroupTransition_det_std S fun ⟨i, hi⟩ ↦ by
      rw [show (⟨i, hi⟩ : ({k} : Finset _)) = ⟨k, mem_singleton_self k⟩ from
        Subtype.ext (mem_singleton.1 hi), hu₀]
      dsimp [S, limdpND, stepND, u₁, a_t, ptND]; simp only [hk0, hk1, ↓reduceIte]
      exact congrArg PMF.pure
        (Prod.ext (ChebyshevGrid.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))) rfl)
  have htr11 : M.subgroupTransition {k} u₁ a_t = PMF.pure u₁ :=
    subgroupTransition_det_std S fun ⟨i, hi⟩ ↦ by
      have hik : i = k := mem_singleton.1 hi
      have hk0' : i.1 ≠ 0 := by rw [hik]; exact hk0
      have hk1' : i.1 ≠ 1 := by rw [hik]; exact hk1
      dsimp [S, limdpND, stepND, u₁]; simp [hk0', hk1']
  have hsum_k : ∀ f : ({k} : Finset (Fin (nND + 2))) → ℝ,
      (∑ i : ({k} : Finset (Fin (nND + 2))), f i) = f ⟨k, mem_singleton_self k⟩ := fun f ↦
    Fintype.sum_eq_single ⟨k, mem_singleton_self k⟩
      fun x hx ↦ (hx (Subtype.ext (mem_singleton.1 x.2))).elim
  have hrew0 : M.subgroupReward {k} u₀ a_t = 1 := by
    rw [S.subgroupReward_eq_sum_pairs, hsum_k]; simp only [hsum_k]
    rw [hu₀]; dsimp [S, limdpND]; simp [hk0, hk, a_t]
  have hrew1 : M.subgroupReward {k} u₁ a_t = 1 := by
    rw [S.subgroupReward_eq_sum_pairs, hsum_k]; simp only [hsum_k]
    dsimp [S, limdpND, u₁]; simp [hk0, hk]
  have v4 : 1 ≤ M.optCutoffStepsGroupVal 5 4 {k} u₁ := by
    have h := optCutoffStepsGroupVal_ge_of_det M 5 3 {k} u₁ u₁ a_t htr11
    rw [hrew1, sum_attach_singleton_gDP 5 k u₁
      fun q hq ↦ M.optCutoffStepsGroupVal 5 3 q (rGS hq u₁)] at h
    nlinarith [M.γ_nonneg, limdpND_optCutoffStepsGroupVal_nonneg 5 3 {k} (rGS Subset.rfl u₁)]
  have v5 := optCutoffStepsGroupVal_ge_of_det M 5 4 {k} u₀ u₁ a_t htr01
  rw [hrew0, sum_attach_singleton_gDP 5 k u₁
    fun q hq ↦ M.optCutoffStepsGroupVal 5 4 q (rGS hq u₁),
    restrictGroupState_refl, show M.γ = 1 / 6 from S.toGeneralizedLIMDP_γ] at v5
  linarith

private lemma cutoffJointValue_s0ND_ge (V : ℝ) (hV0 : 0 ≤ V) (hV5 : V ≤ 5) :
    (nND : ℝ) * (7 / 6) ≤
      limdpND.toGeneralizedLIMDP.cutoffJointValue 5
        (limdpND.toGeneralizedLIMDP.optCutoffPolicy 5 4) 4 0 s0ND (dP V s0ND) := by
  let S := limdpND; let M := S.toGeneralizedLIMDP
  rw [M.cutoffJointValue_def, M.cutoffValue_def, M.cutoffSubValue_def]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  rw [M.cutoffStepsVal_eq_sum_coarse 5 _ 0 5 (rSt univ s0ND) le_rfl (dP V s0ND)]
  have hterm : ∀ q ∈ (dP V s0ND).parts.attach,
      M.cutoffStepsVal 5 ((M.optCutoffPolicy 5 4).toGeneral univ)
        ((dP V s0ND).subset q.2) 0 5 (rSt univ s0ND) (dP V s0ND) (dP V s0ND) =
      M.optCutoffStepsGroupVal 5 5 q.1 (rGS ((dP V s0ND).subset q.2) (rSt univ s0ND)) := by
    intro q _
    have hcv := M.cutoffGroupValue_optCutoffPolicy_of_mem_parts 5 (Nat.zero_le 4)
      (rSt univ s0ND) q.2
    rw [M.cutoffGroupValue_def, M.cutoffSubValue_def] at hcv
    simpa only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] using hcv
  rw [Finset.sum_congr rfl hterm, distPartition_def]
  let f : Finset (Fin (nND + 2)) → ℝ := fun p ↦
    if hp : p ∈ (gDP V univ (rSt univ s0ND)).parts then
      M.optCutoffStepsGroupVal 5 5 p
        (rGS ((gDP V univ (rSt univ s0ND)).subset hp) (rSt univ s0ND))
    else 0
  have hsum_eq : ∑ q ∈ (gDP V univ (rSt univ s0ND)).parts.attach,
        M.optCutoffStepsGroupVal 5 5 q.1
          (rGS ((gDP V univ (rSt univ s0ND)).subset q.2) (rSt univ s0ND)) =
      ∑ q ∈ (gDP V univ (rSt univ s0ND)).parts.attach, f q.1 :=
    Finset.sum_congr rfl fun q _ ↦ by dsimp [f]; rw [dite_eq_left q.2]
  rw [hsum_eq, sum_parts_gDP_s0_like V hV0 hV5 s0ND rfl rfl
    (fun k hk ↦ by simp [s0ND, show ¬ k.1 < 2 by omega]) f]
  have h01_nn : 0 ≤ f {0, 1} := by
    dsimp [f]; split_ifs
    · exact limdpND_optCutoffStepsGroupVal_nonneg 5 5 _ _
    · exact le_rfl
  have hk_parts : ∀ k : Fin (nND + 2), 2 ≤ k.1 →
      ({k} : Finset (Fin (nND + 2))) ∈ (gDP V univ (rSt univ s0ND)).parts := fun k hk ↦ by
    rw [parts_gDP_s0_like V hV5 s0ND rfl rfl
      (fun j hj ↦ by simp [s0ND, show ¬ j.1 < 2 by omega]) hV0]
    exact mem_insert_of_mem (Finset.mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ k, hk⟩, rfl⟩)
  have hsum_ge : (nND : ℝ) * (7 / 6) ≤
      ∑ k ∈ univ.filter (fun k : Fin (nND + 2) ↦ 2 ≤ k.1), f {k} := by
    refine (by simp [card_filter_ge2_ND] : (nND : ℝ) * (7 / 6) =
      ∑ _k ∈ univ.filter (fun k : Fin (nND + 2) ↦ 2 ≤ k.1), (7 / 6 : ℝ)).trans_le
        (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk2 := (mem_filter.1 hk).2
    dsimp [f]; rw [dite_eq_left (hk_parts k hk2)]
    exact optCutoffStepsGroupVal_s0ND_singleton_ge k hk2 _
      (by rw [restrictGroupState_apply, restrictState_apply]
          simp [s0ND, show ¬ k.1 < 2 by omega])
  linarith

private lemma cutoffJointValue_s1DeadND_eq_zero (V : ℝ) (π : ProperCutoffHorizon (Fin (nND + 2))
    (ChebyshevGrid LND) (fun _ ↦ Fin 3) (fun _ ↦ Bool)) (H h : ℕ)
    (P : FP (univ : Finset (Fin (nND + 2)))) :
    limdpND.toGeneralizedLIMDP.cutoffJointValue V π H h s1DeadND P = 0 := by
  let S := limdpND; let M := S.toGeneralizedLIMDP
  have hmain : ∀ (k h' : ℕ) (s : GS (ChebyshevGrid LND) (fun _ ↦ Fin 3) univ) (Q Q' : FP univ),
      (∀ i : (univ : Finset (Fin (nND + 2))), s i = s1DeadND i.1) →
      M.cutoffStepsVal V (π.toGeneral univ) (Subset.refl univ) h' k s Q Q' = 0 := by
    intro k; induction k with
    | zero => intro _ _ _ _ _; simp
    | succ k ih =>
      intro h' s Q Q' hs; rw [M.cutoffStepsVal_succ]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hrew : M.cutoffSubReward (Subset.refl univ) s Q a = 0 := by
        rw [← M.cutoffReward_def, M.cutoffReward_eq_sum_parts]
        refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [S.subgroupReward_eq_sum_pairs]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp [S, limdpND]
        rw [restrictGroupState_apply, restrictGroupState_apply,
          hs ⟨i.1, mem_univ i.1⟩, hs ⟨j.1, mem_univ j.1⟩]
        split_ifs with h1 h2
        · simp [s1DeadND, show i.1.1 < 2 by omega] at h1
        · simp [s1DeadND, show ¬ i.1.1 < 2 by omega] at h2
        · rfl
      have hcont : ∑ s' : GS (ChebyshevGrid LND) (fun _ ↦ Fin 3) univ,
          (M.cutoffStateTransition s Q a s').toReal *
            M.cutoffStepsVal V (π.toGeneral univ) (Subset.refl univ) (h' + 1) k s'
              (cNP V Q s') (cNP V Q' s') = 0 := by
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        by_cases hs' : s' ∈ (M.cutoffStateTransition s Q a).support
        · have hs'_eq : ∀ i : (univ : Finset (Fin (nND + 2))), s' i = s1DeadND i.1 := by
            intro i; by_contra hne
            have h0_tr : M.cutoffStateTransition s Q a s' = 0 := by
              rw [M.cutoffStateTransition_def, partProdPMF_apply]
              obtain ⟨p, hp, hip⟩ := Q.exists_mem i.2
              refine Finset.prod_eq_zero (mem_attach Q.parts ⟨p, hp⟩) ?_
              have hsub_tr : M.subgroupTransition p (rGS (Q.subset hp) s) (rGA (Q.subset hp) a) =
                  PMF.pure (rGS (Q.subset hp) s) := subgroupTransition_det_std S fun j ↦ by
                dsimp [S, limdpND]
                rw [restrictGroupState_apply, hs ⟨j.1, mem_univ j.1⟩, stepND_s1DeadND]
              rw [hsub_tr, PMF.pure_apply_of_ne]
              intro heq; have hpt := congrFun heq ⟨i.1, hip⟩
              rw [restrictGroupState_apply, hs ⟨i.1, mem_univ i.1⟩] at hpt; exact hne hpt
            exact (PMF.mem_support_iff _ _).1 hs' h0_tr
          rw [ih (h' + 1) s' _ _ hs'_eq, mul_zero]
        · have h0 : M.cutoffStateTransition s Q a s' = 0 :=
            not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 hs')
          rw [h0, ENNReal.toReal_zero, zero_mul]
      rw [hrew, hcont, mul_zero, add_zero, mul_zero]
  rw [M.cutoffJointValue_def, M.cutoffValue_def, M.cutoffSubValue_def]
  split_ifs
  · exact hmain (H + 1 - h) h (rSt univ s1DeadND) P P fun _ ↦ restrictState_apply _ _ _
  · rfl

private lemma nonDisjoint_const4_aux {V_comp : ℝ} (hV5 : V_comp = 5) {H : ℕ} (hH : H = 4) :
    let S := limdpND; let M := S.toGeneralizedLIMDP
    M.IsConsistentPerformancePolicy V_comp H (M.optCutoffPolicy V_comp H) ∧
    ∃ ρ : ExtractionStrategy (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) V_comp,
      IsValidExtraction 4 V_comp (fun _ ↦ Bool) ρ ∧ IsAggregateExtraction ρ ∧
      |M.cutoffJointValue V_comp (M.optCutoffPolicy V_comp H) H 0 s0ND (dP V_comp s0ND) -
          M.nonMarkovValue (extractedPolicy 4 (M.optCutoffPolicy V_comp H 0) ρ) s0ND| ≥
        (nND : ℝ) * (7 / 6) ∧
      M.optJointValue s0ND -
          M.nonMarkovValue (extractedPolicy 4 (M.optCutoffPolicy V_comp H 0) ρ) s0ND ≥
        (nND : ℝ) * (6 / 5) := by
  subst hV5; subst hH
  refine ⟨limdpND.toGeneralizedLIMDP.isConsistentPerformancePolicy_optCutoffPolicy 5 4,
    rhoND, isValidExtraction_rhoND, isAggregateExtraction_rhoND, ?_, ?_⟩
  · rw [nonMarkovValue_rhoND_s0ND_eq_zero, sub_zero]
    exact (cutoffJointValue_s0ND_ge 5 (by norm_num) le_rfl).trans (le_abs_self _)
  · rw [nonMarkovValue_rhoND_s0ND_eq_zero, sub_zero]; exact optJointValue_s0ND_ge

/-- Counterexample refuting the `n`-independent constant `4` in Standard Lemma 9
(`appendix.tex:675`) when `IsDisjointBeliefExtraction` is omitted (`## Formalization Notes`
Item 2). -/
theorem exists_lemma9_nonDisjoint_const4_counterexample :
    ∃ (S : StandardLIMDP (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) (fun _ ↦ Bool))
      (V_exec V_comp : ℝ) (η : ℕ)
      (π : ProperCutoffHorizon (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) (fun _ ↦ Bool))
      (ρ : ExtractionStrategy (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) V_comp)
      (s₀ : JS (ChebyshevGrid LND) (fun _ ↦ Fin 3)) (T : ℕ),
      S.IsDeterministic ∧
      0 ≤ S.R ∧ S.R < V_exec ∧ V_exec ≤ V_comp ∧
      S.toGeneralizedLIMDP.IsConsistentPerformancePolicy V_comp (vB V_exec S.R + η) π ∧
      IsValidExtraction V_exec V_comp (fun _ ↦ Bool) ρ ∧
      IsAggregateExtraction ρ ∧
      |S.stepTeleDiff V_exec V_comp η π ρ s₀ T| >
        4 * (1 + S.γ ^ 2) / (1 - S.γ) * S.γ ^ ((vB V_exec S.R : ℤ) - 1) *
            S.toGeneralizedLIMDP.tildeR +
          S.γ ^ (vB V_exec S.R + η) * S.toGeneralizedLIMDP.tildeR := by
  let S := limdpND; let M := S.toGeneralizedLIMDP
  let V_exec : ℝ := 4; let V_comp : ℝ := 5; let η : ℕ := 2
  have hvb : vB V_exec S.R = 2 := by norm_num [visBuffer_def, V_exec, S, limdpND]
  have hH : vB V_exec S.R + η = 4 := by omega
  let π := M.optCutoffPolicy V_comp (vB V_exec S.R + η)
  refine ⟨S, V_exec, V_comp, η, π, rhoND, s0ND, 0,
    StandardLIMDP.isDeterministic_iff.2 fun i s_i a_i ↦ ⟨stepND i s_i a_i, rfl⟩,
    le_rfl, by norm_num [S, limdpND, V_exec], by norm_num [V_exec, V_comp],
    M.isConsistentPerformancePolicy_optCutoffPolicy V_comp _,
    isValidExtraction_rhoND, isAggregateExtraction_rhoND, ?_⟩
  have hdiff : |S.stepTeleDiff V_exec V_comp η π rhoND s0ND 0| ≥ (nND : ℝ) * (7 / 6) := by
    rw [S.stepTeleDiff_def]; dsimp only [V_exec, V_comp]; rw [hH]
    simp only [π, show V_comp = 5 from rfl, hH]; rw [expectedStepReward_rhoND_s0ND_eq_zero 0]
    have hsum0 : ∑ τ : TrajectoryPrefix (Fin (nND + 2)) (ChebyshevGrid LND)
          (fun _ ↦ Fin 3) (fun _ ↦ Bool) 0, (M.trajPrefixPMF (extractedPolicy 4
          (M.optCutoffPolicy 5 4 0) rhoND) s0ND 0 τ).toReal *
          cJV M 5 (M.optCutoffPolicy 5 4) 4 0 τ.currentState (dP 4 τ.currentState) =
        cJV M 5 (M.optCutoffPolicy 5 4) 4 0 s0ND (dP 4 s0ND) := by
      rw [M.trajPrefixPMF_zero, Fintype.sum_eq_single (TrajectoryPrefix.initial s0ND)
        fun τ hτ ↦ by rw [PMF.pure_apply_of_ne _ _ hτ]; simp]
      simp [TrajectoryPrefix.currentState_initial]
    have hsum1 : ∑ τ' : TrajectoryPrefix (Fin (nND + 2)) (ChebyshevGrid LND)
          (fun _ ↦ Fin 3) (fun _ ↦ Bool) 1, (M.trajPrefixPMF (extractedPolicy 4
          (M.optCutoffPolicy 5 4 0) rhoND) s0ND 1 τ').toReal *
          cJV M 5 (M.optCutoffPolicy 5 4) 4 0 τ'.currentState
            (cNP 5 (dP 4 (τ'.states (Fin.last 0).castSucc)) (rSt univ τ'.currentState)) = 0 :=
      Finset.sum_eq_zero fun τ' _ ↦ by
        by_cases hτ : M.trajPrefixPMF (extractedPolicy 4
            (M.optCutoffPolicy 5 4 0) rhoND) s0ND 1 τ' = 0
        · rw [hτ, ENNReal.toReal_zero, zero_mul]
        · rw [trajPrefixPMF_rhoND_dead 0 τ' hτ, cutoffJointValue_s1DeadND_eq_zero, mul_zero]
    rw [hsum0, hsum1, mul_zero, sub_zero, zero_sub, abs_neg]
    exact (cutoffJointValue_s0ND_ge 4 (by norm_num) (by norm_num)).trans (le_abs_self _)
  have htr : M.tildeR ≤ nND + 2000 := tildeR_limdpND_le
  rw [hvb, show S.γ = 1 / 6 from rfl]; dsimp only [η]; norm_num at htr hdiff ⊢; linarith

/-- Counterexample refuting the `n`-independent constant `4` in Standard Theorem 2
(`main.tex:331-332`) when `IsDisjointBeliefExtraction` is omitted (`## Formalization Notes`
Item 2). -/
theorem exists_thm2_nonDisjoint_const4_counterexample :
    ∃ (S : StandardLIMDP (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) (fun _ ↦ Bool))
      (V_exec ξ : ℝ) (η : ℕ)
      (π : ProperCutoffHorizon (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) (fun _ ↦ Bool))
      (ρ : ExtractionStrategy (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) (V_exec + ξ))
      (s₀ : JS (ChebyshevGrid LND) (fun _ ↦ Fin 3)),
      S.IsDeterministic ∧
      0 ≤ S.R ∧ S.R < V_exec ∧ 0 ≤ ξ ∧
      S.toGeneralizedLIMDP.IsConsistentPerformancePolicy (V_exec + ξ) (vB V_exec S.R + η) π ∧
      IsValidExtraction V_exec (V_exec + ξ) (fun _ ↦ Bool) ρ ∧
      IsAggregateExtraction ρ ∧
      |cJV S.toGeneralizedLIMDP (V_exec + ξ) π (vB V_exec S.R + η) 0 s₀ (dP (V_exec + ξ) s₀) -
          S.toGeneralizedLIMDP.nonMarkovValue (extractedPolicy V_exec (π 0) ρ) s₀| >
        (S.γ ^ 2 + S.γ ^ (η + 1) + (4 + S.γ + 5 * S.γ ^ 2) / (1 - S.γ)) *
          (S.γ ^ ((vB V_exec S.R : ℤ) - 1) / (1 - S.γ)) * S.toGeneralizedLIMDP.tildeR := by
  let S := limdpND; let M := S.toGeneralizedLIMDP
  let V_exec : ℝ := 4; let ξ : ℝ := 1; let η : ℕ := 2
  have hV5 : V_exec + ξ = 5 := by norm_num [V_exec, ξ]
  have hvb : vB V_exec S.R = 2 := by norm_num [visBuffer_def, V_exec, S, limdpND]
  have hH : vB V_exec S.R + η = 4 := by omega
  obtain ⟨hcons, ρ, hρ, hagg, hdiff, _⟩ := nonDisjoint_const4_aux hV5 hH
  refine ⟨S, V_exec, ξ, η, M.optCutoffPolicy (V_exec + ξ) (vB V_exec S.R + η), ρ, s0ND,
    StandardLIMDP.isDeterministic_iff.2 fun i s_i a_i ↦ ⟨stepND i s_i a_i, rfl⟩,
    le_rfl, by norm_num [S, limdpND, V_exec], by norm_num [ξ], hcons, hρ, hagg, ?_⟩
  have hH4 : vB 4 S.R + 2 = 4 := by norm_num [visBuffer_def, S, limdpND]
  rw [hH4] at hdiff
  have htr : M.tildeR ≤ nND + 2000 := tildeR_limdpND_le
  rw [hvb, show S.γ = 1 / 6 from rfl]; dsimp only [η]; norm_num at htr hdiff ⊢; linarith

/-- Counterexample refuting the `n`-independent constant `4` in Standard Theorem 1
(`main.tex:322-323`, with `\tilde r` restored) when `IsDisjointBeliefExtraction` is omitted
(`## Formalization Notes` Item 2). -/
theorem exists_thm1_nonDisjoint_const4_counterexample :
    ∃ (S : StandardLIMDP (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) (fun _ ↦ Bool))
      (V_exec ξ : ℝ) (η : ℕ)
      (ρ : ExtractionStrategy (Fin (nND + 2)) (ChebyshevGrid LND) (fun _ ↦ Fin 3) (V_exec + ξ))
      (s₀ : JS (ChebyshevGrid LND) (fun _ ↦ Fin 3)),
      S.IsDeterministic ∧
      0 ≤ S.R ∧ S.R < V_exec ∧ 0 ≤ ξ ∧
      IsValidExtraction V_exec (V_exec + ξ) (fun _ ↦ Bool) ρ ∧
      IsAggregateExtraction ρ ∧
      let c := vB V_exec S.R; let c' := vB (V_exec + ξ) S.R
      S.toGeneralizedLIMDP.optJointValue s₀ -
          S.toGeneralizedLIMDP.nonMarkovValue (S.toGeneralizedLIMDP.optExtractedPolicy V_exec ξ η ρ)
            s₀ >
        (S.γ ^ (c' - c + 1) + S.γ ^ 2 + S.γ ^ (η + 1) +
            (4 + S.γ + 5 * S.γ ^ 2) / (1 - S.γ)) *
          (S.γ ^ ((c : ℤ) - 1) / (1 - S.γ)) * S.toGeneralizedLIMDP.tildeR := by
  let S := limdpND; let M := S.toGeneralizedLIMDP
  let V_exec : ℝ := 4; let ξ : ℝ := 1; let η : ℕ := 2
  have hV5 : V_exec + ξ = 5 := by norm_num [V_exec, ξ]
  have hvb : vB V_exec S.R = 2 := by norm_num [visBuffer_def, V_exec, S, limdpND]
  have hvb' : vB (V_exec + ξ) S.R = 2 := by
    rw [visBuffer_def, hV5, show S.R = 0 from rfl]
    exact Nat.floor_eq_iff (by norm_num) |>.2 ⟨by norm_num, by norm_num⟩
  have hH : vB V_exec S.R + η = 4 := by omega
  obtain ⟨_, ρ, hρ, hagg, _, hdiff⟩ := nonDisjoint_const4_aux hV5 hH
  refine ⟨S, V_exec, ξ, η, ρ, s0ND,
    StandardLIMDP.isDeterministic_iff.2 fun i s_i a_i ↦ ⟨stepND i s_i a_i, rfl⟩,
    le_rfl, by norm_num [S, limdpND, V_exec], by norm_num [ξ], hρ, hagg, ?_⟩
  have hH4 : vB 4 S.R + 2 = 4 := by norm_num [visBuffer_def, S, limdpND]
  rw [hH4] at hdiff
  change M.optJointValue s0ND - M.nonMarkovValue (M.optExtractedPolicy V_exec ξ η ρ) s0ND > _
  rw [M.optExtractedPolicy_def, S.toGeneralizedLIMDP_R]
  have htr : M.tildeR ≤ nND + 2000 := tildeR_limdpND_le
  rw [hvb, hvb', show S.γ = 1 / 6 from rfl]; dsimp only [η]; norm_num at htr hdiff ⊢; linarith

end Papers.arxiv_2506_04215
