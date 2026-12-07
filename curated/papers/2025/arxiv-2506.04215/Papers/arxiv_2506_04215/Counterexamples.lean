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

public import Papers.arxiv_2506_04215.SimpleMemory
public import Papers.arxiv_2506_04215.Scalability
public import Papers.arxiv_2506_04215.StandardLemmas
public import Papers.arxiv_2506_04215.GeneralizedBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples for Source Statement Discrepancies in `arXiv:2506.04215v1` (Part I)

Concrete finite `StandardLIMDP` counterexamples on canonical metric carriers satisfying every
standing and local assumption of `arXiv:2506.04215v1` for `## Formalization Notes` Items 1,
2 (reward scale), and 3 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04215.globalCutoffStepsVal`,
  `exists_globalCutoff_counterexample_prop5`: literal global ambient intersection
  $Z_{\mathrm{comp}}(s') \cap \mathcal P$ (`main.tex:221`) violates subgroup restriction invariance
  and blockwise value decomposition (`main.tex:241`, `appendix.tex:555-562`,
  `## Formalization Notes` Item 1).
- `Papers.arxiv_2506_04215.exists_prop5_part_closure_counterexample`: without requiring the
  target subset $p$ to be a union of parts of $\mathcal P'$ as well as $\mathcal P$,
  Proposition 5(2) (`appendix.tex:559`) fails even for a 2-agent deterministic `StandardLIMDP`
  at $H = 0$ (`## Formalization Notes` Item 1).
- `Papers.arxiv_2506_04215.exists_missing_tildeR_counterexample`: counterexample to the unscaled
  dimensionless bound (`main.tex:322-323`) (`## Formalization Notes` Item 2).
- `Papers.arxiv_2506_04215.exists_same_policy_horizon_counterexample`: counterexample to the
  unconditional $\gamma^{c'}$ stationary vs. Cutoff comparison when $c' > H$ (`appendix.tex:754,
  1031`, `## Formalization Notes` Item 3).

## Source correspondence

- `main.tex:221, 241, 247` & `appendix.tex:555-562`: `globalCutoffStepsVal`,
  `exists_globalCutoff_counterexample_prop5`, `exists_prop5_part_closure_counterexample`.
- `main.tex:322-323` & `appendix.tex:538, 860`: `exists_missing_tildeR_counterexample`.
- `appendix.tex:754, 1031`: `exists_same_policy_horizon_counterexample`.

## Formalization Notes

Formalizes the compiling counterexamples accompanying `## Formalization Notes` Items 1, 2a, and 3
for `arXiv:2506.04215v1`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_04215
open Finset ProbabilityTheory

local instance instNonemptyChebyshevGridPos {L : ℕ} [NeZero L] : Nonempty (ChebyshevGrid L) :=
  ⟨⟨0, 0⟩⟩

/-! ### Shared Finite-Rollout and Partition Helpers -/

section SharedHelpers

private def linePt {L : ℕ} [NeZero L] (x : Fin L) : ChebyshevGrid L := ⟨x, 0⟩

private lemma dist_linePt {L : ℕ} [NeZero L] (x y : Fin L) :
    dist (linePt x) (linePt y) = |(x.1 : ℝ) - y.1| := by
  rw [dist_chebyshevGrid_eq]; dsimp [linePt]; rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

private lemma linePt_eq_iff {L : ℕ} [NeZero L] {x y : Fin L} :
    linePt x = linePt y ↔ x = y := by
  simp [linePt, ChebyshevGrid.ext_iff]

private lemma pmf_eq_pure_iff' {α : Type*} {ν : PMF α} {x : α} : ν = PMF.pure x ↔ ν x = 1 := by
  refine ⟨by rintro rfl; exact PMF.pure_apply_self x, fun hx ↦ ?_⟩
  classical
  ext y; by_cases hy : y = x
  · subst hy; rw [hx, PMF.pure_apply_self]
  · have hle : ∑ z ∈ ({x, y} : Finset α), ν z ≤ ∑' z, ν z := sum_le_tsum {x, y}
    rw [PMF.pure_apply_of_ne _ _ hy]; rw [Finset.sum_pair (Ne.symm hy), hx, ν.tsum_coe] at hle
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (by simpa))

private lemma pairRewardMax_le_of_bound {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) (i j : N) {B : ℝ}
    (hB : ∀ s_i a_i s_j a_j, |M.pairReward i j s_i a_i s_j a_j| ≤ B) :
    M.pairRewardMax i j ≤ B := by
  rw [M.pairRewardMax_def]
  exact Finset.sup'_le Finset.univ_nonempty
    (fun q : (X × Y i) × A i × (X × Y j) × A j ↦ |M.pairReward i j q.1 q.2.1 q.2.2.1 q.2.2.2|)
    fun q _ ↦ hB q.1 q.2.1 q.2.2.1 q.2.2.2

private def stepGroup {N X : Type*} {Y : N → Type*} (step : ∀ i : N, (X × Y i) → (X × Y i))
    {m : Finset N} (s : GroupState X Y m) : GroupState X Y m :=
  fun i ↦ step i.1 (s i)

private lemma cutoffStateTransition_det_unit {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Finite X] {Y : N → Type*} [∀ i, Finite (Y i)]
    (S : StandardLIMDP N X Y (fun _ ↦ Unit))
    (step : ∀ i : N, (X × Y i) → (X × Y i))
    (hstep : ∀ i s_i, S.indepKernel i s_i () = PMF.pure (step i s_i))
    {m : Finset N} (s : GroupState X Y m) (P : Finpartition m) :
    S.toGeneralizedLIMDP.cutoffStateTransition s P (fun _ ↦ ()) =
      PMF.pure (stepGroup step s) := by
  let _ := Fintype.ofFinite X
  let _ : ∀ i, Fintype (Y i) := fun _ ↦ Fintype.ofFinite _
  rw [S.cutoffStateTransition_eq_subgroupTransition, S.subgroupTransition_eq_prodPMF]
  refine pmf_eq_pure_iff'.2 ?_
  rw [prodPMF_apply]
  exact Finset.prod_eq_one fun i _ ↦ by rw [hstep, stepGroup, PMF.pure_apply_self]

private def SepPair {N : Type*} [DecidableEq N] {m : Finset N} (i₀ j₀ : N)
    (Q : Finpartition m) : Prop :=
  ¬ ∃ q ∈ Q.parts, i₀ ∈ q ∧ j₀ ∈ q

private lemma sepPair_mono {N : Type*} [DecidableEq N] {m : Finset N} {i₀ j₀ : N}
    {Q' Q : Finpartition m} (h : Q' ≤ Q) (hs : SepPair i₀ j₀ Q) : SepPair i₀ j₀ Q' := by
  intro ⟨q', hq', hi, hj⟩
  obtain ⟨q, hq, hsub⟩ := h hq'
  exact hs ⟨q, hq, hsub hi, hsub hj⟩

private lemma sepPair_groupDistPartition_of_isolated {N : Type*} [DecidableEq N]
    {X : Type*} [PseudoMetricSpace X] {Y : N → Type*} {V : ℝ} {p : Finset N}
    {s : GroupState X Y p} {i₀ j₀ : N} (hne : i₀ ≠ j₀)
    (hiso : ∀ (x : N) (hx : x ∈ p) (hj : j₀ ∈ p),
      x ≠ j₀ → V < stateDist (s ⟨x, hx⟩) (s ⟨j₀, hj⟩)) :
    SepPair i₀ j₀ (groupDistPartition V p s) := by
  intro ⟨q, hq, hiq, hjq⟩
  have hrel := ((same_part_groupDistPartition_iff hq hiq).1 hjq).2
  have heqv : ∀ {u v : N}, Relation.EqvGen (DistStepRel V s) u v → (u = j₀ ↔ v = j₀) := by
    intro u v huv
    induction huv with
    | rel u v hstep =>
      obtain ⟨hu, hv, hd⟩ := distStepRel_iff.1 hstep
      refine ⟨fun hu_eq ↦ ?_, fun hv_eq ↦ ?_⟩
      · subst hu_eq; by_contra hne_v
        linarith [hiso v hv hu hne_v, stateDist_comm (s ⟨u, hu⟩) (s ⟨v, hv⟩)]
      · subst hv_eq; by_contra hne_u; linarith [hiso u hu hv hne_u]
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hne ((heqv hrel).2 rfl)

private lemma groupDistPartition_fin3_eq_top {X : Type*} [PseudoMetricSpace X]
    {Y : Fin 3 → Type*} {V : ℝ} {s : GroupState X Y (univ : Finset (Fin 3))}
    (h01 : stateDist (s ⟨0, mem_univ 0⟩) (s ⟨1, mem_univ 1⟩) ≤ V)
    (h12 : stateDist (s ⟨1, mem_univ 1⟩) (s ⟨2, mem_univ 2⟩) ≤ V) :
    groupDistPartition V (univ : Finset (Fin 3)) s = ⊤ := by
  refine le_antisymm le_top fun q hq ↦ ?_
  obtain rfl : q = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hq)
  obtain ⟨r, hr, h1r⟩ := (groupDistPartition V univ s).exists_mem (mem_univ (1 : Fin 3))
  have h0r : (0 : Fin 3) ∈ r :=
    same_part_of_stateDist_le hr h1r (mem_univ 0) ((stateDist_comm _ _).trans_le h01)
  have h2r : (2 : Fin 3) ∈ r := same_part_of_stateDist_le hr h1r (mem_univ 2) h12
  refine ⟨r, hr, fun j _ ↦ ?_⟩
  fin_cases j <;> assumption

private lemma cutoffSubReward_zero_of_sepPair {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] {Y A : N → Type*} (S : StandardLIMDP N X Y A)
    {i₀ j₀ : N} (hzero : ∀ i j s_i a_i s_j a_j, (i, j) ≠ (i₀, j₀) →
      S.pairReward i j s_i a_i s_j a_j = 0)
    {m g : Finset N} (hg : g ⊆ m) (s : GroupState X Y m) {Q : Finpartition m}
    (hsep : SepPair i₀ j₀ Q) (a : GroupAction A m) :
    S.toGeneralizedLIMDP.cutoffSubReward hg s Q a = 0 := by
  rw [GeneralizedLIMDP.cutoffSubReward_def]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [S.subgroupReward_eq_sum_pairs]
  rcases mem_image.1 (mem_erase.1 r.2).2 with ⟨q, hq, hqr⟩
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hzero _ _ _ _ _ _ ?_
  rintro ⟨rfl, rfl⟩
  have hiq : i.1 ∈ q := inter_subset_left (by rw [hqr]; exact i.2)
  have hjq : j.1 ∈ q := inter_subset_left (by rw [hqr]; exact j.2)
  exact hsep ⟨q, hq, hiq, hjq⟩

private lemma cutoffStepsVal_det_unit {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y : N → Type*} [∀ i, Fintype (Y i)]
    (S : StandardLIMDP N X Y (fun _ ↦ Unit))
    (step : ∀ i : N, (X × Y i) → (X × Y i))
    (hstep : ∀ i s_i, S.indepKernel i s_i () = PMF.pure (step i s_i))
    (V : ℝ) {m g : Finset N} (μ : GeneralCutoffHorizon m X Y (fun _ ↦ Unit)) (hg : g ⊆ m)
    (h k : ℕ) (s : GroupState X Y m) (P P' : Finpartition m) :
    S.toGeneralizedLIMDP.cutoffStepsVal V μ hg h (k + 1) s P P' =
      S.toGeneralizedLIMDP.cutoffSubReward hg s P (fun _ ↦ ()) +
        S.γ * S.toGeneralizedLIMDP.cutoffStepsVal V μ hg (h + 1) k (stepGroup step s)
          (cutoffNextPartition V P (stepGroup step s))
          (cutoffNextPartition V P' (stepGroup step s)) := by
  classical
  rw [GeneralizedLIMDP.cutoffStepsVal_succ]
  have hrew : ∀ (x : GroupAction (fun _ ↦ Unit) m),
      (μ h s P' x).toReal * (S.toGeneralizedLIMDP.cutoffSubReward hg s P x +
        S.toGeneralizedLIMDP.γ * ∑ s' : GroupState X Y m,
          (S.toGeneralizedLIMDP.cutoffStateTransition s P x s').toReal *
            S.toGeneralizedLIMDP.cutoffStepsVal V μ hg (h + 1) k s'
              (cutoffNextPartition V P s') (cutoffNextPartition V P' s')) =
      (μ h s P' x).toReal * (S.toGeneralizedLIMDP.cutoffSubReward hg s P (fun _ ↦ ()) +
        S.toGeneralizedLIMDP.γ * ∑ s' : GroupState X Y m,
          (S.toGeneralizedLIMDP.cutoffStateTransition s P (fun _ ↦ ()) s').toReal *
            S.toGeneralizedLIMDP.cutoffStepsVal V μ hg (h + 1) k s'
              (cutoffNextPartition V P s') (cutoffNextPartition V P' s')) := by
    intro x
    have hx : x = fun _ ↦ () := by funext _; rfl
    rw [hx]
  simp_rw [hrew, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
    cutoffStateTransition_det_unit S step hstep s P]
  rw [Fintype.sum_eq_single (stepGroup step s) fun _ hne ↦ by
    rw [PMF.pure_apply_of_ne _ _ hne]; simp]
  simp

end SharedHelpers

/-! ### Item 1: Global Partition Intersection vs. Blockwise Refinement -/

/-- Recursive `k`-step Cutoff value under the literal global ambient partition transition
$(s', Z_{\mathrm{comp}}(s') \cap \mathcal P)$ (`main.tex:221`), contrasting with blockwise
`cutoffNextPartition` (`## Formalization Notes` Item 1). -/
def globalCutoffStepsVal {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X]
    [Fintype X] {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
    (M : GeneralizedLIMDP N X Y A) (V : ℝ) {m g : Finset N}
    (π : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m) :
    ℕ → ℕ → GroupState X Y m → Finpartition m → Finpartition m → ℝ
  | _, 0, _, _, _ => 0
  | h, k + 1, s, P, P' =>
      ∑ a : GroupAction A m, (π h s P' a).toReal *
        (M.cutoffSubReward hg s P a +
          M.γ * ∑ s' : GroupState X Y m, (M.cutoffStateTransition s P a s').toReal *
            globalCutoffStepsVal M V π hg (h + 1) k s'
              (groupDistPartition V m s' ⊓ P) (groupDistPartition V m s' ⊓ P'))

section Item1Counterexample

private lemma globalCutoffStepsVal_det_unit {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y : N → Type*} [∀ i, Fintype (Y i)]
    (S : StandardLIMDP N X Y (fun _ ↦ Unit))
    (step : ∀ i : N, (X × Y i) → (X × Y i))
    (hstep : ∀ i s_i, S.indepKernel i s_i () = PMF.pure (step i s_i))
    (V : ℝ) {m g : Finset N} (μ : GeneralCutoffHorizon m X Y (fun _ ↦ Unit)) (hg : g ⊆ m)
    (h k : ℕ) (s : GroupState X Y m) (P P' : Finpartition m) :
    globalCutoffStepsVal S.toGeneralizedLIMDP V μ hg h (k + 1) s P P' =
      S.toGeneralizedLIMDP.cutoffSubReward hg s P (fun _ ↦ ()) +
        S.γ * globalCutoffStepsVal S.toGeneralizedLIMDP V μ hg (h + 1) k (stepGroup step s)
          (groupDistPartition V m (stepGroup step s) ⊓ P)
          (groupDistPartition V m (stepGroup step s) ⊓ P') := by
  classical
  rw [globalCutoffStepsVal]
  have hrew : ∀ (x : GroupAction (fun _ ↦ Unit) m),
      (μ h s P' x).toReal * (S.toGeneralizedLIMDP.cutoffSubReward hg s P x +
        S.toGeneralizedLIMDP.γ * ∑ s' : GroupState X Y m,
          (S.toGeneralizedLIMDP.cutoffStateTransition s P x s').toReal *
            globalCutoffStepsVal S.toGeneralizedLIMDP V μ hg (h + 1) k s'
              (groupDistPartition V m s' ⊓ P) (groupDistPartition V m s' ⊓ P')) =
      (μ h s P' x).toReal * (S.toGeneralizedLIMDP.cutoffSubReward hg s P (fun _ ↦ ()) +
        S.toGeneralizedLIMDP.γ * ∑ s' : GroupState X Y m,
          (S.toGeneralizedLIMDP.cutoffStateTransition s P (fun _ ↦ ()) s').toReal *
            globalCutoffStepsVal S.toGeneralizedLIMDP V μ hg (h + 1) k s'
              (groupDistPartition V m s' ⊓ P) (groupDistPartition V m s' ⊓ P')) := by
    intro x
    have hx : x = fun _ ↦ () := by funext _; rfl
    rw [hx]
  simp_rw [hrew, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
    cutoffStateTransition_det_unit S step hstep s P]
  rw [Fintype.sum_eq_single (stepGroup step s) fun _ hne ↦ by
    rw [PMF.pure_apply_of_ne _ _ hne]; simp]
  simp

private lemma globalCutoffStepsVal_eq_zero_of_sepPair {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] (S : StandardLIMDP N X Y A)
    {i₀ j₀ : N} (hzero : ∀ i j s_i a_i s_j a_j, (i, j) ≠ (i₀, j₀) →
      S.pairReward i j s_i a_i s_j a_j = 0)
    (V : ℝ) {m g : Finset N} (μ : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m) :
    ∀ (h k : ℕ) (s : GroupState X Y m) {Q : Finpartition m} (P' : Finpartition m),
      SepPair i₀ j₀ Q → globalCutoffStepsVal S.toGeneralizedLIMDP V μ hg h k s Q P' = 0
  | _, 0, _, _, _, _ => rfl
  | h, k + 1, s, Q, P', hsep => by
    rw [globalCutoffStepsVal]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [cutoffSubReward_zero_of_sepPair S hzero hg s hsep a, zero_add]
    have hcont : ∑ s' : GroupState X Y m,
        (S.toGeneralizedLIMDP.cutoffStateTransition s Q a s').toReal *
          globalCutoffStepsVal S.toGeneralizedLIMDP V μ hg (h + 1) k s'
            (groupDistPartition V m s' ⊓ Q) (groupDistPartition V m s' ⊓ P') = 0 :=
      Finset.sum_eq_zero fun s' _ ↦ by
        rw [globalCutoffStepsVal_eq_zero_of_sepPair S hzero V μ hg (h + 1) k s' _
          (sepPair_mono inf_le_right hsep), mul_zero]
    rw [hcont, mul_zero, mul_zero]

private def stepItem1 (i : Fin 3) (st : ChebyshevGrid 4 × Bool) : ChebyshevGrid 4 × Bool :=
  if i = 0 then
    if st.1 = linePt 0 ∧ st.2 = false then (linePt 0, true)
    else if st.1 = linePt 0 ∧ st.2 = true then (linePt 1, true)
    else (st.1, true)
  else if i = 2 then
    if st.1 = linePt 2 ∧ st.2 = false then (linePt 3, true)
    else if st.1 = linePt 3 ∧ st.2 = true then (linePt 2, true)
    else (st.1, true)
  else (st.1, true)

private lemma dist_stepItem1_le_one (i : Fin 3) (st : ChebyshevGrid 4 × Bool) :
    stateDist st (stepItem1 i st) ≤ 1 := by
  rw [stateDist_apply]; dsimp [stepItem1]
  split_ifs with h0 hc1 hc2 h2 hc3 hc4
  · rw [hc1.1, dist_self]; exact zero_le_one
  · rw [hc2.1, dist_linePt]; norm_num
  · rw [dist_self]; exact zero_le_one
  · rw [hc3.1, dist_linePt]; norm_num
  · rw [hc4.1, dist_linePt]; norm_num
  · rw [dist_self]; exact zero_le_one
  · rw [dist_self]; exact zero_le_one

private def limdpItem1 :
    StandardLIMDP (Fin 3) (ChebyshevGrid 4) (fun _ ↦ Bool) (fun _ ↦ Unit) where
  R := 1
  R_nonneg := zero_le_one
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward i j s_i _ s_j _ := if i = 0 ∧ j = 2 ∧ stateDist s_i s_j ≤ 1 then 1 else 0
  reward_local _ _ _ _ _ _ hd := by
    split_ifs with hc
    · exact (not_le_of_gt hd hc.2.2).elim
    · rfl
  indepKernel i s_i _ := PMF.pure (stepItem1 i s_i)
  speed_limit i s_i _ s'_i hd := by
    rw [PMF.pure_apply]; split_ifs with heq
    · subst heq; linarith [dist_stepItem1_le_one i s_i]
    · rfl

/-- Counterexample showing that the literal global partition update
$(s', Z_{\mathrm{comp}}(s') \cap \mathcal P)$ (`main.tex:221`) violates state-restriction
invariance (`appendix.tex:558`), ambient agent-subset restriction invariance (`appendix.tex:560`),
and blockwise value decomposition (`main.tex:241`) (`## Formalization Notes` Item 1). -/
theorem exists_globalCutoff_counterexample_prop5 :
    ∃ (S : StandardLIMDP (Fin 3) (ChebyshevGrid 4) (fun _ ↦ Bool) (fun _ ↦ Unit))
      (V_exec V_comp : ℝ)
      (π : ProperCutoffHorizon (Fin 3) (ChebyshevGrid 4) (fun _ ↦ Bool) (fun _ ↦ Unit))
      (H : ℕ) (p : Finset (Fin 3)) (P : Finpartition (univ : Finset (Fin 3)))
      (s₁ s₂ : JointState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool)),
      S.IsDeterministic ∧
      0 ≤ S.R ∧ S.R < V_exec ∧ V_exec ≤ V_comp ∧
      P ≤ groupDistPartition V_comp univ (restrictState univ s₁) ∧
      P ≤ groupDistPartition V_comp univ (restrictState univ s₂) ∧
      p ∈ P.parts ∧
      restrictState p s₁ = restrictState p s₂ ∧
      globalCutoffStepsVal S.toGeneralizedLIMDP V_comp (π.toGeneral univ) (subset_univ p)
          0 (H + 1) (restrictState univ s₁) P P ≠
        globalCutoffStepsVal S.toGeneralizedLIMDP V_comp (π.toGeneral univ) (subset_univ p)
          0 (H + 1) (restrictState univ s₂) P P ∧
      globalCutoffStepsVal S.toGeneralizedLIMDP V_comp (π.toGeneral univ) (subset_univ p)
          0 (H + 1) (restrictState univ s₁) P P ≠
        globalCutoffStepsVal S.toGeneralizedLIMDP V_comp (π.toGeneral p) (Subset.refl p)
          0 (H + 1) (restrictState p s₁) ⊤ ⊤ := by
  let S := limdpItem1
  let p : Finset (Fin 3) := {0, 2}
  let P : Finpartition (univ : Finset (Fin 3)) := splitPartition (subset_univ p)
  let π : ProperCutoffHorizon (Fin 3) (ChebyshevGrid 4) (fun _ ↦ Bool) (fun _ ↦ Unit) :=
    fun _ _ _ ↦ PMF.pure (fun _ ↦ ())
  let s₁ : JointState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) :=
    fun i ↦ if i = 0 then (linePt 0, false) else (linePt 2, false)
  let s₂ : JointState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) :=
    fun i ↦ if i = 2 then (linePt 2, false) else (linePt 0, false)
  have hstep : ∀ i s_i, S.indepKernel i s_i () = PMF.pure (stepItem1 i s_i) := fun _ _ ↦ rfl
  have hzpair : ∀ i j s_i a_i s_j a_j, (i, j) ≠ ((0 : Fin 3), (2 : Fin 3)) →
      S.pairReward i j s_i a_i s_j a_j = 0 := fun i j _ _ _ _ hne ↦ by
    dsimp [S, limdpItem1]; split_ifs with hc
    · exact (hne (Prod.ext hc.1 hc.2.1)).elim
    · rfl
  have hp_mem : p ∈ P.parts :=
    mem_parts_splitPartition_of_nonempty (subset_univ p) ⟨0, by decide⟩
  have hPrest : P.restrict (subset_univ p) = ⊤ := le_antisymm le_top fun q hq ↦ by
    obtain rfl : q = p := mem_singleton.1 (Finpartition.parts_top_subset p hq)
    exact ⟨p, mem_erase.2 ⟨by decide, mem_image.2 ⟨p, hp_mem, inter_self p⟩⟩, Subset.rfl⟩
  have hrew_P : ∀ u : GroupState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) univ,
      S.toGeneralizedLIMDP.cutoffSubReward (subset_univ p) u P (fun _ ↦ ()) =
        if stateDist (u ⟨0, mem_univ 0⟩) (u ⟨2, mem_univ 2⟩) ≤ 1 then 1 else 0 := fun u ↦ by
    rw [GeneralizedLIMDP.cutoffSubReward_def, hPrest]
    have htop_parts : (⊤ : Finpartition p).parts = {p} := by
      obtain ⟨r, hr⟩ := (⊤ : Finpartition p).parts_nonempty (by decide)
      obtain rfl : r = p := mem_singleton.1 (Finpartition.parts_top_subset p hr)
      exact Subset.antisymm (Finpartition.parts_top_subset p) (singleton_subset_iff.2 hr)
    have hp_top : p ∈ (⊤ : Finpartition p).parts := by rw [htop_parts]; exact mem_singleton_self p
    rw [Finset.sum_eq_single ⟨p, hp_top⟩
      (fun x _ hx ↦ (hx (Subtype.ext (mem_singleton.1 (htop_parts ▸ x.2)))).elim)
      (fun h ↦ (h (mem_attach _ _)).elim)]
    rw [S.subgroupReward_eq_sum_pairs]
    have h0p : (0 : Fin 3) ∈ p := by decide
    have h2p : (2 : Fin 3) ∈ p := by decide
    have hne02 : (⟨0, h0p⟩ : p) ≠ ⟨2, h2p⟩ := fun h ↦ by
      have h02 : (0 : Fin 3) = 2 := congrArg Subtype.val h
      exact absurd h02 (by decide)
    have hsum : ∀ f : p → ℝ, (∑ i : p, f i) = f ⟨0, h0p⟩ + f ⟨2, h2p⟩ := fun f ↦ by
      have hp_eq : (univ : Finset p) = {⟨0, h0p⟩, ⟨2, h2p⟩} := by
        ext ⟨i, hi⟩; fin_cases i <;> simp [p] at hi ⊢
      rw [hp_eq, Finset.sum_pair hne02]
    rw [hsum]; simp only [hsum]
    dsimp [S, limdpItem1, restrictGroupState_apply]
    norm_num
  let u₁₀ : GroupState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) univ := restrictState univ s₁
  let u₁₁ : GroupState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) univ := stepGroup stepItem1 u₁₀
  let u₁₂ : GroupState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) univ := stepGroup stepItem1 u₁₁
  have hZ₁₁ : groupDistPartition 2 univ u₁₁ = ⊤ :=
    groupDistPartition_fin3_eq_top
      (by simp [u₁₁, u₁₀, s₁, stepGroup, stepItem1, stateDist_apply, dist_linePt])
      (by simp [u₁₁, u₁₀, s₁, stepGroup, stepItem1, stateDist_apply, dist_linePt]; norm_num)
  have hZ₁₂ : groupDistPartition 2 univ u₁₂ = ⊤ :=
    groupDistPartition_fin3_eq_top
      (by simp [u₁₂, u₁₁, u₁₀, s₁, stepGroup, stepItem1, stateDist_apply, dist_linePt]; norm_num)
      (by simp [u₁₂, u₁₁, u₁₀, s₁, stepGroup, stepItem1, linePt_eq_iff, stateDist_apply])
  have hval_s₁ : globalCutoffStepsVal S.toGeneralizedLIMDP 2 (π.toGeneral univ) (subset_univ p)
      0 3 u₁₀ P P = 1 / 4 := by
    rw [globalCutoffStepsVal_det_unit S stepItem1 hstep, hZ₁₁, top_inf_eq,
      globalCutoffStepsVal_det_unit S stepItem1 hstep, hZ₁₂, top_inf_eq,
      globalCutoffStepsVal_det_unit S stepItem1 hstep, globalCutoffStepsVal]
    rw [hrew_P u₁₀, hrew_P u₁₁, hrew_P u₁₂]
    have hd₀ : ¬ stateDist (u₁₀ ⟨0, mem_univ 0⟩) (u₁₀ ⟨2, mem_univ 2⟩) ≤ 1 := by
      simp [u₁₀, s₁, stateDist_apply, dist_linePt]
    have hd₁ : ¬ stateDist (u₁₁ ⟨0, mem_univ 0⟩) (u₁₁ ⟨2, mem_univ 2⟩) ≤ 1 := by
      simp [u₁₁, u₁₀, s₁, stepGroup, stepItem1, stateDist_apply, dist_linePt]
    have hd₂ : stateDist (u₁₂ ⟨0, mem_univ 0⟩) (u₁₂ ⟨2, mem_univ 2⟩) ≤ 1 := by
      simp [u₁₂, u₁₁, u₁₀, s₁, stepGroup, stepItem1, linePt_eq_iff, stateDist_apply, dist_linePt]
      norm_num
    simp only [hd₀, hd₁, hd₂, ↓reduceIte]; dsimp [S, limdpItem1]; norm_num
  refine ⟨S, 3 / 2, 2, π, 2, p, P, s₁, s₂,
    StandardLIMDP.isDeterministic_iff.2 fun i s_i _ ↦ ⟨stepItem1 i s_i, rfl⟩,
    zero_le_one, by norm_num [S, limdpItem1], by norm_num, ?_, ?_, hp_mem, ?_, ?_, ?_⟩
  · rw [groupDistPartition_fin3_eq_top]
    · exact le_top
    · simp [s₁, stateDist_apply, dist_linePt]
    · simp [s₁, stateDist_apply]
  · rw [groupDistPartition_fin3_eq_top]
    · exact le_top
    · simp [s₂, stateDist_apply]
    · simp [s₂, stateDist_apply, dist_linePt]
  · funext ⟨i, hi⟩
    have h02 : i = 0 ∨ i = 2 := by simpa [p] using hi
    rcases h02 with rfl | rfl <;> simp [s₁, s₂]
  · let u₂₀ : GroupState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) univ := restrictState univ s₂
    let u₂₁ : GroupState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) univ := stepGroup stepItem1 u₂₀
    have hsep₂ : SepPair 0 2 (groupDistPartition 2 univ u₂₁ ⊓ P) :=
      sepPair_mono inf_le_left (sepPair_groupDistPartition_of_isolated (by decide) fun x _ _ hx ↦ by
        fin_cases x
        · simp [u₂₁, u₂₀, s₂, stepGroup, stepItem1, stateDist_apply, dist_linePt]; norm_num
        · simp [u₂₁, u₂₀, s₂, stepGroup, stepItem1, stateDist_apply, dist_linePt]; norm_num
        · exact (hx rfl).elim)
    have hval_s₂ : globalCutoffStepsVal S.toGeneralizedLIMDP 2 (π.toGeneral univ) (subset_univ p)
        0 3 u₂₀ P P = 0 := by
      rw [globalCutoffStepsVal_det_unit S stepItem1 hstep, hrew_P u₂₀,
        globalCutoffStepsVal_eq_zero_of_sepPair S hzpair 2 _ _ _ _ _ _ hsep₂]
      have hd₀ : ¬ stateDist (u₂₀ ⟨0, mem_univ 0⟩) (u₂₀ ⟨2, mem_univ 2⟩) ≤ 1 := by
        simp [u₂₀, s₂, stateDist_apply, dist_linePt]
      rw [ite_eq_right_iff.2 fun h ↦ (hd₀ h).elim, mul_zero, add_zero]
    change globalCutoffStepsVal S.toGeneralizedLIMDP 2 (π.toGeneral univ) (subset_univ p)
        0 3 u₁₀ P P ≠
      globalCutoffStepsVal S.toGeneralizedLIMDP 2 (π.toGeneral univ) (subset_univ p)
        0 3 u₂₀ P P
    rw [hval_s₁, hval_s₂]; norm_num
  · let v₀ : GroupState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) p := restrictState p s₁
    let v₁ : GroupState (ChebyshevGrid 4) (fun _ : Fin 3 ↦ Bool) p := stepGroup stepItem1 v₀
    have hsep_p : SepPair 0 2 (groupDistPartition 2 p v₁ ⊓ ⊤) :=
      sepPair_mono inf_le_left (sepPair_groupDistPartition_of_isolated (by decide)
        fun x hx _ hx2 ↦ by
          have hx02 : x = 0 ∨ x = 2 := by simpa [p] using hx
          rcases hx02 with rfl | rfl
          · simp [v₁, v₀, s₁, stepGroup, stepItem1, stateDist_apply, dist_linePt]; norm_num
          · exact (hx2 rfl).elim)
    have hval_p : globalCutoffStepsVal S.toGeneralizedLIMDP 2 (π.toGeneral p) (Subset.refl p)
        0 3 v₀ ⊤ ⊤ = 0 := by
      rw [globalCutoffStepsVal_det_unit S stepItem1 hstep,
        globalCutoffStepsVal_eq_zero_of_sepPair S hzpair 2 _ _ _ _ _ _ hsep_p, mul_zero, add_zero]
      rw [← GeneralizedLIMDP.cutoffReward_def, GeneralizedLIMDP.cutoffReward_top,
        S.subgroupReward_eq_sum_pairs]
      have h0p : (0 : Fin 3) ∈ p := by decide
      have h2p : (2 : Fin 3) ∈ p := by decide
      have hne02 : (⟨0, h0p⟩ : p) ≠ ⟨2, h2p⟩ := fun h ↦ by
        have h02 : (0 : Fin 3) = 2 := congrArg Subtype.val h
        exact absurd h02 (by decide)
      have hsum : ∀ f : p → ℝ, (∑ i : p, f i) = f ⟨0, h0p⟩ + f ⟨2, h2p⟩ := fun f ↦ by
        have hp_eq : (univ : Finset p) = {⟨0, h0p⟩, ⟨2, h2p⟩} := by
          ext ⟨i, hi⟩; fin_cases i <;> simp [p] at hi ⊢
        rw [hp_eq, Finset.sum_pair hne02]
      rw [hsum]; simp only [hsum]
      simp [S, limdpItem1, v₀, s₁, stateDist_apply, dist_linePt]
    change globalCutoffStepsVal S.toGeneralizedLIMDP 2 (π.toGeneral univ) (subset_univ p)
        0 3 u₁₀ P P ≠
      globalCutoffStepsVal S.toGeneralizedLIMDP 2 (π.toGeneral p) (Subset.refl p)
        0 3 v₀ ⊤ ⊤
    rw [hval_s₁, hval_p]; norm_num

private def limdpProp5Part :
    StandardLIMDP (Fin 2) (ChebyshevGrid 1) (fun _ ↦ Unit) (fun _ ↦ Fin 2) where
  R := 0
  R_nonneg := le_rfl
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward i j _ a_i _ a_j :=
    if i = 0 ∧ j = 0 ∧ a_i = 0 then 1
    else if i = 0 ∧ j = 1 ∧ a_i = 1 ∧ a_j = 1 then 10
    else 0
  reward_local _ _ s_i _ s_j _ hd := by
    have heq : s_i.1 = s_j.1 := by ext1 <;> exact Subsingleton.elim _ _
    rw [stateDist_apply, heq, dist_self] at hd
    exact (lt_irrefl 0 hd).elim
  indepKernel _ s_i _ := PMF.pure s_i
  speed_limit _ s_i _ s'_i hd := by
    rw [PMF.pure_apply]; split_ifs with heq
    · have h : s_i.1 = s'_i.1 := by ext1 <;> exact Subsingleton.elim _ _
      rw [stateDist_apply, h, dist_self] at hd
      linarith
    · rfl

/-- Counterexample showing that Proposition 5(2) (`appendix.tex:559`) requires the target subset
$p$ to be closed (a union of parts) under $\mathcal P'$ as well as $\mathcal P$
(`## Formalization Notes` Item 1). -/
theorem exists_prop5_part_closure_counterexample :
    ∃ (S : StandardLIMDP (Fin 2) (ChebyshevGrid 1) (fun _ ↦ Unit) (fun _ ↦ Fin 2))
      (V_exec V_comp : ℝ)
      (π : ProperCutoffHorizon (Fin 2) (ChebyshevGrid 1) (fun _ ↦ Unit) (fun _ ↦ Fin 2))
      (H : ℕ) (p : Finset (Fin 2)) (P₁ P₂ : Finpartition (univ : Finset (Fin 2)))
      (s₀ : JointState (ChebyshevGrid 1) (fun _ : Fin 2 ↦ Unit)),
      let M := S.toGeneralizedLIMDP
      let u₀ := restrictState univ s₀
      S.IsDeterministic ∧
      0 ≤ S.R ∧ S.R < V_exec ∧ V_exec ≤ V_comp ∧
      M.IsConsistentPerformancePolicy V_comp H π ∧
      P₁ ≤ groupDistPartition V_comp univ u₀ ∧
      P₂ ≤ groupDistPartition V_comp univ u₀ ∧
      (∀ q ∈ P₁.parts, q ⊆ p ∨ Disjoint q p) ∧
      p ∈ P₁.parts ∧
      P₁.restrict (subset_univ p) = P₂.restrict (subset_univ p) ∧
      M.cutoffGroupValue V_comp π H 0 (subset_univ p) u₀ P₁ ≠
        M.cutoffGroupValue V_comp π H 0 (subset_univ p) u₀ P₂ := by
  let S := limdpProp5Part
  let V_exec : ℝ := 1 / 2
  let V_comp : ℝ := 1
  let H : ℕ := 0
  let M := S.toGeneralizedLIMDP
  let π := M.optCutoffPolicy V_comp H
  let p : Finset (Fin 2) := {0}
  let P₁ : Finpartition (univ : Finset (Fin 2)) := splitPartition (subset_univ p)
  let P₂ : Finpartition (univ : Finset (Fin 2)) := ⊤
  let s₀ : JointState (ChebyshevGrid 1) (fun _ : Fin 2 ↦ Unit) := fun _ ↦ (⟨0, 0⟩, ())
  let u₀ := restrictState univ s₀
  have htop : groupDistPartition V_comp univ u₀ = ⊤ := le_antisymm le_top fun q hq ↦ by
    obtain rfl : q = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hq)
    obtain ⟨r, hr, h0r⟩ := (groupDistPartition V_comp univ u₀).exists_mem (mem_univ (0 : Fin 2))
    have h1r : (1 : Fin 2) ∈ r := same_part_of_stateDist_le hr h0r (mem_univ 1)
      (by simp [u₀, s₀, stateDist_apply, V_comp])
    exact ⟨r, hr, fun j _ ↦ by fin_cases j <;> assumption⟩
  have hp_mem : p ∈ P₁.parts :=
    mem_parts_splitPartition_of_nonempty (subset_univ p) ⟨0, by decide⟩
  have hP₁_rest : P₁.restrict (subset_univ p) = ⊤ := le_antisymm le_top fun q hq ↦ by
    obtain rfl : q = p := mem_singleton.1 (Finpartition.parts_top_subset p hq)
    exact ⟨p, mem_erase.2 ⟨by decide, mem_image.2 ⟨p, hp_mem, inter_self p⟩⟩, Subset.rfl⟩
  have hP₂_rest : P₂.restrict (subset_univ p) = ⊤ := le_antisymm le_top fun q hq ↦ by
    obtain rfl : q = p := mem_singleton.1 (Finpartition.parts_top_subset p hq)
    obtain ⟨u, hu⟩ := (⊤ : Finpartition (univ : Finset (Fin 2))).parts_nonempty (by decide)
    obtain rfl : u = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hu)
    exact ⟨p, mem_erase.2 ⟨by decide, mem_image.2 ⟨univ, hu, by decide⟩⟩, Subset.rfl⟩
  have h0p : (0 : Fin 2) ∈ p := by decide
  have hsum_p : ∀ f : p → ℝ, (∑ i : p, f i) = f ⟨0, h0p⟩ := fun f ↦
    Fintype.sum_eq_single (⟨0, h0p⟩ : p) fun x hx ↦
      (hx (Subtype.ext (mem_singleton.1 x.2))).elim
  have hrew_p : ∀ a : GroupAction (fun _ : Fin 2 ↦ Fin 2) p,
      M.subgroupReward p (restrictGroupState (subset_univ p) u₀) a =
        if a ⟨0, h0p⟩ = 0 then 1 else 0 := fun a ↦ by
    rw [S.subgroupReward_eq_sum_pairs, hsum_p]; simp only [hsum_p]
    dsimp [S, limdpProp5Part]
    norm_num
  have hval₁ : M.cutoffGroupValue V_comp π H 0 (subset_univ p) u₀ P₁ = 1 := by
    rw [M.cutoffGroupValue_optCutoffPolicy_of_mem_parts V_comp (Nat.zero_le H) u₀ hp_mem]
    change M.optCutoffStepsGroupVal V_comp 1 p (restrictGroupState (subset_univ p) u₀) = 1
    rw [M.optCutoffStepsGroupVal_succ]
    refine le_antisymm (Finset.sup'_le univ_nonempty _ fun a _ ↦ ?_) ?_
    · rw [hrew_p]
      simp only [M.optCutoffStepsGroupVal_zero, mul_zero, Finset.sum_const_zero, add_zero]
      split_ifs <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (mem_univ fun _ ↦ (0 : Fin 2)))
      rw [hrew_p]
      simp [M.optCutoffStepsGroupVal_zero]
  let ao := M.optCutoffDetAction V_comp H 0 univ u₀
  have hrew_univ : ∀ a : GroupAction (fun _ : Fin 2 ↦ Fin 2) univ,
      M.subgroupReward univ u₀ a =
        (if a ⟨0, mem_univ 0⟩ = 0 then 1 else 0) +
          (if a ⟨0, mem_univ 0⟩ = 1 ∧ a ⟨1, mem_univ 1⟩ = 1 then 10 else 0) := fun a ↦ by
    rw [S.subgroupReward_eq_sum_pairs]
    have hsum_u : ∀ f : ↥(univ : Finset (Fin 2)) → ℝ,
        (∑ i : ↥(univ : Finset (Fin 2)), f i) =
          f ⟨0, mem_univ 0⟩ + f ⟨1, mem_univ 1⟩ := fun f ↦ by
      have hu_eq : (Finset.univ : Finset ↥(univ : Finset (Fin 2))) =
          {⟨0, mem_univ 0⟩, ⟨1, mem_univ 1⟩} := by
        ext ⟨i, _⟩; fin_cases i <;> simp [Finset.mem_insert, Finset.mem_singleton]
      rw [hu_eq, Finset.sum_pair (by decide)]
    rw [hsum_u]; simp only [hsum_u]
    dsimp [S, limdpProp5Part]
    norm_num
  have hao : ao ⟨0, mem_univ 0⟩ = 1 := by
    have hbell := M.bellman_optCutoffDetAction V_comp H 0 univ u₀
    simp only [H, Nat.sub_zero, M.optCutoffStepsGroupVal_zero, mul_zero, Finset.sum_const_zero,
      add_zero] at hbell
    change M.subgroupReward univ u₀ ao = M.optCutoffStepsGroupVal V_comp 1 univ u₀ at hbell
    have hge10 : (10 : ℝ) ≤ M.optCutoffStepsGroupVal V_comp 1 univ u₀ := by
      rw [M.optCutoffStepsGroupVal_succ]
      refine le_trans ?_ (Finset.le_sup' _ (mem_univ fun _ ↦ (1 : Fin 2)))
      rw [hrew_univ]
      simp [M.optCutoffStepsGroupVal_zero]
    rw [← hbell, hrew_univ] at hge10
    apply Fin.ext
    by_contra hne1
    have h0 : ao ⟨0, mem_univ 0⟩ = 0 := Fin.ext (by have := (ao ⟨0, mem_univ 0⟩).2; omega)
    simp only [h0] at hge10
    norm_num at hge10
  have hval₂ : M.cutoffGroupValue V_comp π H 0 (subset_univ p) u₀ P₂ = 0 := by
    rw [M.cutoffGroupValue_def, M.cutoffSubValue_def]
    simp only [H, le_rfl, ↓reduceIte, Nat.sub_zero, zero_add]
    rw [M.cutoffStepsVal_succ]
    have hact : (π.toGeneral univ 0 u₀ P₂) = PMF.pure ao := by
      refine pmf_eq_pure_iff'.2 ?_
      rw [ProperCutoffHorizon.toGeneral_apply, ProperCutoffStationary.act_def, partProdPMF_apply]
      refine Finset.prod_eq_one fun q _ ↦ ?_
      rcases q with ⟨q_val, hq_mem⟩
      have hqu : q_val = univ := mem_singleton.1 (Finpartition.parts_top_subset univ hq_mem)
      subst hqu
      simp only [π, M.optCutoffPolicy_apply, H]
      rw [show restrictGroupState (P₂.subset hq_mem) u₀ = u₀ from funext fun _ ↦
        by simp [restrictGroupState_apply]]
      convert PMF.pure_apply_self ao using 2
    rw [hact, Fintype.sum_eq_single ao fun _ hne ↦ by simp [PMF.pure_apply, hne]]
    simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, M.cutoffStepsVal_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [M.cutoffSubReward_def]
    have hP₂_rest' : (P₂.restrict (subset_univ p)) = ⊤ := hP₂_rest
    rw [hP₂_rest']
    have hp_top : p ∈ (⊤ : Finpartition p).parts := by
      obtain ⟨r, hr⟩ := (⊤ : Finpartition p).parts_nonempty (by decide)
      rwa [mem_singleton.1 (Finpartition.parts_top_subset p hr)] at hr
    have hparts_top : (⊤ : Finpartition p).parts = {p} :=
      Subset.antisymm (Finpartition.parts_top_subset p) (singleton_subset_iff.2 hp_top)
    rw [Finset.sum_eq_single ⟨p, hp_top⟩
      (fun r _ hr ↦ (hr (Subtype.ext (mem_singleton.1 (hparts_top ▸ r.2)))).elim)
      (fun h ↦ (h (mem_attach _ _)).elim)]
    have hrew_sub : M.subgroupReward p
        (restrictGroupState (((⊤ : Finpartition p).subset hp_top).trans (subset_univ p)) u₀)
        (restrictGroupAction (((⊤ : Finpartition p).subset hp_top).trans (subset_univ p)) ao) =
        M.subgroupReward p (restrictGroupState (subset_univ p) u₀)
          (restrictGroupAction (subset_univ p) ao) := rfl
    rw [hrew_sub, hrew_p]
    simp [restrictGroupAction_apply, hao]
  refine ⟨S, V_exec, V_comp, π, H, p, P₁, P₂, s₀,
    StandardLIMDP.isDeterministic_iff.2 fun _ s_i _ ↦ ⟨s_i, rfl⟩,
    le_rfl, by norm_num [S, limdpProp5Part, V_exec], by norm_num [V_exec, V_comp],
    M.isConsistentPerformancePolicy_optCutoffPolicy V_comp H,
    htop.symm ▸ le_top, htop.symm ▸ le_top,
    (part_closed_iff_le_splitPartition (subset_univ p)).2 le_rfl, hp_mem,
    hP₁_rest.trans hP₂_rest.symm, ?_⟩
  change M.cutoffGroupValue V_comp π H 0 (subset_univ p) u₀ P₁ ≠
    M.cutoffGroupValue V_comp π H 0 (subset_univ p) u₀ P₂
  rw [hval₁, hval₂]
  norm_num

end Item1Counterexample

/-! ### Item 2a: Missing Reward Scale Factor $\tilde r$ in Theorem 1 -/

section Item2aCounterexample

private def stepItem2a (g : ChebyshevGrid 3) (b : Bool) : ChebyshevGrid 3 :=
  if b then
    if h : g.fst.1 + 1 < 3 then ⟨⟨g.fst.1 + 1, h⟩, g.snd⟩ else g
  else g

private def limdpItem2a :
    StandardLIMDP (Fin 1) (ChebyshevGrid 3) (fun _ ↦ Unit) (fun _ ↦ Bool) where
  R := 0
  R_nonneg := le_rfl
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward _ _ s_i a_i s_j _ :=
    if s_i.1 = s_j.1 then
      if a_i then (if s_i.1.fst.1 = 2 then 100 else -1) else 0
    else 0
  reward_local _ _ s_i _ s_j _ hd := by
    rw [stateDist_apply] at hd
    have hne : s_i.1 ≠ s_j.1 := fun h ↦ by rw [h, dist_self] at hd; exact lt_irrefl 0 hd
    simp [hne]
  indepKernel _ s_i a_i := PMF.pure (stepItem2a s_i.1 a_i, ())
  speed_limit _ s_i a_i s'_i hd := by
    rw [PMF.pure_apply]; split_ifs with heq
    · subst heq; rw [stateDist_apply] at hd
      refine (not_le_of_gt hd ?_).elim
      dsimp [stepItem2a]; split_ifs <;> simp [dist_chebyshevGrid_eq, sub_self]
    · rfl

private lemma jointTransition_limdpItem2a
    (s : JointState (ChebyshevGrid 3) (fun _ : Fin 1 ↦ Unit))
    (a : JointAction (fun _ : Fin 1 ↦ Bool)) :
    limdpItem2a.toGeneralizedLIMDP.jointTransition s a =
      PMF.pure (fun i ↦ (stepItem2a (s i).1 (a i), ())) := by
  rw [limdpItem2a.jointTransition_eq_prodPMF]
  refine pmf_eq_pure_iff'.2 ?_
  rw [prodPMF_apply]
  exact Finset.prod_eq_one fun i _ ↦ PMF.pure_apply_self _

private lemma jointReward_limdpItem2a
    (s : JointState (ChebyshevGrid 3) (fun _ : Fin 1 ↦ Unit))
    (a : JointAction (fun _ : Fin 1 ↦ Bool)) :
    limdpItem2a.toGeneralizedLIMDP.jointReward s a =
      if a 0 then (if (s 0).1.fst.1 = 2 then 100 else -1) else 0 := by
  rw [limdpItem2a.jointReward_eq_sum_pairs, Fin.sum_univ_one, Fin.sum_univ_one]
  simp [limdpItem2a]

/-- Counterexample showing that without the multiplicative reward scale factor $\tilde r$, the
dimensionless bound of `main.tex:322-323` fails even for $1$ agent under
`trivialExtraction` (`## Formalization Notes` Item 2). -/
theorem exists_missing_tildeR_counterexample :
    ∃ (S : StandardLIMDP (Fin 1) (ChebyshevGrid 3) (fun _ ↦ Unit) (fun _ ↦ Bool))
      (V_exec ξ : ℝ) (η : ℕ)
      (ρ : ExtractionStrategy (Fin 1) (ChebyshevGrid 3) (fun _ ↦ Unit) (V_exec + ξ))
      (s₀ : JointState (ChebyshevGrid 3) (fun _ : Fin 1 ↦ Unit)),
      S.IsDeterministic ∧
      0 ≤ S.R ∧ S.R < V_exec ∧ 0 ≤ ξ ∧
      IsValidExtraction V_exec (V_exec + ξ) (fun _ ↦ Bool) ρ ∧
      IsDisjointBeliefExtraction V_exec (V_exec + ξ) (fun _ ↦ Bool) ρ ∧
      let c := visBuffer V_exec S.R
      let c' := visBuffer (V_exec + ξ) S.R
      S.toGeneralizedLIMDP.optJointValue s₀ -
          S.toGeneralizedLIMDP.nonMarkovValue
            (S.toGeneralizedLIMDP.optExtractedPolicy V_exec ξ η ρ) s₀ >
        (S.γ ^ (c' - c + 1) + S.γ ^ 2 + S.γ ^ (η + 1) +
            (4 + S.γ + 5 * S.γ ^ 2) / (1 - S.γ)) *
          (S.γ ^ ((c : ℤ) - 1) / (1 - S.γ)) := by
  let S := limdpItem2a
  let V_exec : ℝ := 2
  let ξ : ℝ := 0
  let η : ℕ := 0
  let ρ := trivialExtraction (N := Fin 1) (X := ChebyshevGrid 3) (Y := fun _ ↦ Unit) (V_exec + ξ)
  let p₀ : JointState (ChebyshevGrid 3) (fun _ : Fin 1 ↦ Unit) := fun _ ↦ (linePt 0, ())
  let p₁ : JointState (ChebyshevGrid 3) (fun _ : Fin 1 ↦ Unit) := fun _ ↦ (linePt 1, ())
  let p₂ : JointState (ChebyshevGrid 3) (fun _ : Fin 1 ↦ Unit) := fun _ ↦ (linePt 2, ())
  refine ⟨S, V_exec, ξ, η, ρ, p₀,
    StandardLIMDP.isDeterministic_iff.2 fun _ s_i a_i ↦ ⟨(stepItem2a s_i.1 a_i, ()), rfl⟩,
    le_rfl, by norm_num [S, limdpItem2a, V_exec], le_rfl,
    isValidExtraction_trivialExtraction (by norm_num [ξ]) _,
    isDisjointBeliefExtraction_trivialExtraction (by norm_num [ξ]) _, ?_⟩
  let M := S.toGeneralizedLIMDP
  have hγ : M.γ = 1 / 2 := S.toGeneralizedLIMDP_γ
  have hR : M.R = 0 := S.toGeneralizedLIMDP_R
  have hc : visBuffer V_exec S.R = 1 := by norm_num [visBuffer_def, V_exec, S, limdpItem2a]
  have hc' : visBuffer (V_exec + ξ) S.R = 1 := by
    norm_num [visBuffer_def, V_exec, ξ, S, limdpItem2a]
  let π_true : StationaryPolicy (Fin 1) (ChebyshevGrid 3) (fun _ ↦ Unit) (fun _ ↦ Bool) :=
    fun _ ↦ PMF.pure (fun _ ↦ true)
  have hbell_true : ∀ u, M.stationaryValue π_true u =
      M.jointReward u (fun _ ↦ true) +
        (1 / 2 : ℝ) * M.stationaryValue π_true (fun i ↦ (stepItem2a (u i).1 true, ())) := by
    intro u; classical
    have hb := congrFun (randPolicyBellmanOp_randPolicyValue M.jointTransition M.jointReward
      M.γ_nonneg M.γ_lt_one π_true).symm u
    rw [← M.stationaryValue_def, randPolicyBellmanOp_apply,
      Fintype.sum_eq_single (fun _ : Fin 1 ↦ true) fun _ h ↦ by
        simp [π_true, PMF.pure_apply_of_ne _ _ h]] at hb
    rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, bellmanActionVal_def,
      jointTransition_limdpItem2a] at hb
    rw [Fintype.sum_eq_single (fun i : Fin 1 ↦ (stepItem2a (u i).1 true, ())) fun _ h ↦ by
      simp [PMF.pure_apply_of_ne _ _ h], PMF.pure_apply_self, ENNReal.toReal_one, one_mul] at hb
    rw [hγ] at hb
    exact hb
  have hv2 : M.stationaryValue π_true p₂ = 200 := by
    have h := hbell_true p₂
    have hstep2 : (fun i : Fin 1 ↦ (stepItem2a (p₂ i).1 true, ())) = p₂ := by
      funext i; fin_cases i; rfl
    have hjr : M.jointReward p₂ (fun _ ↦ true) = 100 := by
      rw [jointReward_limdpItem2a]; rfl
    rw [hstep2, hjr] at h; linarith
  have hv1 : M.stationaryValue π_true p₁ = 99 := by
    have h := hbell_true p₁
    have hstep1 : (fun i : Fin 1 ↦ (stepItem2a (p₁ i).1 true, ())) = p₂ := by
      funext i; fin_cases i; rfl
    have hjr : M.jointReward p₁ (fun _ ↦ true) = -1 := by
      rw [jointReward_limdpItem2a]; rfl
    rw [hstep1, hv2, hjr] at h; linarith
  have hv0 : M.stationaryValue π_true p₀ = 97 / 2 := by
    have h := hbell_true p₀
    have hstep0 : (fun i : Fin 1 ↦ (stepItem2a (p₀ i).1 true, ())) = p₁ := by
      funext i; fin_cases i; rfl
    have hjr : M.jointReward p₀ (fun _ ↦ true) = -1 := by
      rw [jointReward_limdpItem2a]; rfl
    rw [hstep0, hv1, hjr] at h; linarith
  have hopt_lb : (97 / 2 : ℝ) ≤ M.optJointValue p₀ := by
    linarith [M.nonMarkovValue_le_optJointValue (NonMarkovPolicy.ofStationary π_true) p₀,
      congrFun (M.nonMarkovValue_ofStationary π_true) p₀, hv0]
  have hpart_fin1 : ∀ (g : Finset (Fin 1)) (hg : g = univ)
      (u : GroupState (ChebyshevGrid 3) (fun _ ↦ Unit) g) (V : ℝ),
      (groupDistPartition V g u).parts = {g} := by
    intro g hg u V
    have htop : groupDistPartition V g u = ⊤ := le_antisymm le_top fun q hq ↦ by
      obtain rfl : q = g := mem_singleton.1 (Finpartition.parts_top_subset g hq)
      obtain ⟨r, hr, h0r⟩ := (groupDistPartition V q u).exists_mem (hg ▸ mem_univ 0)
      exact ⟨r, hr, fun j _ ↦ by fin_cases j; exact h0r⟩
    rw [htop]
    obtain ⟨q, hq⟩ := (⊤ : Finpartition g).parts_nonempty (hg ▸ univ_nonempty.ne_empty)
    obtain rfl : q = g := mem_singleton.1 (Finpartition.parts_top_subset g hq)
    exact Subset.antisymm (Finpartition.parts_top_subset q) (singleton_subset_iff.2 hq)
  have hsum1 : ∀ (f : ↥(univ : Finset (Fin 1)) → ℝ),
      (∑ i : ↥(univ : Finset (Fin 1)), f i) = f ⟨0, mem_univ 0⟩ := fun f ↦
    Fintype.sum_eq_single (⟨0, mem_univ 0⟩ : ↥(univ : Finset (Fin 1)))
      fun x hx ↦ (hx (Subtype.ext (Fin.eq_zero x.1))).elim
  have hval1_le_zero : ∀ u : GroupState (ChebyshevGrid 3) (fun _ : Fin 1 ↦ Unit) univ,
      (u ⟨0, mem_univ 0⟩).1.fst.1 ≠ 2 → M.optCutoffStepsGroupVal 2 1 univ u ≤ 0 := by
    intro u hu
    rw [M.optCutoffStepsGroupVal_succ]
    refine Finset.sup'_le univ_nonempty _ fun a_p _ ↦ ?_
    simp only [M.optCutoffStepsGroupVal_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [S.subgroupReward_eq_sum_pairs, hsum1, hsum1]
    dsimp [S, limdpItem2a]; split_ifs <;> norm_num at *
  let u₀ := restrictState univ p₀
  have ha_false : M.optCutoffDetAction (V_exec + ξ) (visBuffer V_exec M.R + η) 0 univ u₀ =
      fun _ ↦ false := by
    have hVH : V_exec + ξ = 2 ∧ visBuffer V_exec M.R + η = 1 :=
      ⟨by norm_num [V_exec, ξ], by
        change visBuffer V_exec M.R + 0 = 1
        rw [hR, add_zero]; exact hc⟩
    rw [hVH.1, hVH.2]
    let a_opt := M.optCutoffDetAction 2 1 0 univ u₀
    by_cases hb : a_opt ⟨0, mem_univ 0⟩ = false
    · funext ⟨i, _⟩; fin_cases i; exact hb
    · exfalso
      have htrue : a_opt = fun _ ↦ true := by
        funext ⟨i, _⟩; fin_cases i; exact Bool.eq_true_of_not_eq_false hb
      have hbell := M.bellman_optCutoffDetAction 2 1 0 univ u₀
      change M.subgroupReward univ u₀ a_opt + _ = M.optCutoffStepsGroupVal 2 2 univ u₀ at hbell
      have hge0 : (0 : ℝ) ≤ M.optCutoffStepsGroupVal 2 2 univ u₀ := by
        rw [M.optCutoffStepsGroupVal_succ]
        refine le_trans ?_ (Finset.le_sup' _ (mem_univ (fun _ ↦ false)))
        have hrew0 : M.subgroupReward univ u₀ (fun _ ↦ false) = 0 := by
          rw [S.subgroupReward_eq_sum_pairs, hsum1, hsum1]; simp [S, limdpItem2a]
        have htr : M.subgroupTransition univ u₀ (fun _ ↦ false) = PMF.pure u₀ := by
          rw [S.subgroupTransition_eq_prodPMF]; refine pmf_eq_pure_iff'.2 ?_
          rw [prodPMF_apply]; exact Finset.prod_eq_one fun i _ ↦ by
            fin_cases i; exact PMF.pure_apply_self _
        have hparts := hpart_fin1 univ rfl u₀ 2
        have hm : univ ∈ (groupDistPartition 2 univ u₀).parts := by
          rw [hparts]; exact mem_singleton_self _
        have hle := hval1_le_zero u₀ (by simp [u₀, p₀, linePt])
        have hge : 0 ≤ M.optCutoffStepsGroupVal 2 1 univ
            (restrictGroupState ((groupDistPartition 2 univ u₀).subset hm) u₀) := by
          rw [M.optCutoffStepsGroupVal_succ]
          refine le_trans ?_ (Finset.le_sup' _ (mem_univ (fun _ ↦ false)))
          rw [S.subgroupReward_eq_sum_pairs, hsum1, hsum1]
          simp [S, limdpItem2a]
        have hsub0 : ∑ z ∈ (groupDistPartition 2 univ u₀).parts.attach,
            M.optCutoffStepsGroupVal 2 1 z.1
              (restrictGroupState ((groupDistPartition 2 univ u₀).subset z.2) u₀) = 0 := by
          rw [Finset.sum_eq_single ⟨univ, hm⟩
            (fun z _ hz ↦ (hz (Subtype.ext (mem_singleton.1 (hparts ▸ z.2)))).elim)
            (fun h ↦ (h (mem_attach _ _)).elim)]
          exact le_antisymm (by simpa using hle) hge
        classical
        rw [hrew0, htr, Fintype.sum_eq_single u₀ fun _ h ↦ by
            rw [PMF.pure_apply_of_ne _ _ h]; simp,
          PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hsub0, mul_zero, add_zero]
      have hq_true : M.subgroupReward univ u₀ a_opt +
          M.γ * ∑ s'_p, (M.subgroupTransition univ u₀ a_opt s'_p).toReal *
            ∑ z ∈ (groupDistPartition 2 univ s'_p).parts.attach,
              M.optCutoffStepsGroupVal 2 1 z.1
                (restrictGroupState ((groupDistPartition 2 univ s'_p).subset z.2) s'_p) ≤ -1 := by
        rw [htrue]
        have hrew : M.subgroupReward univ u₀ (fun _ ↦ true) = -1 := by
          rw [S.subgroupReward_eq_sum_pairs, hsum1, hsum1]
          simp [S, limdpItem2a, u₀, p₀, linePt]
        let u₁ : GroupState (ChebyshevGrid 3) (fun _ : Fin 1 ↦ Unit) univ := fun _ ↦ (linePt 1, ())
        have htr : M.subgroupTransition univ u₀ (fun _ ↦ true) = PMF.pure u₁ := by
          rw [S.subgroupTransition_eq_prodPMF]; refine pmf_eq_pure_iff'.2 ?_
          rw [prodPMF_apply]; exact Finset.prod_eq_one fun i _ ↦ by
            fin_cases i
            simp only [S, limdpItem2a, u₀, p₀, u₁, restrictState_apply, stepItem2a, linePt,
              ↓reduceIte]
            exact PMF.pure_apply_self _
        classical
        rw [hrew, htr, Fintype.sum_eq_single u₁ fun _ h ↦ by
            rw [PMF.pure_apply_of_ne _ _ h]; simp,
          PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
        have hparts := hpart_fin1 univ rfl u₁ 2
        have hm : univ ∈ (groupDistPartition 2 univ u₁).parts := by
          rw [hparts]; exact mem_singleton_self _
        rw [Finset.sum_eq_single ⟨univ, hm⟩
          (fun z _ hz ↦ (hz (Subtype.ext (mem_singleton.1 (hparts ▸ z.2)))).elim)
          (fun h ↦ (h (mem_attach _ _)).elim)]
        have hle := hval1_le_zero
          (restrictGroupState ((groupDistPartition 2 univ u₁).subset hm) u₁)
          (by simp [u₁, linePt])
        dsimp only
        linarith [mul_nonpos_of_nonneg_of_nonpos M.γ_nonneg hle]
      linarith
  let π_exec := M.optExtractedPolicy V_exec ξ η ρ
  have hpol_p0 : ∀ (t : ℕ) (τ : TrajectoryPrefix (Fin 1) (ChebyshevGrid 3) (fun _ ↦ Unit)
      (fun _ ↦ Bool) t), τ.currentState = p₀ → π_exec t τ = PMF.pure (fun _ ↦ false) := by
    intro t τ hcur
    dsimp only [π_exec]
    rw [M.optExtractedPolicy_def, extractedPolicy_apply, hcur]
    have hparts := hpart_fin1 univ rfl u₀ V_exec
    have hm : univ ∈ (distPartition V_exec p₀).parts := by
      rw [distPartition_def, hparts]; exact mem_singleton_self _
    refine pmf_eq_pure_iff'.2 ?_
    rw [PMF.map_apply, tsum_eq_single (fun _ ↦ false)]
    · have heq_fn : univPiEquiv (fun _ : Fin 1 ↦ Bool) (fun _ ↦ false) = fun _ ↦ false := by
        funext _; simp [univPiEquiv_apply]
      simp only [heq_fn, ↓reduceIte, partProdPMF_apply]
      refine Finset.prod_eq_one fun z _ ↦ ?_
      rcases z with ⟨z_val, hz_mem⟩
      have hz_eq : z_val = univ :=
        mem_singleton.1 (hparts ▸ distPartition_def V_exec p₀ ▸ hz_mem)
      subst hz_eq
      have hvalid := top_le_groupDistPartition_of_mem_distPartition
        (by norm_num [ξ] : V_exec ≤ V_exec + ξ) hz_mem
      rw [extractedSubPolicy_def]; dsimp only [ρ]
      rw [trivialExtraction_apply_of_valid _ _ hvalid, PMF.pure_bind]
      simp only [Subset.rfl, ↓reduceDIte, M.optCutoffPolicy_apply, PMF.pure_map]
      have ha_false' := ha_false; dsimp only [u₀] at ha_false'
      rw [ha_false']
      convert PMF.pure_apply_self (fun _ : ↥(univ : Finset (Fin 1)) ↦ false) using 2
      congr 1; funext _; simp [restrictGroupAction_apply]
    · intro f hf; split_ifs with hfeq
      · exfalso; apply hf; funext ⟨i, _⟩; fin_cases i
        simpa [univPiEquiv_apply] using (congrFun hfeq 0).symm
      · rfl
  have htraj_p0 : ∀ t : ℕ, ∃ τ₀, M.trajPrefixPMF π_exec p₀ t = PMF.pure τ₀ ∧
      τ₀.currentState = p₀ := by
    intro t; induction t with
    | zero => exact ⟨TrajectoryPrefix.initial p₀, M.trajPrefixPMF_zero π_exec p₀,
        TrajectoryPrefix.currentState_initial p₀⟩
    | succ t ih =>
      obtain ⟨τ₀, hτ₀, hcur⟩ := ih
      have hstep0 : (fun i : Fin 1 ↦ (stepItem2a (p₀ i).1 false, ())) = p₀ := by
        funext i; fin_cases i; rfl
      refine ⟨τ₀.snoc (fun _ ↦ false) p₀, ?_, TrajectoryPrefix.currentState_snoc _ _ _⟩
      rw [M.trajPrefixPMF_succ, hτ₀, PMF.pure_bind, hpol_p0 t τ₀ hcur, PMF.pure_bind,
        hcur, jointTransition_limdpItem2a, hstep0, PMF.pure_map]
  have hexp0 : ∀ t : ℕ, M.expectedStepReward π_exec p₀ t = 0 := by
    intro t; classical
    obtain ⟨τ₀, hτ₀, hcur⟩ := htraj_p0 t
    rw [M.expectedStepReward_def, hτ₀,
      Fintype.sum_eq_single τ₀ fun _ h ↦ by rw [PMF.pure_apply_of_ne _ _ h]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hpol_p0 t τ₀ hcur,
      Fintype.sum_eq_single (fun _ : Fin 1 ↦ false) fun _ h ↦ by
        rw [PMF.pure_apply_of_ne _ _ h]; simp,
      hcur, jointReward_limdpItem2a]
    simp
  have hnm0 : M.nonMarkovValue π_exec p₀ = 0 := by
    rw [M.nonMarkovValue_def]; simp [hexp0]
  dsimp only; rw [hc, hc', hnm0]
  have hγS : S.γ = 1 / 2 := rfl
  rw [hγS]; dsimp [η]
  linarith

end Item2aCounterexample

/-! ### Item 3: Horizon Requirement $c' \le H$ in Stationary vs. Cutoff Bounds -/

section Item3Counterexample

private def limdpItem3 :
    StandardLIMDP (Fin 1) (ChebyshevGrid 1) (fun _ ↦ Unit) (fun _ ↦ Unit) where
  R := 0
  R_nonneg := le_rfl
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward _ _ _ _ _ _ := 1
  reward_local _ _ s_i _ s_j _ hd := by
    have heq : s_i.1 = s_j.1 := by ext1 <;> exact Subsingleton.elim _ _
    rw [stateDist_apply, heq, dist_self] at hd
    exact (lt_irrefl 0 hd).elim
  indepKernel _ s_i _ := PMF.pure s_i
  speed_limit _ s_i _ s'_i hd := by
    have heq : s_i.1 = s'_i.1 := by ext1 <;> exact Subsingleton.elim _ _
    rw [stateDist_apply, heq, dist_self] at hd
    linarith

/-- Counterexample showing that when $c' = \lfloor (V_{\mathrm{comp}} - \mathcal R)/2 \rfloor > H$,
both the Standard bound $\gamma^{c'} \tilde r / (1 - \gamma)$ (`appendix.tex:754`) and the
Generalized bound $2 \gamma^{c'} \tilde r / (1 - \gamma)$ (`appendix.tex:1031`) fail
(`## Formalization Notes` Item 3). -/
theorem exists_same_policy_horizon_counterexample :
    ∃ (S : StandardLIMDP (Fin 1) (ChebyshevGrid 1) (fun _ ↦ Unit) (fun _ ↦ Unit))
      (V_comp : ℝ) (H : ℕ)
      (π : StationaryPolicy (Fin 1) (ChebyshevGrid 1) (fun _ ↦ Unit) (fun _ ↦ Unit))
      (s₀ : JointState (ChebyshevGrid 1) (fun _ : Fin 1 ↦ Unit)),
      0 ≤ S.R ∧ S.R < V_comp ∧ H < visBuffer V_comp S.R ∧
      |S.toGeneralizedLIMDP.stationaryValue π s₀ -
          S.cutoffStationaryValue V_comp π H s₀| >
        S.γ ^ visBuffer V_comp S.R / (1 - S.γ) * S.toGeneralizedLIMDP.tildeR ∧
      |S.toGeneralizedLIMDP.stationaryValue π s₀ -
          S.toGeneralizedLIMDP.cutoffStationaryValue V_comp π H s₀| >
        2 * S.γ ^ visBuffer V_comp S.R / (1 - S.γ) * S.toGeneralizedLIMDP.tildeR := by
  let S := limdpItem3
  let M := S.toGeneralizedLIMDP
  let V_comp : ℝ := 6
  let H : ℕ := 0
  let π : StationaryPolicy (Fin 1) (ChebyshevGrid 1) (fun _ ↦ Unit) (fun _ ↦ Unit) :=
    fun _ ↦ PMF.pure (fun _ ↦ ())
  let s₀ : JointState (ChebyshevGrid 1) (fun _ : Fin 1 ↦ Unit) := fun _ ↦ (⟨0, 0⟩, ())
  have hc' : visBuffer V_comp S.R = 3 := by norm_num [visBuffer_def, V_comp, S, limdpItem3]
  have htilde : M.tildeR = 1 := by
    rw [M.tildeR_def, Fin.sum_univ_one, Fin.sum_univ_one]
    refine le_antisymm
      (pairRewardMax_le_of_bound M 0 0 fun _ _ _ _ ↦ by
        rw [S.toGeneralizedLIMDP_pairReward]; simp [S, limdpItem3]) ?_
    have h1 := M.abs_pairReward_le 0 0 (⟨0, 0⟩, ()) () (⟨0, 0⟩, ()) ()
    rw [S.toGeneralizedLIMDP_pairReward] at h1
    simpa [S, limdpItem3] using h1
  have hstat : M.stationaryValue π s₀ = 2 := by
    classical
    have hb := congrFun (randPolicyBellmanOp_randPolicyValue M.jointTransition M.jointReward
      M.γ_nonneg M.γ_lt_one π).symm s₀
    have huniq_s : ∀ u : JointState (ChebyshevGrid 1) (fun _ : Fin 1 ↦ Unit), u = s₀ := fun u ↦ by
      funext i; ext1
      · exact ChebyshevGrid.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    have huniq_a : ∀ a : JointAction (fun _ : Fin 1 ↦ Unit), a = fun _ ↦ () := fun a ↦ by
      funext _; rfl
    rw [← M.stationaryValue_def, randPolicyBellmanOp_apply,
      Fintype.sum_eq_single (fun _ ↦ ()) fun a h ↦ (h (huniq_a a)).elim] at hb
    simp only [π, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, bellmanActionVal_def,
      Fintype.sum_eq_single s₀ fun u h ↦ (h (huniq_s u)).elim] at hb
    have htr1 : (M.jointTransition s₀ (fun _ ↦ ()) s₀).toReal = 1 := by
      have h1 := PMF.sum_toReal_eq_one (M.jointTransition s₀ (fun _ ↦ ()))
      rwa [Fintype.sum_eq_single s₀ fun u h ↦ (h (huniq_s u)).elim] at h1
    have hrew1 : M.jointReward s₀ (fun _ ↦ ()) = 1 := by
      rw [S.jointReward_eq_sum_pairs, Fin.sum_univ_one, Fin.sum_univ_one]; rfl
    have hγ : M.γ = 1 / 2 := S.toGeneralizedLIMDP_γ
    rw [htr1, one_mul, hrew1, hγ] at hb
    linarith
  have htop : distPartition V_comp s₀ = ⊤ := le_antisymm le_top
    (top_le_distPartition_of_stateDist_le fun i j ↦ by
      have heq : (s₀ i).1 = (s₀ j).1 := by ext1 <;> exact Subsingleton.elim _ _
      rw [stateDist_apply, heq, dist_self]; norm_num [V_comp])
  have hcut : S.cutoffStationaryValue V_comp π H s₀ = 1 := by
    rw [S.cutoffStationaryValue_def, M.cutoffSubValue_def]
    simp only [H, le_rfl, ↓reduceIte, Nat.sub_zero]
    rw [htop, cutoffStepsVal_det_unit S (fun _ x ↦ x) (fun _ _ ↦ rfl), M.cutoffStepsVal_zero,
      mul_zero, add_zero, ← M.cutoffReward_def, M.cutoffReward_top, S.subgroupReward_eq_sum_pairs]
    have hsum1 : ∀ f : ↥(univ : Finset (Fin 1)) → ℝ,
        (∑ i : ↥(univ : Finset (Fin 1)), f i) = f ⟨0, mem_univ 0⟩ := fun f ↦
      Fintype.sum_eq_single (⟨0, mem_univ 0⟩ : ↥(univ : Finset (Fin 1)))
        fun x hx ↦ (hx (Subtype.ext (Fin.eq_zero x.1))).elim
    rw [hsum1]; simp only [hsum1]; rfl
  have hcut_gen : M.cutoffStationaryValue V_comp π H s₀ = 1 := by
    rw [M.cutoffStationaryValue_def, ← S.cutoffStationaryValue_def]
    exact hcut
  refine ⟨S, V_comp, H, π, s₀, le_rfl, by norm_num [S, limdpItem3, V_comp], by omega, ?_, ?_⟩
  · rw [hstat, hcut, hc', htilde]; dsimp [S, limdpItem3]; norm_num
  · rw [hstat, hcut_gen, hc', htilde]; dsimp [S, limdpItem3]; norm_num

end Item3Counterexample

end Papers.arxiv_2506_04215
