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
# Counterexamples for Source Statement Discrepancies in `arXiv:2506.04215v1` (Part II)

Concrete finite `StandardLIMDP` counterexamples on canonical metric carriers satisfying every
standing and local assumption of `arXiv:2506.04215v1` for `## Formalization Notes` Items 2b (Lemma 6
cross-partition $\tilde r_{\mathcal P'}^c$ failure under blockwise refinement) and 4 (stochastic
non-convergence of Simple Memory Based Extraction) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04215.exists_lemma6_tildeRCompl_counterexample`: counterexample to the
  cross-partition $\tilde r_{\mathcal P'}^c$ bound under blockwise refinement
  (`appendix.tex:568-570`, `## Formalization Notes` Item 2).
- `Papers.arxiv_2506_04215.exists_stochastic_simpleMemory_counterexample`: counterexample to the
  unconditional $V^{\pi^{\xi,\eta}_{\mathrm{simple}}}(s) \to V^*(s)$ convergence claim of
  Proposition 3 when transitions are stochastic (`main.tex:341-343`,
  `## Formalization Notes` Item 4).

## Source correspondence

- `appendix.tex:568-570` & `main.tex:247`: `exists_lemma6_tildeRCompl_counterexample`.
- `main.tex:340-343` & `appendix.tex:256-274`: `exists_stochastic_simpleMemory_counterexample`.

## Formalization Notes

Formalizes the compiling counterexamples accompanying `## Formalization Notes` Items 2b and 4 for
`arXiv:2506.04215v1`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_04215
open Finset ProbabilityTheory

local instance instNonemptyChebyshevGridPosAdd {L : ℕ} [NeZero L] : Nonempty (ChebyshevGrid L) :=
  ⟨⟨0, 0⟩⟩

/-! ### Shared Helpers -/

section Helpers

private def linePtA {L : ℕ} [NeZero L] (x : Fin L) : ChebyshevGrid L := ⟨x, 0⟩

private lemma dist_linePtA {L : ℕ} [NeZero L] (x y : Fin L) :
    dist (linePtA x) (linePtA y) = |(x.1 : ℝ) - y.1| := by
  rw [dist_chebyshevGrid_eq]; dsimp [linePtA]; rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

private lemma linePtA_eq_iff {L : ℕ} [NeZero L] {x y : Fin L} :
    linePtA x = linePtA y ↔ x = y := by
  simp [linePtA, ChebyshevGrid.ext_iff]

private lemma pmf_eq_pure_iffA {α : Type*} {ν : PMF α} {x : α} : ν = PMF.pure x ↔ ν x = 1 := by
  refine ⟨by rintro rfl; exact PMF.pure_apply_self x, fun hx ↦ ?_⟩
  classical
  ext y; by_cases hy : y = x
  · subst hy; rw [hx, PMF.pure_apply_self]
  · have hle : ∑ z ∈ ({x, y} : Finset α), ν z ≤ ∑' z, ν z := sum_le_tsum {x, y}
    rw [PMF.pure_apply_of_ne _ _ hy]; rw [Finset.sum_pair (Ne.symm hy), hx, ν.tsum_coe] at hle
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (by simpa))

private lemma pairRewardMax_eq_zeroA {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : GeneralizedLIMDP N X Y A) (i j : N)
    (h0 : ∀ s_i a_i s_j a_j, M.pairReward i j s_i a_i s_j a_j = 0) :
    M.pairRewardMax i j = 0 := by
  refine le_antisymm ?_ (M.pairRewardMax_nonneg i j)
  rw [M.pairRewardMax_def]
  exact Finset.sup'_le Finset.univ_nonempty
    (fun q : (X × Y i) × A i × (X × Y j) × A j ↦ |M.pairReward i j q.1 q.2.1 q.2.2.1 q.2.2.2|)
    fun q _ ↦ by simp [h0 q.1 q.2.1 q.2.2.1 q.2.2.2]

private def stepGroupA {N X : Type*} {Y : N → Type*} (step : ∀ i : N, (X × Y i) → (X × Y i))
    {m : Finset N} (s : GroupState X Y m) : GroupState X Y m :=
  fun i ↦ step i.1 (s i)

private lemma cutoffStateTransition_det_unitA {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Finite X] {Y : N → Type*} [∀ i, Finite (Y i)]
    (S : StandardLIMDP N X Y (fun _ ↦ Unit))
    (step : ∀ i : N, (X × Y i) → (X × Y i))
    (hstep : ∀ i s_i, S.indepKernel i s_i () = PMF.pure (step i s_i))
    {m : Finset N} (s : GroupState X Y m) (P : Finpartition m) :
    S.toGeneralizedLIMDP.cutoffStateTransition s P (fun _ ↦ ()) =
      PMF.pure (stepGroupA step s) := by
  let _ := Fintype.ofFinite X
  let _ : ∀ i, Fintype (Y i) := fun _ ↦ Fintype.ofFinite _
  rw [S.cutoffStateTransition_eq_subgroupTransition, S.subgroupTransition_eq_prodPMF]
  refine pmf_eq_pure_iffA.2 ?_
  rw [prodPMF_apply]
  exact Finset.prod_eq_one fun i _ ↦ by rw [hstep, stepGroupA, PMF.pure_apply_self]

private def SepPairA {N : Type*} [DecidableEq N] {m : Finset N} (i₀ j₀ : N)
    (Q : Finpartition m) : Prop :=
  ¬ ∃ q ∈ Q.parts, i₀ ∈ q ∧ j₀ ∈ q

private lemma sepPairA_mono {N : Type*} [DecidableEq N] {m : Finset N} {i₀ j₀ : N}
    {Q' Q : Finpartition m} (h : Q' ≤ Q) (hs : SepPairA i₀ j₀ Q) : SepPairA i₀ j₀ Q' := by
  intro ⟨q', hq', hi, hj⟩
  obtain ⟨q, hq, hsub⟩ := h hq'
  exact hs ⟨q, hq, hsub hi, hsub hj⟩

private lemma sepPairA_groupDistPartition_of_isolated {N : Type*} [DecidableEq N]
    {X : Type*} [PseudoMetricSpace X] {Y : N → Type*} {V : ℝ} {p : Finset N}
    {s : GroupState X Y p} {i₀ j₀ : N} (hne : i₀ ≠ j₀)
    (hiso : ∀ (x : N) (hx : x ∈ p) (hj : j₀ ∈ p),
      x ≠ j₀ → V < stateDist (s ⟨x, hx⟩) (s ⟨j₀, hj⟩)) :
    SepPairA i₀ j₀ (groupDistPartition V p s) := by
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

private lemma groupDistPartition_fin3_eq_topA {X : Type*} [PseudoMetricSpace X]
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

private lemma cutoffSubReward_zero_of_sepPairA {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] {Y A : N → Type*} (S : StandardLIMDP N X Y A)
    {i₀ j₀ : N} (hzero : ∀ i j s_i a_i s_j a_j, (i, j) ≠ (i₀, j₀) →
      S.pairReward i j s_i a_i s_j a_j = 0)
    {m g : Finset N} (hg : g ⊆ m) (s : GroupState X Y m) {Q : Finpartition m}
    (hsep : SepPairA i₀ j₀ Q) (a : GroupAction A m) :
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

private lemma cutoffStepsVal_det_unitA {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y : N → Type*} [∀ i, Fintype (Y i)]
    (S : StandardLIMDP N X Y (fun _ ↦ Unit))
    (step : ∀ i : N, (X × Y i) → (X × Y i))
    (hstep : ∀ i s_i, S.indepKernel i s_i () = PMF.pure (step i s_i))
    (V : ℝ) {m g : Finset N} (μ : GeneralCutoffHorizon m X Y (fun _ ↦ Unit)) (hg : g ⊆ m)
    (h k : ℕ) (s : GroupState X Y m) (P P' : Finpartition m) :
    S.toGeneralizedLIMDP.cutoffStepsVal V μ hg h (k + 1) s P P' =
      S.toGeneralizedLIMDP.cutoffSubReward hg s P (fun _ ↦ ()) +
        S.γ * S.toGeneralizedLIMDP.cutoffStepsVal V μ hg (h + 1) k (stepGroupA step s)
          (cutoffNextPartition V P (stepGroupA step s))
          (cutoffNextPartition V P' (stepGroupA step s)) := by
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
    cutoffStateTransition_det_unitA S step hstep s P]
  rw [Fintype.sum_eq_single (stepGroupA step s) fun _ hne ↦ by
    rw [PMF.pure_apply_of_ne _ _ hne]; simp]
  simp

private lemma cutoffStepsVal_eq_zero_of_sepPairA {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] {Y A : N → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] (S : StandardLIMDP N X Y A)
    {i₀ j₀ : N} (hzero : ∀ i j s_i a_i s_j a_j, (i, j) ≠ (i₀, j₀) →
      S.pairReward i j s_i a_i s_j a_j = 0)
    (V : ℝ) {m g : Finset N} (μ : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m) :
    ∀ (h k : ℕ) (s : GroupState X Y m) {Q : Finpartition m} (P' : Finpartition m),
      SepPairA i₀ j₀ Q → S.toGeneralizedLIMDP.cutoffStepsVal V μ hg h k s Q P' = 0
  | _, 0, _, _, _, _ => S.toGeneralizedLIMDP.cutoffStepsVal_zero V μ hg _ _ _ _
  | h, k + 1, s, Q, P', hsep => by
    rw [GeneralizedLIMDP.cutoffStepsVal_succ]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [cutoffSubReward_zero_of_sepPairA S hzero hg s hsep a, zero_add]
    have hcont : ∑ s' : GroupState X Y m,
        (S.toGeneralizedLIMDP.cutoffStateTransition s Q a s').toReal *
          S.toGeneralizedLIMDP.cutoffStepsVal V μ hg (h + 1) k s'
            (cutoffNextPartition V Q s') (cutoffNextPartition V P' s') = 0 :=
      Finset.sum_eq_zero fun s' _ ↦ by
        rw [cutoffStepsVal_eq_zero_of_sepPairA S hzero V μ hg (h + 1) k s' _
          (sepPairA_mono (cutoffNextPartition_le_self V Q s') hsep), mul_zero]
    rw [hcont, mul_zero, mul_zero]

end Helpers

/-! ### Item 2b: Lemma 6 Cross-Partition $\tilde r_{\mathcal P'}^c$ Failure -/

section Item2bCounterexample

private def stepItem2b (i : Fin 3) (st : ChebyshevGrid 7 × Bool) : ChebyshevGrid 7 × Bool :=
  if st.2 = false then (st.1, true)
  else if i = 0 then
    if h : st.1.fst.1 < 3 then (⟨⟨st.1.fst.1 + 1, by omega⟩, st.1.snd⟩, true) else (st.1, true)
  else if i = 2 then
    if h : 3 < st.1.fst.1 then (⟨⟨st.1.fst.1 - 1, by omega⟩, st.1.snd⟩, true) else (st.1, true)
  else (st.1, true)

private def limdpItem2b :
    StandardLIMDP (Fin 3) (ChebyshevGrid 7) (fun _ ↦ Bool) (fun _ ↦ Unit) where
  R := 0
  R_nonneg := le_rfl
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward i j s_i _ s_j _ := if i = 0 ∧ j = 2 ∧ s_i.1 = s_j.1 then 1 else 0
  reward_local _ _ s_i _ s_j _ hd := by
    rw [stateDist_apply] at hd
    have hne : s_i.1 ≠ s_j.1 := fun h ↦ by rw [h, dist_self] at hd; exact lt_irrefl 0 hd
    simp [hne]
  indepKernel i s_i _ := PMF.pure (stepItem2b i s_i)
  speed_limit i s_i _ s'_i hd := by
    rw [PMF.pure_apply]; split_ifs with heq
    · subst heq; rw [stateDist_apply] at hd
      refine (not_le_of_gt hd ?_).elim
      dsimp [stepItem2b]
      split_ifs with hb h0 hlt h2 hgt <;> simp [dist_chebyshevGrid_eq, sub_self]
      · simp [Nat.cast_sub (by omega : 1 ≤ s_i.1.fst.1)]
    · rfl

/-- Counterexample showing that under blockwise `cutoffNextPartition`, the cross-partition bound
$\gamma^{c + 1} \tilde r_{\mathcal P'}^c / (1 - \gamma)$ of `appendix.tex:568-570` fails
(`1 / 16 > 0`) (`## Formalization Notes` Item 2). -/
theorem exists_lemma6_tildeRCompl_counterexample :
    ∃ (S : StandardLIMDP (Fin 3) (ChebyshevGrid 7) (fun _ ↦ Bool) (fun _ ↦ Unit))
      (V_exec V_comp : ℝ) (H : ℕ)
      (π : ProperCutoffHorizon (Fin 3) (ChebyshevGrid 7) (fun _ ↦ Bool) (fun _ ↦ Unit))
      (s₀ : GroupState (ChebyshevGrid 7) (fun _ : Fin 3 ↦ Bool) (univ : Finset (Fin 3)))
      (P P' : Finpartition (univ : Finset (Fin 3))),
      S.IsDeterministic ∧
      0 ≤ S.R ∧ S.R < V_exec ∧ V_exec ≤ V_comp ∧
      S.toGeneralizedLIMDP.IsConsistentPerformancePolicy V_comp H π ∧
      P ≤ groupDistPartition V_comp univ s₀ ∧
      groupDistPartition V_exec univ s₀ ≤ P' ∧
      |S.toGeneralizedLIMDP.cutoffValue V_comp π H 0 s₀ (P ⊓ P') -
          S.toGeneralizedLIMDP.cutoffValue V_comp π H 0 s₀ P| >
        S.γ ^ (visBuffer V_exec S.R + 1) / (1 - S.γ) *
          S.toGeneralizedLIMDP.tildeRCompl P' := by
  let S := limdpItem2b
  let M := S.toGeneralizedLIMDP
  let V_exec : ℝ := 2
  let V_comp : ℝ := 3
  let H : ℕ := 4
  let π := M.optCutoffPolicy V_comp H
  let s₀ : GroupState (ChebyshevGrid 7) (fun _ : Fin 3 ↦ Bool) univ :=
    fun (i : (univ : Finset (Fin 3))) ↦
      if i.1 = 0 then (linePtA 0, false)
      else if i.1 = 1 then (linePtA 3, false)
      else (linePtA 6, false)
  let p02 : Finset (Fin 3) := {0, 2}
  let P : Finpartition (univ : Finset (Fin 3)) := ⊤
  let P' : Finpartition (univ : Finset (Fin 3)) := splitPartition (subset_univ p02)
  have hZ₀ : groupDistPartition V_comp univ s₀ = ⊤ :=
    groupDistPartition_fin3_eq_topA
      (by simp [s₀, V_comp, stateDist_apply, dist_linePtA])
      (by simp [s₀, V_comp, stateDist_apply, dist_linePtA]; norm_num)
  refine ⟨S, V_exec, V_comp, H, π, s₀, P, P',
    StandardLIMDP.isDeterministic_iff.2 fun i s_i _ ↦ ⟨stepItem2b i s_i, rfl⟩,
    le_rfl, by norm_num [S, limdpItem2b, V_exec], by norm_num [V_exec, V_comp],
    M.isConsistentPerformancePolicy_optCutoffPolicy V_comp H, hZ₀ ▸ le_top, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hiq⟩ := (groupDistPartition V_exec univ s₀).nonempty_of_mem_parts hq
    have hsingle : ∀ j ∈ q, j = i := by
      intro j hjq
      have hrel := ((same_part_groupDistPartition_iff hq hiq).1 hjq).2
      have heqv : ∀ {u v : Fin 3}, Relation.EqvGen (DistStepRel V_exec s₀) u v → u = v := by
        intro u v huv
        induction huv with
        | rel u v hstep =>
          obtain ⟨hu, hv, hd⟩ := distStepRel_iff.1 hstep
          by_contra hne
          fin_cases u <;> fin_cases v <;>
            first
            | exact (hne rfl).elim
            | (simp [s₀, V_exec, stateDist_apply, dist_linePtA] at hd; norm_num at hd)
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact (heqv hrel).symm
    by_cases hi02 : i ∈ p02
    · exact ⟨p02, mem_parts_splitPartition_of_nonempty (subset_univ p02) ⟨i, hi02⟩,
        fun j hj ↦ hsingle j hj ▸ hi02⟩
    · have hisdiff : i ∈ univ \ p02 := mem_sdiff.2 ⟨mem_univ i, hi02⟩
      exact ⟨univ \ p02, sdiff_mem_parts_splitPartition_of_nonempty (subset_univ p02)
        ⟨i, hisdiff⟩, fun j hj ↦ hsingle j hj ▸ hisdiff⟩
  · have htc0 : M.tildeRCompl P' = 0 := by
      rw [GeneralizedLIMDP.tildeRCompl_def]
      refine Finset.sum_eq_zero fun e he ↦ pairRewardMax_eq_zeroA M e.1 e.2 fun _ _ _ _ ↦ ?_
      have hne02 : e ≠ ((0 : Fin 3), (2 : Fin 3)) := by
        rintro rfl
        exact (mem_partComplEdges_iff.1 he).2.2
          ⟨p02, mem_parts_splitPartition_of_nonempty (subset_univ p02) ⟨0, by decide⟩,
            by decide, by decide⟩
      rw [S.toGeneralizedLIMDP_pairReward]; dsimp [S, limdpItem2b]
      split_ifs with hc
      · exact (hne02 (Prod.ext hc.1 hc.2.1)).elim
      · rfl
    have hstep : ∀ i s_i, S.indepKernel i s_i () = PMF.pure (stepItem2b i s_i) := fun _ _ ↦ rfl
    have hzpair : ∀ i j s_i a_i s_j a_j, (i, j) ≠ ((0 : Fin 3), (2 : Fin 3)) →
        S.pairReward i j s_i a_i s_j a_j = 0 := fun i j _ _ _ _ hne ↦ by
      dsimp [S, limdpItem2b]; split_ifs with hc
      · exact (hne (Prod.ext hc.1 hc.2.1)).elim
      · rfl
    let s₁ : GroupState (ChebyshevGrid 7) (fun _ : Fin 3 ↦ Bool) univ := stepGroupA stepItem2b s₀
    let s₂ : GroupState (ChebyshevGrid 7) (fun _ : Fin 3 ↦ Bool) univ := stepGroupA stepItem2b s₁
    let s₃ : GroupState (ChebyshevGrid 7) (fun _ : Fin 3 ↦ Bool) univ := stepGroupA stepItem2b s₂
    let s₄ : GroupState (ChebyshevGrid 7) (fun _ : Fin 3 ↦ Bool) univ := stepGroupA stepItem2b s₃
    have hs₁_0 : s₁ ⟨0, mem_univ 0⟩ = (linePtA 0, true) := by simp [s₁, s₀, stepGroupA, stepItem2b]
    have hs₁_1 : s₁ ⟨1, mem_univ 1⟩ = (linePtA 3, true) := by simp [s₁, s₀, stepGroupA, stepItem2b]
    have hs₁_2 : s₁ ⟨2, mem_univ 2⟩ = (linePtA 6, true) := by simp [s₁, s₀, stepGroupA, stepItem2b]
    have hs₂_0 : s₂ ⟨0, mem_univ 0⟩ = (linePtA 1, true) := by
      simp [s₂, stepGroupA, hs₁_0, stepItem2b, linePtA]
    have hs₂_1 : s₂ ⟨1, mem_univ 1⟩ = (linePtA 3, true) := by
      simp [s₂, stepGroupA, hs₁_1, stepItem2b]
    have hs₂_2 : s₂ ⟨2, mem_univ 2⟩ = (linePtA 5, true) := by
      simp [s₂, stepGroupA, hs₁_2, stepItem2b, linePtA]
    have hs₃_0 : s₃ ⟨0, mem_univ 0⟩ = (linePtA 2, true) := by
      simp [s₃, stepGroupA, hs₂_0, stepItem2b, linePtA]
    have hs₃_1 : s₃ ⟨1, mem_univ 1⟩ = (linePtA 3, true) := by
      simp [s₃, stepGroupA, hs₂_1, stepItem2b]
    have hs₃_2 : s₃ ⟨2, mem_univ 2⟩ = (linePtA 4, true) := by
      simp [s₃, stepGroupA, hs₂_2, stepItem2b, linePtA]
    have hs₄_0 : s₄ ⟨0, mem_univ 0⟩ = (linePtA 3, true) := by
      simp [s₄, stepGroupA, hs₃_0, stepItem2b, linePtA]
    have hs₄_1 : s₄ ⟨1, mem_univ 1⟩ = (linePtA 3, true) := by
      simp [s₄, stepGroupA, hs₃_1, stepItem2b]
    have hs₄_2 : s₄ ⟨2, mem_univ 2⟩ = (linePtA 3, true) := by
      simp [s₄, stepGroupA, hs₃_2, stepItem2b, linePtA]
    have hsep₁ : SepPairA 0 2 (cutoffNextPartition V_comp (P ⊓ P') s₁) := by
      rw [show P ⊓ P' = P' from top_inf_eq P', cutoffNextPartition_def]
      intro ⟨q, hq, h0q, h2q⟩
      obtain ⟨r, hr, hqr⟩ := Finpartition.mem_bind.1 hq
      have h0r : (0 : Fin 3) ∈ r := (groupDistPartition V_comp r _).subset hqr h0q
      have hp02_mem : p02 ∈ P'.parts :=
        mem_parts_splitPartition_of_nonempty (subset_univ p02) ⟨0, by decide⟩
      have hr_eq : r = p02 := P'.eq_of_mem_parts hr hp02_mem h0r (by decide)
      subst hr_eq
      refine sepPairA_groupDistPartition_of_isolated (i₀ := 0) (j₀ := 2) (by decide)
        (fun x hx _ hx2 ↦ ?_) ⟨q, hqr, h0q, h2q⟩
      have hx02 : x = 0 ∨ x = 2 := by simpa [p02] using hx
      rcases hx02 with rfl | rfl
      · simp [s₁, s₀, V_comp, stepGroupA, stepItem2b, stateDist_apply, dist_linePtA]; norm_num
      · exact (hx2 rfl).elim
    have hrew_top : ∀ u : GroupState (ChebyshevGrid 7) (fun _ : Fin 3 ↦ Bool) univ,
        M.cutoffSubReward (Subset.refl univ) u ⊤ (fun _ ↦ ()) =
          if (u ⟨0, mem_univ 0⟩).1 = (u ⟨2, mem_univ 2⟩).1 then 1 else 0 := fun u ↦ by
      rw [← M.cutoffReward_def, M.cutoffReward_top, S.subgroupReward_eq_sum_pairs]
      let e3 : Fin 3 ≃ ↥(univ : Finset (Fin 3)) :=
        { toFun := fun i ↦ ⟨i, mem_univ i⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hsum3 : ∀ f : ↥(univ : Finset (Fin 3)) → ℝ,
          (∑ i : ↥(univ : Finset (Fin 3)), f i) =
            f ⟨0, mem_univ 0⟩ + f ⟨1, mem_univ 1⟩ + f ⟨2, mem_univ 2⟩ := fun f ↦ by
        rw [← Fintype.sum_equiv e3 (fun i ↦ f (e3 i)) f fun _ ↦ rfl, Fin.sum_univ_three]
        rfl
      rw [hsum3]; simp only [hsum3]
      dsimp [S, limdpItem2b]; norm_num
    have hrew_P' : M.cutoffSubReward (Subset.refl univ) s₀ (P ⊓ P') (fun _ ↦ ()) = 0 := by
      rw [M.cutoffSubReward_def]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [S.subgroupReward_eq_sum_pairs]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp [S, limdpItem2b]
      split_ifs with hc
      · exfalso
        have hfe := hc.2.2
        simp only [restrictGroupState_apply, s₀] at hfe
        simp only [hc.1, hc.2.1, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide, linePtA_eq_iff] at hfe
        exact absurd hfe (by decide)
      · rfl
    have hval_inf : M.cutoffValue V_comp π H 0 s₀ (P ⊓ P') = 0 := by
      rw [M.cutoffValue_def, M.cutoffSubValue_def]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      rw [cutoffStepsVal_det_unitA S stepItem2b hstep, hrew_P',
        cutoffStepsVal_eq_zero_of_sepPairA S hzpair V_comp _ _ _ _ _ _ hsep₁]
      simp
    have hZ₁ : cutoffNextPartition V_comp P s₁ = ⊤ := by
      rw [show P = ⊤ from rfl, cutoffNextPartition_top]
      exact groupDistPartition_fin3_eq_topA
        (by rw [hs₁_0, hs₁_1, stateDist_apply, dist_linePtA]; norm_num [V_comp])
        (by rw [hs₁_1, hs₁_2, stateDist_apply, dist_linePtA]; norm_num [V_comp])
    have hZ₂ : cutoffNextPartition V_comp ⊤ s₂ = ⊤ := by
      rw [cutoffNextPartition_top]
      exact groupDistPartition_fin3_eq_topA
        (by rw [hs₂_0, hs₂_1, stateDist_apply, dist_linePtA]; norm_num [V_comp])
        (by rw [hs₂_1, hs₂_2, stateDist_apply, dist_linePtA]; norm_num [V_comp])
    have hZ₃ : cutoffNextPartition V_comp ⊤ s₃ = ⊤ := by
      rw [cutoffNextPartition_top]
      exact groupDistPartition_fin3_eq_topA
        (by rw [hs₃_0, hs₃_1, stateDist_apply, dist_linePtA]; norm_num [V_comp])
        (by rw [hs₃_1, hs₃_2, stateDist_apply, dist_linePtA]; norm_num [V_comp])
    have hZ₄ : cutoffNextPartition V_comp ⊤ s₄ = ⊤ := by
      rw [cutoffNextPartition_top]
      exact groupDistPartition_fin3_eq_topA
        (by rw [hs₄_0, hs₄_1, stateDist_apply, dist_linePtA]; norm_num [V_comp])
        (by rw [hs₄_1, hs₄_2, stateDist_apply, dist_linePtA]; norm_num [V_comp])
    have hval_P : M.cutoffValue V_comp π H 0 s₀ P = 1 / 16 := by
      rw [M.cutoffValue_def, M.cutoffSubValue_def]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, H]
      rw [cutoffStepsVal_det_unitA S stepItem2b hstep, hZ₁,
        cutoffStepsVal_det_unitA S stepItem2b hstep, hZ₂,
        cutoffStepsVal_det_unitA S stepItem2b hstep, hZ₃,
        cutoffStepsVal_det_unitA S stepItem2b hstep, hZ₄,
        cutoffStepsVal_det_unitA S stepItem2b hstep, M.cutoffStepsVal_zero]
      rw [show P = ⊤ from rfl, hrew_top s₀, hrew_top s₁, hrew_top s₂, hrew_top s₃, hrew_top s₄]
      have hd0 : (s₀ ⟨0, mem_univ 0⟩).1 ≠ (s₀ ⟨2, mem_univ 2⟩).1 := by
        simp [s₀, linePtA_eq_iff]
      have hd1 : (s₁ ⟨0, mem_univ 0⟩).1 ≠ (s₁ ⟨2, mem_univ 2⟩).1 := by
        rw [hs₁_0, hs₁_2]; simp [linePtA_eq_iff]
      have hd2 : (s₂ ⟨0, mem_univ 0⟩).1 ≠ (s₂ ⟨2, mem_univ 2⟩).1 := by
        rw [hs₂_0, hs₂_2]; simp [linePtA_eq_iff]
      have hd3 : (s₃ ⟨0, mem_univ 0⟩).1 ≠ (s₃ ⟨2, mem_univ 2⟩).1 := by
        rw [hs₃_0, hs₃_2]; simp [linePtA_eq_iff]
      have hd4 : (s₄ ⟨0, mem_univ 0⟩).1 = (s₄ ⟨2, mem_univ 2⟩).1 := by
        rw [hs₄_0, hs₄_2]
      simp only [hd0, hd1, hd2, hd3, hd4, ↓reduceIte]
      have hγ : S.γ = 1 / 2 := rfl
      norm_num [hγ]
    rw [hval_inf, hval_P, htc0, mul_zero]; norm_num

end Item2bCounterexample

/-! ### Item 4: Stochastic Non-Convergence of Simple Memory Based Extraction -/

section Item4Counterexample

private def boolPMF35 : PMF Bool :=
  ⟨fun b ↦ ((if b then (3 / 5 : ℝ≥0) else 2 / 5 : ℝ≥0) : ℝ≥0∞),
    (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add]
      norm_cast; norm_num :
      (∑ b : Bool, ((if b then (3 / 5 : ℝ≥0) else 2 / 5 : ℝ≥0) : ℝ≥0∞)) = 1) ▸
      hasSum_fintype _⟩

private lemma boolPMF35_apply (b : Bool) :
    boolPMF35 b = ((if b then (3 / 5 : ℝ≥0) else 2 / 5 : ℝ≥0) : ℝ≥0∞) := rfl

private lemma boolPMF35_true_toReal : (boolPMF35 true).toReal = 3 / 5 := by
  rw [boolPMF35_apply]; simp

private lemma boolPMF35_false_toReal : (boolPMF35 false).toReal = 2 / 5 := by
  rw [boolPMF35_apply]; simp

private def kernelItem4 (i : Fin 2) (s_i : ChebyshevGrid 3 × Fin 4) (a_i : Bool) :
    PMF (ChebyshevGrid 3 × Fin 4) :=
  if i = 0 then
    if s_i.1 = linePtA 1 ∧ s_i.2 = 0 then
      boolPMF35.map fun b ↦
        if b then (linePtA 0, 3) else (linePtA 0, 2)
    else if s_i.1 = linePtA 0 ∧ (s_i.2 = 2 ∨ s_i.2 = 3) then PMF.pure (linePtA 1, s_i.2)
    else PMF.pure s_i
  else
    if s_i.1 = linePtA 2 ∧ s_i.2 = 0 then PMF.pure (linePtA 2, 1)
    else if s_i.1 = linePtA 2 ∧ s_i.2 = 1 then PMF.pure (linePtA 1, if a_i then 3 else 2)
    else PMF.pure s_i

private def limdpItem4 :
    StandardLIMDP (Fin 2) (ChebyshevGrid 3) (fun _ ↦ Fin 4) (fun _ ↦ Bool) where
  R := 0
  R_nonneg := le_rfl
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
  pairReward i j s_i _ s_j _ :=
    if i = 0 ∧ j = 1 ∧ s_i.1 = linePtA 1 ∧ s_j.1 = linePtA 1 ∧
      (s_i.2 = 2 ∨ s_i.2 = 3) ∧ s_i.2 = s_j.2 then 1 else 0
  reward_local _ _ s_i _ s_j _ hd := by
    rw [stateDist_apply] at hd
    split_ifs with hc
    · rw [hc.2.2.1, hc.2.2.2.1, dist_self] at hd; linarith
    · rfl
  indepKernel := kernelItem4
  speed_limit i s_i a_i s'_i hd := by
    rw [stateDist_apply] at hd
    dsimp [kernelItem4]
    by_cases hi : i = 0
    · simp only [eq_true hi, ↓reduceIte]
      by_cases h01 : s_i.1 = linePtA 1 ∧ s_i.2 = 0
      · simp only [eq_true h01, ↓reduceIte]
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro b; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs with heq
        · subst heq; rw [h01.1, dist_linePtA] at hd; norm_num at hd
        · rfl
        · subst heq; rw [h01.1, dist_linePtA] at hd; norm_num at hd
        · rfl
      · simp only [eq_false h01, ↓reduceIte]
        by_cases h02 : s_i.1 = linePtA 0 ∧ (s_i.2 = 2 ∨ s_i.2 = 3)
        · simp only [eq_true h02, ↓reduceIte]; rw [PMF.pure_apply]; split_ifs with heq
          · subst heq; rw [h02.1, dist_linePtA] at hd; norm_num at hd
          · rfl
        · simp only [eq_false h02, ↓reduceIte]; rw [PMF.pure_apply]; split_ifs with heq
          · subst heq; rw [dist_self] at hd; linarith
          · rfl
    · simp only [eq_false hi, ↓reduceIte]
      by_cases h10 : s_i.1 = linePtA 2 ∧ s_i.2 = 0
      · simp only [eq_true h10, ↓reduceIte]; rw [PMF.pure_apply]; split_ifs with heq
        · subst heq; rw [h10.1, dist_self] at hd; linarith
        · rfl
      · simp only [eq_false h10, ↓reduceIte]
        by_cases h11 : s_i.1 = linePtA 2 ∧ s_i.2 = 1
        · simp only [eq_true h11, ↓reduceIte]
          refine PMF.pure_apply_of_ne _ _ fun heq ↦ ?_
          rw [heq, h11.1] at hd; dsimp only at hd; rw [dist_linePtA] at hd; norm_num at hd
        · simp only [eq_false h11, ↓reduceIte]; rw [PMF.pure_apply]; split_ifs with heq
          · subst heq; rw [dist_self] at hd; linarith
          · rfl

/-- Counterexample showing that without `S.IsDeterministic`, `SimpleMemory` does not
necessarily converge to `optJointValue` as $(\xi, \eta) \to (\infty, \infty)$ even when all
agents start within `V_exec` (`main.tex:341-343`, `## Formalization Notes` Item 4). -/
theorem exists_stochastic_simpleMemory_counterexample :
    ∃ (S : StandardLIMDP (Fin 2) (ChebyshevGrid 3) (fun _ ↦ Fin 4) (fun _ ↦ Bool))
      (V_exec : ℝ) (s₀ : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4)),
      0 ≤ S.R ∧ S.R < V_exec ∧
      (⊤ : Finpartition (univ : Finset (Fin 2))) ≤ distPartition V_exec s₀ ∧
      ¬ Filter.Tendsto
          (fun p : ℝ × ℕ ↦
            S.toGeneralizedLIMDP.nonMarkovValue (S.simpleMemoryPolicy V_exec p.1 p.2) s₀)
          (Filter.atTop ×ˢ Filter.atTop) (nhds (S.toGeneralizedLIMDP.optJointValue s₀)) := by
  let S := limdpItem4
  let M := S.toGeneralizedLIMDP
  let V_exec : ℝ := 1
  let s₀ : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4) :=
    fun i ↦ if i = 0 then (linePtA 1, 0) else (linePtA 2, 0)
  let s₁T : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4) :=
    fun i ↦ if i = 0 then (linePtA 0, 3) else (linePtA 2, 1)
  let s₁F : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4) :=
    fun i ↦ if i = 0 then (linePtA 0, 2) else (linePtA 2, 1)
  let s₂TT : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4) := fun _ ↦ (linePtA 1, 3)
  let s₂TF : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4) :=
    fun i ↦ if i = 0 then (linePtA 1, 3) else (linePtA 1, 2)
  let s₂FT : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4) :=
    fun i ↦ if i = 0 then (linePtA 1, 2) else (linePtA 1, 3)
  let s₂FF : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4) := fun _ ↦ (linePtA 1, 2)
  have hview : (⊤ : Finpartition (univ : Finset (Fin 2))) ≤ distPartition V_exec s₀ :=
    top_le_distPartition_of_stateDist_le fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [s₀, V_exec, stateDist_apply, dist_linePtA] <;> norm_num
  have hγ : M.γ = 1 / 2 := S.toGeneralizedLIMDP_γ
  have htr_abs : ∀ u : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4),
      (u 0).1 = linePtA 1 ∧ ((u 0).2 = 2 ∨ (u 0).2 = 3) →
      (u 1).1 = linePtA 1 ∧ ((u 1).2 = 2 ∨ (u 1).2 = 3) →
      ∀ a : JointAction (fun _ : Fin 2 ↦ Bool), M.jointTransition u a = PMF.pure u := by
    intro u hu0 hu1 a
    rw [S.jointTransition_eq_prodPMF]; refine pmf_eq_pure_iffA.2 ?_; rw [prodPMF_apply]
    rw [Fin.prod_univ_two]
    have h0 : S.indepKernel 0 (u 0) (a 0) (u 0) = 1 := by
      dsimp [S, limdpItem4, kernelItem4]
      have hc1 : ¬ ((u 0).1 = linePtA 1 ∧ (u 0).2 = 0) := fun h ↦ by
        rcases hu0.2 with h22 | h22 <;> exact absurd (h22.symm.trans h.2) (by decide)
      have hc2 : ¬ ((u 0).1 = linePtA 0 ∧ ((u 0).2 = 2 ∨ (u 0).2 = 3)) := fun h ↦
        absurd (linePtA_eq_iff.1 (hu0.1.symm.trans h.1)) (by decide)
      simp only [↓reduceIte, hc1, hc2]; exact PMF.pure_apply_self _
    have h1 : S.indepKernel 1 (u 1) (a 1) (u 1) = 1 := by
      dsimp [S, limdpItem4, kernelItem4]
      have hc1 : ¬ ((u 1).1 = linePtA 2 ∧ (u 1).2 = 0) := fun h ↦
        absurd (linePtA_eq_iff.1 (hu1.1.symm.trans h.1)) (by decide)
      have hc2 : ¬ ((u 1).1 = linePtA 2 ∧ (u 1).2 = 1) := fun h ↦
        absurd (linePtA_eq_iff.1 (hu1.1.symm.trans h.1)) (by decide)
      simp only [hc1, hc2, ↓reduceIte]; exact PMF.pure_apply_self _
    rw [h0, h1, mul_one]
  have hjr_u : ∀ u a, M.jointReward u a =
      if (u 0).1 = linePtA 1 ∧ (u 1).1 = linePtA 1 ∧
        ((u 0).2 = 2 ∨ (u 0).2 = 3) ∧ (u 0).2 = (u 1).2 then 1 else 0 := by
    intro u a
    rw [S.jointReward_eq_sum_pairs, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [S, limdpItem4]; norm_num
  have htr_s₀ : ∀ a : JointAction (fun _ : Fin 2 ↦ Bool),
      M.jointTransition s₀ a = boolPMF35.map fun b ↦ if b then s₁T else s₁F := by
    classical
    intro a; ext u
    rw [S.jointTransition_eq_prodPMF, prodPMF_apply, Fin.prod_univ_two, PMF.map_apply]
    have hk0 : S.indepKernel 0 (s₀ 0) (a 0) =
        boolPMF35.map fun b ↦
          if b then (linePtA 0, (3 : Fin 4)) else (linePtA 0, (2 : Fin 4)) := by
      dsimp [S, limdpItem4, kernelItem4, s₀]; simp
    have hk1 : S.indepKernel 1 (s₀ 1) (a 1) = PMF.pure (linePtA 2, (1 : Fin 4)) := by
      dsimp [S, limdpItem4, kernelItem4, s₀]; simp
    rw [hk0, hk1, PMF.map_apply]
    have hTF_ne : s₁T ≠ s₁F := fun h ↦ by
      have h02 : (s₁T 0).2 = (s₁F 0).2 := congrArg (fun x ↦ (x 0).2) h
      simp [s₁T, s₁F] at h02
    by_cases huT : u = s₁T
    · subst huT
      rw [tsum_eq_single true (fun b hb ↦ by cases b <;> [simp [s₁T]; exact (hb rfl).elim])]
      rw [tsum_eq_single true (fun b hb ↦ by
        cases b <;> [simp [hTF_ne]; exact (hb rfl).elim])]
      simp [s₁T]
    · by_cases huF : u = s₁F
      · subst huF
        rw [tsum_eq_single false (fun b hb ↦ by cases b <;> [exact (hb rfl).elim; simp [s₁F]])]
        rw [tsum_eq_single false (fun b hb ↦ by
          cases b <;> [exact (hb rfl).elim; simp [hTF_ne.symm]])]
        simp [s₁F]
      · have h0_z : (∑' b, if u 0 = if b then (linePtA 0, (3 : Fin 4)) else (linePtA 0, (2 : Fin 4))
            then boolPMF35 b else 0) * (PMF.pure (linePtA 2, (1 : Fin 4))) (u 1) = 0 := by
          by_cases hu1 : u 1 = (linePtA 2, (1 : Fin 4))
          · have hz_b : ∀ b : Bool, u 0 ≠ if b then (linePtA 0, 3) else (linePtA 0, 2) := by
              intro b heq; cases b
              · apply huF; funext i; fin_cases i <;> simp [s₁F, heq, hu1]
              · apply huT; funext i; fin_cases i <;> simp [s₁T, heq, hu1]
            simp [hz_b]
          · rw [PMF.pure_apply_of_ne _ _ hu1, mul_zero]
        have hr_z : (∑' b, if u = if b then s₁T else s₁F then boolPMF35 b else 0) = 0 :=
          tsum_eq_zero_iff.2 fun b ↦ by cases b <;> simp [huT, huF]
        convert h0_z.trans hr_z.symm
  have htr_s₁T : ∀ a : JointAction (fun _ : Fin 2 ↦ Bool),
      M.jointTransition s₁T a = PMF.pure (if a 1 then s₂TT else s₂TF) := by
    intro a; rw [S.jointTransition_eq_prodPMF]; refine pmf_eq_pure_iffA.2 ?_
    rw [prodPMF_apply, Fin.prod_univ_two]
    have h0 : S.indepKernel 0 (s₁T 0) (a 0) ((if a 1 then s₂TT else s₂TF) 0) = 1 := by
      dsimp [S, limdpItem4, kernelItem4, s₁T, s₂TT, s₂TF]
      have hc1 : ¬ (linePtA 0 = linePtA 1 ∧ (3 : Fin 4) = 0) :=
        fun h ↦ absurd (linePtA_eq_iff (L := 3) |>.1 h.1) (by decide)
      simp only [↓reduceIte, hc1]; cases a 1 <;> simp
    have h1 : S.indepKernel 1 (s₁T 1) (a 1) ((if a 1 then s₂TT else s₂TF) 1) = 1 := by
      dsimp [S, limdpItem4, kernelItem4, s₁T, s₂TT, s₂TF]
      cases a 1 <;> simp
    rw [h0, h1, mul_one]
  have htr_s₁F : ∀ a : JointAction (fun _ : Fin 2 ↦ Bool),
      M.jointTransition s₁F a = PMF.pure (if a 1 then s₂FT else s₂FF) := by
    intro a; rw [S.jointTransition_eq_prodPMF]; refine pmf_eq_pure_iffA.2 ?_
    rw [prodPMF_apply, Fin.prod_univ_two]
    have h0 : S.indepKernel 0 (s₁F 0) (a 0) ((if a 1 then s₂FT else s₂FF) 0) = 1 := by
      dsimp [S, limdpItem4, kernelItem4, s₁F, s₂FT, s₂FF]
      have hc1 : ¬ (linePtA 0 = linePtA 1 ∧ (2 : Fin 4) = 0) :=
        fun h ↦ absurd (linePtA_eq_iff (L := 3) |>.1 h.1) (by decide)
      simp only [↓reduceIte, hc1]; cases a 1 <;> simp
    have h1 : S.indepKernel 1 (s₁F 1) (a 1) ((if a 1 then s₂FT else s₂FF) 1) = 1 := by
      dsimp [S, limdpItem4, kernelItem4, s₁F, s₂FT, s₂FF]
      cases a 1 <;> simp
    rw [h0, h1, mul_one]
  let π_opt : StationaryPolicy (Fin 2) (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4)
      (fun _ : Fin 2 ↦ Bool) :=
    fun s ↦ PMF.pure (fun _ ↦ decide ((s 0).2 = 3))
  have hbell_opt : ∀ u, M.stationaryValue π_opt u =
      M.jointReward u (fun _ ↦ decide ((u 0).2 = 3)) +
        (1 / 2 : ℝ) * ∑ s', (M.jointTransition u (fun _ ↦ decide ((u 0).2 = 3)) s').toReal *
          M.stationaryValue π_opt s' := by
    intro u; classical
    have hb := congrFun (randPolicyBellmanOp_randPolicyValue M.jointTransition M.jointReward
      M.γ_nonneg M.γ_lt_one π_opt).symm u
    rw [← M.stationaryValue_def, randPolicyBellmanOp_apply,
      Fintype.sum_eq_single (fun _ : Fin 2 ↦ decide ((u 0).2 = 3)) fun _ h ↦ by
        simp [π_opt, PMF.pure_apply_of_ne _ _ h],
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, bellmanActionVal_def, hγ] at hb
    exact hb
  have hv_TT : M.stationaryValue π_opt s₂TT = 2 := by
    have h := hbell_opt s₂TT
    rw [htr_abs s₂TT ⟨rfl, Or.inr rfl⟩ ⟨rfl, Or.inr rfl⟩] at h
    rw [Fintype.sum_eq_single s₂TT fun _ hn ↦ by rw [PMF.pure_apply_of_ne _ _ hn]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hjr_u] at h
    have hr : (if (s₂TT 0).1 = linePtA 1 ∧ (s₂TT 1).1 = linePtA 1 ∧
        ((s₂TT 0).2 = 2 ∨ (s₂TT 0).2 = 3) ∧ (s₂TT 0).2 = (s₂TT 1).2
        then (1 : ℝ) else 0) = 1 := by simp [s₂TT]
    rw [hr] at h; linarith
  have hv_FF : M.stationaryValue π_opt s₂FF = 2 := by
    have h := hbell_opt s₂FF
    rw [htr_abs s₂FF ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inl rfl⟩] at h
    rw [Fintype.sum_eq_single s₂FF fun _ hn ↦ by rw [PMF.pure_apply_of_ne _ _ hn]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hjr_u] at h
    have hr : (if (s₂FF 0).1 = linePtA 1 ∧ (s₂FF 1).1 = linePtA 1 ∧
        ((s₂FF 0).2 = 2 ∨ (s₂FF 0).2 = 3) ∧ (s₂FF 0).2 = (s₂FF 1).2
        then (1 : ℝ) else 0) = 1 := by simp [s₂FF]
    rw [hr] at h; linarith
  have hv_1T : M.stationaryValue π_opt s₁T = 1 := by
    have h := hbell_opt s₁T
    rw [htr_s₁T] at h
    have hdec : decide ((s₁T 0).2 = 3) = true := by simp [s₁T]
    simp only [hdec, ↓reduceIte] at h
    rw [Fintype.sum_eq_single s₂TT fun _ hn ↦ by rw [PMF.pure_apply_of_ne _ _ hn]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hv_TT, hjr_u] at h
    have hr : (if (s₁T 0).1 = linePtA 1 ∧ (s₁T 1).1 = linePtA 1 ∧
        ((s₁T 0).2 = 2 ∨ (s₁T 0).2 = 3) ∧ (s₁T 0).2 = (s₁T 1).2
        then (1 : ℝ) else 0) = 0 := by simp [s₁T, linePtA_eq_iff, (by decide : (0 : Fin 3) ≠ 1)]
    rw [hr] at h; linarith
  have hv_1F : M.stationaryValue π_opt s₁F = 1 := by
    have h := hbell_opt s₁F
    rw [htr_s₁F] at h
    have hdec : decide ((s₁F 0).2 = 3) = false := by simp [s₁F]
    simp only [hdec, Bool.false_eq_true, ↓reduceIte] at h
    rw [Fintype.sum_eq_single s₂FF fun _ hn ↦ by rw [PMF.pure_apply_of_ne _ _ hn]; simp,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hv_FF, hjr_u] at h
    have hr : (if (s₁F 0).1 = linePtA 1 ∧ (s₁F 1).1 = linePtA 1 ∧
        ((s₁F 0).2 = 2 ∨ (s₁F 0).2 = 3) ∧ (s₁F 0).2 = (s₁F 1).2
        then (1 : ℝ) else 0) = 0 := by simp [s₁F, linePtA_eq_iff, (by decide : (0 : Fin 3) ≠ 1)]
    rw [hr] at h; linarith
  have hv_0 : M.stationaryValue π_opt s₀ = 1 / 2 := by
    have h := hbell_opt s₀
    rw [htr_s₀] at h
    have hr0 : M.jointReward s₀ (fun _ ↦ decide ((s₀ 0).2 = 3)) = 0 := by
      rw [hjr_u]; simp [s₀, linePtA_eq_iff]
    rw [hr0, zero_add, sum_map_toReal_mul] at h
    have hsum_b : ∑ b : Bool, (boolPMF35 b).toReal *
        M.stationaryValue π_opt (if b then s₁T else s₁F) = 1 := by
      rw [Fintype.sum_bool, boolPMF35_true_toReal, boolPMF35_false_toReal]
      simp [hv_1T, hv_1F]; norm_num
    rw [hsum_b] at h; linarith
  have hopt_lb : (1 / 2 : ℝ) ≤ M.optJointValue s₀ := by
    linarith [M.nonMarkovValue_le_optJointValue (NonMarkovPolicy.ofStationary π_opt) s₀,
      congrFun (M.nonMarkovValue_ofStationary π_opt) s₀, hv_0]
  have hdecent_ub : ∀ π : NonMarkovPolicy (Fin 2) (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4)
      (fun _ : Fin 2 ↦ Bool), IsGroupDecentralizedNonMarkov V_exec π →
      M.nonMarkovValue π s₀ ≤ 3 / 10 := by
    intro π hπ
    obtain ⟨π_grp, hπ_eq⟩ := (isGroupDecentralizedNonMarkov_iff).1 hπ
    have hdist_1 : ∀ s₁ ∈ ({s₁T, s₁F} : Set _),
        distPartition V_exec s₁ = ⊥ := by
      intro s₁ hs₁
      refine le_antisymm (fun q hq ↦ ?_) bot_le
      rw [distPartition_def] at hq
      obtain ⟨i, hiq⟩ :=
        (groupDistPartition V_exec univ (restrictState univ s₁)).nonempty_of_mem_parts hq
      have hsame : ∀ j ∈ q, j = i := fun j hjq ↦ by
        have hrel := ((same_part_groupDistPartition_iff hq hiq).1 hjq).2
        have heqv : ∀ {u v : Fin 2},
            Relation.EqvGen (DistStepRel V_exec (restrictState univ s₁)) u v → u = v := by
          intro u v huv; induction huv with
          | rel u v hst =>
            obtain ⟨_, _, hd⟩ := distStepRel_iff.1 hst; by_contra hne
            obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
            · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
              · exact hne rfl
              · rcases hs₁ with rfl | rfl <;>
                  simp [s₁T, s₁F, V_exec, stateDist_apply, dist_linePtA] at hd
            · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
              · rcases hs₁ with rfl | rfl <;>
                  simp [s₁T, s₁F, V_exec, stateDist_apply, dist_linePtA] at hd
              · exact hne rfl
          | refl _ => rfl | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        exact (heqv hrel).symm
      have hbot_mem : {i} ∈ (⊥ : Finpartition (univ : Finset (Fin 2))).parts := by
        simp only [Finpartition.parts_bot, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨i, mem_univ i, rfl⟩
      exact ⟨{i}, hbot_mem, fun j hj ↦ mem_singleton.2 (hsame j hj)⟩
    have h1_mem : ∀ s₁ ∈ ({s₁T, s₁F} : Set _),
        ({1} : Finset (Fin 2)) ∈ (distPartition V_exec s₁).parts := fun s₁ hs₁ ↦ by
      rw [hdist_1 s₁ hs₁]
      simp only [Finpartition.parts_bot, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨1, mem_univ 1, rfl⟩
    let τ_ref := (TrajectoryPrefix.initial s₀).snoc (fun _ ↦ false) s₁T
    let H₁ := infoHistory V_exec τ_ref {1}
    have hinfo_eq : ∀ (a₀ : JointAction (fun _ : Fin 2 ↦ Bool))
        (s₁ : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4)),
        s₁ ∈ ({s₁T, s₁F} : Set _) →
        infoHistory V_exec ((TrajectoryPrefix.initial s₀).snoc a₀ s₁) {1} = H₁ ∧
        restrictState {1} s₁ = restrictState {1} s₁T := by
      intro a₀ s₁ hs₁
      refine ⟨?_, ?_⟩
      · let τ := (TrajectoryPrefix.initial s₀).snoc a₀ s₁
        ext ⟨obs, t'⟩
        dsimp only [H₁]
        simp only [mem_infoHistory_iff, isCommChain_iff]
        have heq_part : ∀ (u : ℕ) (hu : u ≤ 1)
            (c : ∀ v : ℕ, u ≤ v → v ≤ 1 → Finset (Fin 2)),
            (∀ v hv₁ hv₂,
              c v hv₁ hv₂ ∈ (distPartition V_exec (τ.states ⟨v, Nat.lt_succ_of_le hv₂⟩)).parts) ↔
            (∀ v hv₁ hv₂,
              c v hv₁ hv₂ ∈
                (distPartition V_exec (τ_ref.states ⟨v, Nat.lt_succ_of_le hv₂⟩)).parts) := by
          intro u hu c
          refine forall₃_congr fun v hv₁ hv₂ ↦ ?_
          rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 hv₂) with rfl | rfl
          · have hst₁ : τ.states ⟨0, Nat.lt_succ_of_le hv₂⟩ = s₀ := by
              change ((TrajectoryPrefix.initial s₀).snoc a₀ s₁).states (Fin.castSucc 0) = s₀
              rw [TrajectoryPrefix.states_snoc_castSucc, TrajectoryPrefix.states_initial]
            have hst₂ : τ_ref.states ⟨0, Nat.lt_succ_of_le hv₂⟩ = s₀ := by
              change ((TrajectoryPrefix.initial s₀).snoc (fun _ ↦ false) s₁T).states
                (Fin.castSucc 0) = s₀
              rw [TrajectoryPrefix.states_snoc_castSucc, TrajectoryPrefix.states_initial]
            rw [hst₁, hst₂]
          · have hst₁ : τ.states ⟨1, Nat.lt_succ_of_le hv₂⟩ = s₁ := by
              change ((TrajectoryPrefix.initial s₀).snoc a₀ s₁).states (Fin.last 1) = s₁
              exact TrajectoryPrefix.states_snoc_last _ _ _
            have hst₂ : τ_ref.states ⟨1, Nat.lt_succ_of_le hv₂⟩ = s₁T := by
              change ((TrajectoryPrefix.initial s₀).snoc (fun _ ↦ false) s₁T).states
                (Fin.last 1) = s₁T
              exact TrajectoryPrefix.states_snoc_last _ _ _
            rw [hst₁, hst₂, hdist_1 s₁ hs₁, hdist_1 s₁T (Set.mem_insert _ _)]
        constructor <;> rintro ⟨t'', ht'', z', ⟨c, hc₀, hc₁, hparts, hov⟩, heq⟩
        · refine ⟨t'', ht'', z', ⟨c, hc₀, hc₁, (heq_part t'' ht'' c).1 hparts, hov⟩, ?_⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; congr 1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht'' with rfl | rfl
          · have hst₁ : τ.states ⟨0, Nat.lt_succ_of_le ht''⟩ = s₀ := by
              change ((TrajectoryPrefix.initial s₀).snoc a₀ s₁).states (Fin.castSucc 0) = s₀
              rw [TrajectoryPrefix.states_snoc_castSucc, TrajectoryPrefix.states_initial]
            have hst₂ : τ_ref.states ⟨0, Nat.lt_succ_of_le ht''⟩ = s₀ := by
              change ((TrajectoryPrefix.initial s₀).snoc (fun _ ↦ false) s₁T).states
                (Fin.castSucc 0) = s₀
              rw [TrajectoryPrefix.states_snoc_castSucc, TrajectoryPrefix.states_initial]
            rw [hst₁, hst₂]
          · have hz1 : z' = {1} := hc₀.symm.trans hc₁
            subst hz1
            have hst₁ : τ.states ⟨1, Nat.lt_succ_of_le ht''⟩ = s₁ := by
              change ((TrajectoryPrefix.initial s₀).snoc a₀ s₁).states (Fin.last 1) = s₁
              exact TrajectoryPrefix.states_snoc_last _ _ _
            have hst₂ : τ_ref.states ⟨1, Nat.lt_succ_of_le ht''⟩ = s₁T := by
              change ((TrajectoryPrefix.initial s₀).snoc (fun _ ↦ false) s₁T).states
                (Fin.last 1) = s₁T
              exact TrajectoryPrefix.states_snoc_last _ _ _
            rw [hst₁, hst₂]
            congr 1; funext ⟨i, hi⟩; have hi1 : i = 1 := mem_singleton.1 hi; subst hi1
            simp only [restrictState_apply]
            rcases hs₁ with rfl | rfl <;> rfl
        · refine ⟨t'', ht'', z', ⟨c, hc₀, hc₁, (heq_part t'' ht'' c).2 hparts, hov⟩, ?_⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; congr 1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht'' with rfl | rfl
          · have hst₁ : τ.states ⟨0, Nat.lt_succ_of_le ht''⟩ = s₀ := by
              change ((TrajectoryPrefix.initial s₀).snoc a₀ s₁).states (Fin.castSucc 0) = s₀
              rw [TrajectoryPrefix.states_snoc_castSucc, TrajectoryPrefix.states_initial]
            have hst₂ : τ_ref.states ⟨0, Nat.lt_succ_of_le ht''⟩ = s₀ := by
              change ((TrajectoryPrefix.initial s₀).snoc (fun _ ↦ false) s₁T).states
                (Fin.castSucc 0) = s₀
              rw [TrajectoryPrefix.states_snoc_castSucc, TrajectoryPrefix.states_initial]
            rw [hst₁, hst₂]
          · have hz1 : z' = {1} := hc₀.symm.trans hc₁
            subst hz1
            have hst₁ : τ.states ⟨1, Nat.lt_succ_of_le ht''⟩ = s₁ := by
              change ((TrajectoryPrefix.initial s₀).snoc a₀ s₁).states (Fin.last 1) = s₁
              exact TrajectoryPrefix.states_snoc_last _ _ _
            have hst₂ : τ_ref.states ⟨1, Nat.lt_succ_of_le ht''⟩ = s₁T := by
              change ((TrajectoryPrefix.initial s₀).snoc (fun _ ↦ false) s₁T).states
                (Fin.last 1) = s₁T
              exact TrajectoryPrefix.states_snoc_last _ _ _
            rw [hst₁, hst₂]
            congr 1; funext ⟨i, hi⟩; have hi1 : i = 1 := mem_singleton.1 hi; subst hi1
            simp only [restrictState_apply]
            rcases hs₁ with rfl | rfl <;> rfl
      · funext ⟨i, hi⟩; have hi1 : i = 1 := mem_singleton.1 hi; subst hi1
        simp only [restrictState_apply]
        rcases hs₁ with rfl | rfl <;> rfl
    let q₁ : PMF Bool :=
      (π_grp {1} H₁ (restrictState {1} s₁T)).map fun g ↦ g ⟨1, mem_singleton_self 1⟩
    have hact1 : ∀ a₀ s₁, s₁ ∈ ({s₁T, s₁F} : Set _) →
        ((π 1 ((TrajectoryPrefix.initial s₀).snoc a₀ s₁)).map fun a ↦ a 1) = q₁ := by
      intro a₀ s₁ hs₁
      let τ := (TrajectoryPrefix.initial s₀).snoc a₀ s₁
      have hcur : τ.currentState = s₁ := TrajectoryPrefix.currentState_snoc _ _ _
      have hmem : ({1} : Finset (Fin 2)) ∈ (distPartition V_exec τ.currentState).parts :=
        hcur ▸ h1_mem s₁ hs₁
      have hmarg : (π 1 τ).map (restrictAction {1}) =
          π_grp {1} (infoHistory V_exec τ {1}) (restrictState {1} τ.currentState) := by
        rw [hπ_eq 1 τ, PMF.map_comp]
        have hcomp : restrictAction ({1} : Finset (Fin 2)) ∘ univPiEquiv (fun _ : Fin 2 ↦ Bool) =
            fun (θ : ∀ i : (univ : Finset (Fin 2)), Bool) (i : ({1} : Finset (Fin 2))) ↦
              θ ⟨i.1, (distPartition V_exec τ.currentState).subset hmem i.2⟩ := by
          funext θ i; simp [restrictAction_apply, univPiEquiv_apply]
        rw [hcomp]
        exact map_restrict_partProdPMF (distPartition V_exec τ.currentState) _ hmem
      have hproj : (fun a : JointAction (fun _ : Fin 2 ↦ Bool) ↦ a 1) =
          (fun g : GroupAction (fun _ : Fin 2 ↦ Bool) {1} ↦ g ⟨1, mem_singleton_self 1⟩) ∘
            restrictAction {1} := by funext a; simp [restrictAction_apply]
      rw [hproj, ← PMF.map_comp, hmarg, hcur]
      obtain ⟨hI, hS⟩ := hinfo_eq a₀ s₁ hs₁
      rw [hI, hS]
    have hdist_2 : ∀ k : ℕ,
        (M.trajPrefixPMF π s₀ (k + 2)).map TrajectoryPrefix.currentState =
          boolPMF35.bind fun b ↦
            q₁.map fun a₁ ↦
              if b then (if a₁ then s₂TT else s₂TF) else (if a₁ then s₂FT else s₂FF) := by
      intro k; induction k with
      | zero =>
        rw [M.trajPrefixPMF_succ, M.trajPrefixPMF_succ, M.trajPrefixPMF_zero, PMF.pure_bind,
          PMF.map_bind, PMF.bind_bind]
        simp_rw [TrajectoryPrefix.currentState_initial, htr_s₀, PMF.map_bind, PMF.map_comp,
          Function.comp_def, TrajectoryPrefix.currentState_snoc, PMF.bind_map]
        simp_rw [show (fun x : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4) ↦ x) = id
          from rfl, PMF.map_id, Function.comp_def, TrajectoryPrefix.currentState_snoc]
        have hdrop : ∀ (a₀ : JointAction (fun _ : Fin 2 ↦ Bool)),
            (boolPMF35.bind fun b ↦
              (π 1 ((TrajectoryPrefix.initial s₀).snoc a₀ (if b then s₁T else s₁F))).bind fun a₁ ↦
                M.jointTransition (if b then s₁T else s₁F) a₁) =
            boolPMF35.bind fun b ↦ q₁.map fun a₁ ↦
              if b then (if a₁ then s₂TT else s₂TF) else (if a₁ then s₂FT else s₂FF) := by
          intro a₀; congr 1; funext b; cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            simp_rw [htr_s₁F]
            rw [← Function.comp_def PMF.pure (fun a₁ : JointAction (fun _ : Fin 2 ↦ Bool) ↦
                if a₁ 1 then s₂FT else s₂FF),
              PMF.bind_pure_comp,
              show (fun a₁ : JointAction (fun _ : Fin 2 ↦ Bool) ↦ if a₁ 1 then s₂FT else s₂FF) =
                (fun a₁ : Bool ↦ if a₁ then s₂FT else s₂FF) ∘ (fun a ↦ a 1) from rfl,
              ← PMF.map_comp, hact1 a₀ s₁F (Set.mem_insert_of_mem _ rfl)]
          · simp only [↓reduceIte]
            simp_rw [htr_s₁T]
            rw [← Function.comp_def PMF.pure (fun a₁ : JointAction (fun _ : Fin 2 ↦ Bool) ↦
                if a₁ 1 then s₂TT else s₂TF),
              PMF.bind_pure_comp,
              show (fun a₁ : JointAction (fun _ : Fin 2 ↦ Bool) ↦ if a₁ 1 then s₂TT else s₂TF) =
                (fun a₁ : Bool ↦ if a₁ then s₂TT else s₂TF) ∘ (fun a ↦ a 1) from rfl,
              ← PMF.map_comp, hact1 a₀ s₁T (Set.mem_insert _ _)]
        simp_rw [hdrop]
        exact PMF.bind_const _ _
      | succ k ih =>
        rw [M.trajPrefixPMF_succ, PMF.map_bind]
        have hstep_abs : ∀ τ ∈ (M.trajPrefixPMF π s₀ (k + 2)).support,
            ((π (k + 2) τ).bind fun a ↦ (M.jointTransition τ.currentState a).map
              (TrajectoryPrefix.currentState ∘ τ.snoc a)) = PMF.pure τ.currentState := by
          intro τ hτ
          have hmem_s : τ.currentState ∈
              ((M.trajPrefixPMF π s₀ (k + 2)).map TrajectoryPrefix.currentState).support :=
            (PMF.mem_support_map_iff _ _ _).2 ⟨τ, hτ, rfl⟩
          rw [ih] at hmem_s
          obtain ⟨b, _, hb_s⟩ := (PMF.mem_support_bind_iff _ _ _).1 hmem_s
          obtain ⟨a₁, _, hu_eq⟩ := (PMF.mem_support_map_iff _ _ _).1 hb_s
          have hu_abs : M.jointTransition τ.currentState = fun _ ↦ PMF.pure τ.currentState := by
            funext a; apply htr_abs
            · cases b <;> cases a₁ <;>
                simp only [Bool.false_eq_true, ↓reduceIte] at hu_eq <;>
                rw [← hu_eq] <;> simp [s₂TT, s₂TF, s₂FT, s₂FF]
            · cases b <;> cases a₁ <;>
                simp only [Bool.false_eq_true, ↓reduceIte] at hu_eq <;>
                rw [← hu_eq] <;> simp [s₂TT, s₂TF, s₂FT, s₂FF]
          have hcomp : ∀ a, (M.jointTransition τ.currentState a).map
              (TrajectoryPrefix.currentState ∘ τ.snoc a) = PMF.pure τ.currentState := fun a ↦ by
            rw [congrFun hu_abs a, PMF.pure_map]
            simp only [Function.comp_apply, TrajectoryPrefix.currentState_snoc]
          simp_rw [hcomp]; exact PMF.bind_const _ _
        have hbind_eq : (M.trajPrefixPMF π s₀ (k + 2)).bind (fun τ ↦
            (π (k + 2) τ).bind fun a ↦ (M.jointTransition τ.currentState a).map
              (TrajectoryPrefix.currentState ∘ τ.snoc a)) =
            (M.trajPrefixPMF π s₀ (k + 2)).bind fun τ ↦ PMF.pure τ.currentState := by
          ext x; rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun τ ↦ ?_
          by_cases hτ : τ ∈ (M.trajPrefixPMF π s₀ (k + 2)).support
          · rw [hstep_abs τ hτ]
          · have h0 : M.trajPrefixPMF π s₀ (k + 2) τ = 0 :=
              not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 hτ)
            rw [h0, zero_mul, zero_mul]
        rw [← Function.comp_def PMF.pure TrajectoryPrefix.currentState, PMF.bind_pure_comp]
          at hbind_eq
        simp_rw [PMF.map_bind, PMF.map_comp]
        rw [hbind_eq, ih]
    have hexp_0 : M.expectedStepReward π s₀ 0 = 0 := by
      classical
      rw [M.expectedStepReward_def, M.trajPrefixPMF_zero,
        Fintype.sum_eq_single (TrajectoryPrefix.initial s₀) fun _ h ↦ by
          rw [PMF.pure_apply_of_ne _ _ h]; simp,
        PMF.pure_apply_self, ENNReal.toReal_one, one_mul, TrajectoryPrefix.currentState_initial]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hjr_u]; simp [s₀, linePtA_eq_iff]
    have hexp_1 : M.expectedStepReward π s₀ 1 = 0 := by
      classical
      rw [M.expectedStepReward_def, M.trajPrefixPMF_succ, M.trajPrefixPMF_zero, PMF.pure_bind]
      rw [sum_bind_toReal_mul]
      refine Finset.sum_eq_zero fun a₀ _ ↦ mul_eq_zero_of_right _ ?_
      rw [sum_map_toReal_mul]
      simp_rw [TrajectoryPrefix.currentState_snoc, TrajectoryPrefix.currentState_initial, htr_s₀,
        sum_map_toReal_mul]
      refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun a₁ _ ↦ mul_eq_zero_of_right _ ?_
      rw [hjr_u]
      cases b <;> simp [s₁F, s₁T, linePtA_eq_iff, (by decide : (0 : Fin 3) ≠ 1)]
    have hexp_ge2 : ∀ k : ℕ, M.expectedStepReward π s₀ (k + 2) ≤ 3 / 5 := by
      intro k; classical
      let rState (u : JointState (ChebyshevGrid 3) (fun _ : Fin 2 ↦ Fin 4)) : ℝ :=
        if (u 0).1 = linePtA 1 ∧ (u 1).1 = linePtA 1 ∧
          ((u 0).2 = 2 ∨ (u 0).2 = 3) ∧ (u 0).2 = (u 1).2 then 1 else 0
      have hrew_r : M.expectedStepReward π s₀ (k + 2) =
          ∑ τ, (M.trajPrefixPMF π s₀ (k + 2) τ).toReal * rState τ.currentState := by
        rw [M.expectedStepReward_def]
        refine sum_congr rfl fun τ _ ↦ congrArg _ ?_
        simp_rw [hjr_u]; dsimp only [rState]
        simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hrew_r, ← sum_map_toReal_mul (M.trajPrefixPMF π s₀ (k + 2)) TrajectoryPrefix.currentState,
        hdist_2 k, sum_bind_toReal_mul, Fintype.sum_bool]
      simp_rw [sum_map_toReal_mul, Fintype.sum_bool]
      have rTT : rState s₂TT = 1 := by simp [rState, s₂TT]
      have rTF : rState s₂TF = 0 := by
        have h32 : (3 : Fin 4) ≠ 2 := by decide
        simp [rState, s₂TF, h32]
      have rFT : rState s₂FT = 0 := by
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        simp [rState, s₂FT, h23]
      have rFF : rState s₂FF = 1 := by simp [rState, s₂FF]
      simp only [↓reduceIte, Bool.false_eq_true, rTT, rTF, rFT, rFF, mul_one, mul_zero,
        add_zero, zero_add]
      have hp1 : (q₁ true).toReal + (q₁ false).toReal = 1 := by
        simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one q₁
      have hq_nn : 0 ≤ (q₁ true).toReal := ENNReal.toReal_nonneg
      have hqF_nn : 0 ≤ (q₁ false).toReal := ENNReal.toReal_nonneg
      rw [boolPMF35_true_toReal, boolPMF35_false_toReal]
      linarith
    have hsum := M.summable_discounted_stepReward π s₀
    have htail : (∑' t : ℕ, M.γ ^ t * M.expectedStepReward π s₀ t) =
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * M.expectedStepReward π s₀ (k + 2) := by
      rw [hsum.tsum_eq_zero_add, hexp_0, mul_zero, zero_add]
      have hsum1 : Summable fun t : ℕ ↦ M.γ ^ (t + 1) * M.expectedStepReward π s₀ (t + 1) :=
        hsum.comp_injective Nat.succ_injective
      rw [hsum1.tsum_eq_zero_add]
      simp only [zero_add, pow_one, hexp_1, mul_zero, hγ]
    rw [M.nonMarkovValue_def, htail]
    have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * (3 / 5)) (3 / 10) := by
      have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h2 := h1.mul_left ((1 / 2 : ℝ) ^ 2 * (3 / 5))
      have h3 : (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ 2 * (3 / 5)) * (1 / 2) ^ k) =
          fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * (3 / 5) := funext fun k ↦ by
        rw [pow_add]; ring
      rw [h3] at h2
      convert h2 using 1; norm_num
    have hsum_k :
        Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * M.expectedStepReward π s₀ (k + 2) := by
      convert (hsum.comp_injective Nat.succ_injective).comp_injective Nat.succ_injective using 1
      funext k; simp only [Function.comp_apply, hγ]
    exact (Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hexp_ge2 k)
      (pow_nonneg (by norm_num) _)) hsum_k hgeom.summable).trans_eq hgeom.tsum_eq
  refine ⟨S, V_exec, s₀, le_rfl, by norm_num [S, limdpItem4, V_exec], hview, fun htend ↦ ?_⟩
  rw [Metric.tendsto_nhds] at htend
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 (htend (1 / 5) (by norm_num))
  obtain ⟨ξ₀, hξ₀⟩ := Filter.mem_atTop_sets.1 hA
  obtain ⟨η₀, hη₀⟩ := Filter.mem_atTop_sets.1 hB
  let ξ := max ξ₀ 0
  have hdist : dist (M.nonMarkovValue (S.simpleMemoryPolicy V_exec ξ η₀) s₀)
      (M.optJointValue s₀) < 1 / 5 :=
    hAB (Set.mk_mem_prod (hξ₀ ξ (le_max_left _ _)) (hη₀ η₀ le_rfl))
  have hle35 := hdecent_ub (S.simpleMemoryPolicy V_exec ξ η₀)
    (S.isGroupDecentralizedNonMarkov_simpleMemoryPolicy V_exec ξ η₀)
  rw [Real.dist_eq, abs_lt] at hdist
  linarith [hopt_lb, hle35, hdist.1]

end Item4Counterexample

end Papers.arxiv_2506_04215
