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

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Partition-Intersection Bounds and Stationary Policy Comparison for Standard LIMDPs

True-partition rollout independence (`cutoffTrajPMF_congr_truePart`), partition-intersection value
bounds (Lemma 6), subgroup coarsening bounds (Corollary 7), one-step visibility-refinement
coupling bounds, and infinite-horizon vs.
improper Cutoff stationary policy value bounds (Theorem 10) for
`arXiv:2506.04215v1` (Appendix F.1) under standard Lean axioms.

Formalization notes (`## Formalization Notes` Items 2–3): under blockwise `cutoffNextPartition`,
Lemma 6 and Corollary 7 use the ambient subgroup bound $\tilde r_m$; Theorem 10 gives
$\gamma^{c'} \tilde r / (1 - \gamma)$ when $c' \le H$ alongside the unconditional
$\gamma^{\min(c' + 1, H + 1)} \tilde r / (1 - \gamma)$ bound.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Finset

namespace Papers.arxiv_2506_04215
local notation:max s:max "°" => StandardLIMDP.toGeneralizedLIMDP s
local notation "gDP" => groupDistPartition
local notation "dP" => distPartition
local notation "sP" => splitPartition
local notation "iGDP" => iterGroupDistPartition
local notation "vB" => visBuffer
local notation "cNP" => cutoffNextPartition
local notation "rSt" => restrictState
local notation "rAct" => restrictAction
local notation "rGS" => restrictGroupState
local notation "rGA" => restrictGroupAction
local notation "cSV" => GeneralizedLIMDP.cutoffStepsVal
local notation "cSubV" => GeneralizedLIMDP.cutoffSubValue
local notation "cGV" => GeneralizedLIMDP.cutoffGroupValue
local notation "cMGV" => GeneralizedLIMDP.cutoffMismatchGroupValue
local notation "cJV" => GeneralizedLIMDP.cutoffJointValue
local notation "PCH" => ProperCutoffHorizon
local notation "GCH" => GeneralCutoffHorizon
local notation "FP" => Finpartition
local notation "JS" => JointState
local notation "GS" => GroupState
local notation "GA" => GroupAction
local notation "CPP" => GeneralizedLIMDP.IsConsistentPerformancePolicy

section Helpers
private lemma abs_sum_pmf_supp {α : Type*} [Fintype α] (ν : PMF α) (f : α → ℝ) {B : ℝ}
    (_ : 0 ≤ B) (hf : ∀ a ∈ ν.support, |f a| ≤ B) : |∑ a : α, (ν a).toReal * f a| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : α, |(ν a).toReal * f a|
      ≤ ∑ a : α, (ν a).toReal * B := sum_le_sum fun a _ ↦ by
        by_cases ha : a ∈ ν.support
        · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hf a ha) ENNReal.toReal_nonneg
        · simp [not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 ha)]
    _ = B := by rw [← sum_mul, PMF.sum_toReal_eq_one ν, one_mul]
private lemma abs_sum_pmf {α : Type*} [Fintype α] (ν : PMF α) (f : α → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B) : |∑ a : α, (ν a).toReal * f a| ≤ B :=
  abs_sum_pmf_supp ν f hB fun a _ ↦ hf a
private lemma stateDist_backward {N X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
    {p : Finset N} {calT : ℕ} {s : ℕ → GS X Y p} (hs : IsGroupLocalMovementTraj p calT s)
    {u t : ℕ} (hut : u ≤ t) (ht : t ≤ calT) (i j : p) :
    stateDist (s u i) (s u j) ≤ stateDist (s t i) (s t j) + 2 * ((t - u : ℕ) : ℝ) := by
  have hle (k : p) : stateDist (s u k) (s t k) ≤ (t - u : ℕ) := by
    simpa [Nat.add_sub_of_le hut] using
      stateDist_le_of_isGroupLocalMovementTraj hs (t := u) (δ := t - u) (by omega) k
  have h2 := stateDist_triangle (s t i) (s t j) (s u j); rw [stateDist_comm (s t j) (s u j)] at h2
  linarith [stateDist_triangle (s u i) (s t i) (s u j), hle i, hle j]
private lemma isGroupLocalMovementTraj_const {N X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
    (p : Finset N) (calT : ℕ) (s : GS X Y p) : IsGroupLocalMovementTraj p calT (fun _ ↦ s) :=
  isGroupLocalMovementTraj_iff.2 fun _ _ _ ↦ by rw [stateDist_self]; exact zero_le_one
private lemma isLocalMovementTraj_const_zero {N X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
    (s : JS X Y) : IsLocalMovementTraj 0 (fun _ ↦ s) :=
  isLocalMovementTraj_iff.2 fun _ ht ↦ (Nat.not_lt_zero _ ht).elim
private lemma mem_parts_of_mem_parts_restrict_closed {N : Type*} [DecidableEq N] {m g : Finset N}
    (hg : g ⊆ m) {Q : FP m} (hclosed : ∀ r ∈ Q.parts, r ⊆ g ∨ Disjoint r g) {q : Finset N}
    (hq : q ∈ (Q.restrict hg).parts) : q ∈ Q.parts := by
  rcases mem_image.1 (mem_erase.1 hq).2 with ⟨r, hr, hrg⟩
  rw [← hrg]; rcases hclosed r hr with h | hd
  · rwa [inter_eq_left.2 h]
  · exact ((mem_erase.1 hq).1 (hrg ▸ disjoint_iff_inter_eq_empty.1 hd)).elim
private lemma iterGroupDistPartition_cons {N : Type*} [DecidableEq N] {X : Type*}
    [PseudoMetricSpace X] {Y : N → Type*} (V : ℝ) {m : Finset N} (Q : FP m) (s : GS X Y m)
    (τ'_s : ℕ → GS X Y m) (u : ℕ) :
    iGDP V (cNP V Q (τ'_s 0)) τ'_s u = iGDP V Q (fun v ↦ Nat.casesOn v s τ'_s) (u + 1) := by
  induction u with
  | zero => rw [iterGroupDistPartition_zero, iterGroupDistPartition_succ, cutoffNextPartition_def]
            ext p; simp only [Finpartition.mem_bind, iterGroupDistPartition_zero]
  | succ u ih =>
    rw [iterGroupDistPartition_succ, iterGroupDistPartition_succ]; ext p
    simp only [Finpartition.mem_bind]
    exact ⟨fun ⟨q, hq, hp⟩ ↦ ⟨q, ih ▸ hq, hp⟩, fun ⟨q, hq, hp⟩ ↦ ⟨q, ih.symm ▸ hq, hp⟩⟩
private lemma iterGroupDistPartition_le_self {N : Type*} [DecidableEq N] {X : Type*}
    [PseudoMetricSpace X] {Y : N → Type*} (V : ℝ) {m : Finset N} (Q : FP m) (τ_s : ℕ → GS X Y m)
    (u : ℕ) : iGDP V Q τ_s u ≤ Q := by
  induction u with
  | zero => rw [iterGroupDistPartition_zero]
  | succ u ih => rw [iterGroupDistPartition_succ, ← cutoffNextPartition_def]
                 exact (cutoffNextPartition_le_self V _ _).trans ih
private lemma mem_partEdges_inf {N : Type*} [DecidableEq N] {m : Finset N} {P Q : FP m} {e : N × N}
    (hP : e ∈ partEdges P) (hQ : e ∈ partEdges Q) : e ∈ partEdges (P ⊓ Q) := by
  obtain ⟨p, hp, h1, k1⟩ := mem_partEdges_iff.1 hP; obtain ⟨q, hq, h2, k2⟩ := mem_partEdges_iff.1 hQ
  refine mem_partEdges_iff.2 ⟨p ∩ q, ?_, mem_inter.2 ⟨h1, h2⟩, mem_inter.2 ⟨k1, k2⟩⟩
  rw [Finpartition.parts_inf, bot_eq_empty, mem_erase, mem_image]
  exact ⟨nonempty_iff_ne_empty.1 ⟨e.1, mem_inter.2 ⟨h1, h2⟩⟩, (p, q), mem_product.2 ⟨hp, hq⟩, rfl⟩
end Helpers

namespace StandardLIMDP
section TrajAndCoupling
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}
/-- In a `StandardLIMDP`, the Cutoff rollout distribution `cutoffTrajPMF` is independent of the
true partition `P` (`appendix.tex:578-581`). -/
theorem cutoffTrajPMF_congr_truePart [Finite X] [∀ i, Finite (Y i)] (S : StandardLIMDP N X Y A)
    (V : ℝ) {m : Finset N} (μ : GCH m X Y A) (h k : ℕ) (s : GS X Y m) (P₁ P₂ P' : FP m) :
    S°.cutoffTrajPMF V μ h k s P₁ P' = S°.cutoffTrajPMF V μ h k s P₂ P' := by
  induction k generalizing h s P₁ P₂ P' with
  | zero => simp only [GeneralizedLIMDP.cutoffTrajPMF_zero]
  | succ k ih =>
    simp only [GeneralizedLIMDP.cutoffTrajPMF_succ, S.cutoffStateTransition_eq_subgroupTransition]
    congr 1; funext a; congr 1; funext s'; exact congrArg (PMF.map _) (ih (h + 1) s' _ _ _)
private def pairRewAt (S : StandardLIMDP N X Y A) {m : Finset N} (s : GS X Y m) (a : GA A m)
    (i j : N) : ℝ :=
  if hi : i ∈ m then if hj : j ∈ m then
    S.pairReward i j (s ⟨i, hi⟩) (a ⟨i, hi⟩) (s ⟨j, hj⟩) (a ⟨j, hj⟩) else 0 else 0
private lemma cutoffReward_eq_sum_partEdges (S : StandardLIMDP N X Y A) {m : Finset N}
    (s : GS X Y m) (Q : FP m) (a : GA A m) :
    S°.cutoffReward s Q a = ∑ e ∈ partEdges Q, S.pairRewAt s a e.1 e.2 := by
  rw [sum_partEdges, GeneralizedLIMDP.cutoffReward_eq_sum_parts, ← sum_attach (s := Q.parts)]
  refine sum_congr rfl fun q _ ↦ ?_; rw [S.subgroupReward_eq_sum_pairs, ← sum_coe_sort q.1]
  refine sum_congr rfl fun i _ ↦ ?_; rw [← sum_coe_sort q.1]
  exact sum_congr rfl fun j _ ↦ by simp [pairRewAt, Q.subset q.2 i.2, Q.subset q.2 j.2]
private lemma abs_cutoffReward_sub_le [Fintype X] [Nonempty X] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (Y i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (S : StandardLIMDP N X Y A)
    {m : Finset N} (s : GS X Y m) {Q₁ Q₂ : FP m} (hQ : Q₂ ≤ Q₁) (a : GA A m) :
    |S°.cutoffReward s Q₁ a - S°.cutoffReward s Q₂ a| ≤ S°.tildeRSub m := by
  rw [S.cutoffReward_eq_sum_partEdges s Q₁ a, S.cutoffReward_eq_sum_partEdges s Q₂ a,
    ← sum_sdiff_eq_sub (partEdges_mono hQ)]
  refine (abs_sum_le_sum_abs _ _).trans (((sum_le_sum fun e _ ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_)
      fun e _ _ ↦ S°.pairRewardMax_nonneg e.1 e.2)).trans_eq
    (by rw [sum_product, ← GeneralizedLIMDP.tildeRSub_def]))
  · dsimp [pairRewAt]; split_ifs
    · simpa only [S.toGeneralizedLIMDP_pairReward] using S°.abs_pairReward_le _ _ _ _ _ _
    all_goals simp [S°.pairRewardMax_nonneg]
  · obtain ⟨q, hq, h1, h2⟩ := mem_partEdges_iff.1 (mem_sdiff.1 he).1
    exact mem_product.2 ⟨Q₁.subset hq h1, Q₁.subset hq h2⟩
private def CoupledStd (S : StandardLIMDP N X Y A) (V_comp : ℝ) (r : ℕ) {m : Finset N}
    (s : GS X Y m) (Q₁ Q₂ : FP m) : Prop :=
  Q₂ ≤ Q₁ ∧ ∀ (u : ℕ) (τ_s : ℕ → GS X Y m), τ_s 0 = s → IsGroupLocalMovementTraj m r τ_s → u < r →
    ∀ ⦃i j : N⦄ (hi : i ∈ m) (hj : j ∈ m), (i, j) ∈ partEdges (iGDP V_comp Q₁ τ_s u) →
      stateDist (τ_s u ⟨i, hi⟩) (τ_s u ⟨j, hj⟩) ≤ S.R → (i, j) ∈ partEdges (iGDP V_comp Q₂ τ_s u)
private lemma CoupledStd.step {S : StandardLIMDP N X Y A} {V_comp : ℝ} {r : ℕ} {m : Finset N}
    {s s' : GS X Y m} {Q₁ Q₂ : FP m} (hc : CoupledStd S V_comp (r + 1) s Q₁ Q₂)
    (hs' : ∀ i : m, stateDist (s i) (s' i) ≤ 1) :
    CoupledStd S V_comp r s' (cNP V_comp Q₁ s') (cNP V_comp Q₂ s') := by
  refine ⟨cutoffNextPartition_mono_part V_comp hc.1 s', fun u τ'_s h0 hmov hu i j hi hj he hd ↦ ?_⟩
  let τ_s : ℕ → GS X Y m := fun v ↦ Nat.casesOn v s τ'_s
  have hmov_cons : IsGroupLocalMovementTraj m (r + 1) τ_s := isGroupLocalMovementTraj_iff.2
    fun v _ l ↦ match v with
      | 0 => by simpa [τ_s, h0] using hs' l
      | v + 1 => isGroupLocalMovementTraj_iff.1 hmov v (by omega) l
  have h1 := iterGroupDistPartition_cons V_comp Q₁ s τ'_s u; rw [h0] at h1
  have h2 := iterGroupDistPartition_cons V_comp Q₂ s τ'_s u; rw [h0] at h2
  rw [h1] at he; rw [h2]; exact hc.2 (u + 1) τ_s rfl hmov_cons (by omega) hi hj he hd
private lemma coupledStd_of_init {S : StandardLIMDP N X Y A} {V_comp : ℝ} {r : ℕ} {m : Finset N}
    {s : GS X Y m} {Q₁ Q₂ : FP m} (hQ : Q₂ ≤ Q₁)
    (hinit : ∀ (u : ℕ) (τ_s : ℕ → GS X Y m), τ_s 0 = s → IsGroupLocalMovementTraj m r τ_s → u < r →
      ∀ ⦃i j : N⦄ (hi : i ∈ m) (hj : j ∈ m), (i, j) ∈ partEdges Q₁ →
        stateDist (τ_s u ⟨i, hi⟩) (τ_s u ⟨j, hj⟩) ≤ S.R → (i, j) ∈ partEdges Q₂ ∧
          ∀ v, v + 1 ≤ u → stateDist (τ_s (v + 1) ⟨i, hi⟩) (τ_s (v + 1) ⟨j, hj⟩) ≤ V_comp) :
    CoupledStd S V_comp r s Q₁ Q₂ := by
  refine ⟨hQ, fun u τ_s h0 hmov hu i j hi hj he hd ↦ ?_⟩
  obtain ⟨heQ₂, hstepV⟩ := hinit u τ_s h0 hmov hu hi hj
    (partEdges_mono (iterGroupDistPartition_le_self V_comp Q₁ τ_s u) he) hd
  suffices ∀ v ≤ u, (i, j) ∈ partEdges (iGDP V_comp Q₂ τ_s v) from this u le_rfl
  intro v hvu; induction v with
  | zero => rwa [iterGroupDistPartition_zero]
  | succ v ih =>
    obtain ⟨r₂, hr₂, hir₂, hjr₂⟩ := mem_partEdges_iff.1 (ih (Nat.le_of_succ_le hvu))
    obtain ⟨w, hw, hiw⟩ := (gDP V_comp r₂
      (rGS ((iGDP V_comp Q₂ τ_s v).subset hr₂) (τ_s (v + 1)))).exists_mem hir₂
    rw [iterGroupDistPartition_succ]; exact mem_partEdges_iff.2 ⟨w,
      Finpartition.mem_bind.2 ⟨r₂, hr₂, hw⟩, hiw,
      same_part_of_stateDist_le hw hiw hjr₂ (by simpa using hstepV v hvu)⟩
private lemma coupledStd_inf {S : StandardLIMDP N X Y A} {V_exec V_comp : ℝ} (hRV : S.R ≤ V_exec)
    (hV : V_exec ≤ V_comp) {m : Finset N} {calT : ℕ} {s_traj : ℕ → GS X Y m}
    (hs : IsGroupLocalMovementTraj m calT s_traj) {T δ : ℕ} (hT : T ≤ calT) (hδT : δ ≤ T)
    (hδ : δ ≤ vB V_exec S.R) (P : FP m) {P' : FP m} (hP' : gDP V_exec m (s_traj (T - δ)) ≤ P') :
    CoupledStd S V_comp (vB V_exec S.R + 1 - δ) (s_traj T) P (P ⊓ P') := by
  refine coupledStd_of_init inf_le_left fun u τ_s h0 hmov hu i j him hjm heP hd_u ↦ ?_
  have hbuf := add_two_mul_le_of_le_visBuffer hRV (by omega : δ + u ≤ vB V_exec S.R)
  have hd_past : stateDist (s_traj (T - δ) ⟨i, him⟩) (s_traj (T - δ) ⟨j, hjm⟩) ≤ V_exec := by
    let sp := fun v ↦ if v ≤ δ then s_traj (T - δ + v) else τ_s (v - δ)
    have hsp := (hs.shift (t₀ := T - δ) (d := δ) (by omega)).splice le_rfl hmov
      (by rw [Nat.sub_add_cancel hδT]; exact h0)
    have hbw := stateDist_backward hsp (Nat.zero_le (δ + u)) (by omega) ⟨i, him⟩ ⟨j, hjm⟩
    have hlast : sp (δ + u) = τ_s u := by
      dsimp only [sp]; by_cases hu0 : u = 0
      · subst hu0; simp [Nat.sub_add_cancel hδT, h0]
      · simp [show ¬ δ + u ≤ δ by omega]
    change stateDist (sp 0 _) (sp 0 _) ≤ stateDist (sp (δ + u) _) (sp (δ + u) _) + _ at hbw
    rw [hlast] at hbw; simp only [sp, zero_le, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at hbw
    linarith
  obtain ⟨g₀, hg₀, hig₀⟩ := (gDP V_exec m (s_traj (T - δ))).exists_mem him
  obtain ⟨p', hp', hg₀p'⟩ := hP' hg₀
  refine ⟨mem_partEdges_inf heP (mem_partEdges_iff.2
    ⟨p', hp', hg₀p' hig₀, hg₀p' (same_part_of_stateDist_le hg₀ hig₀ hjm hd_past)⟩), fun v hvu ↦ ?_⟩
  have hbw := stateDist_backward hmov hvu (by omega) ⟨i, him⟩ ⟨j, hjm⟩
  have hle : ((u - (v + 1) : ℕ) : ℝ) ≤ ((δ + u : ℕ) : ℝ) := Nat.cast_le.2 (by omega); linarith
private lemma coupledStd_cutoffNext_oneStep {S : StandardLIMDP N X Y A} {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) {m : Finset N} {s₀ s₁ : GS X Y m}
    (hs₀₁ : ∀ i : m, stateDist (s₀ i) (s₁ i) ≤ 1) {P_prev Q₁ : FP m}
    (hprev : gDP V_exec m s₀ ≤ P_prev) :
    CoupledStd S V_comp (vB V_exec S.R) s₁ Q₁ (Q₁ ⊓ cNP V_comp P_prev s₁) := by
  refine coupledStd_of_init inf_le_left fun u τ_s h0 hmov hu i j him hjm heQ₁ hd_u ↦ ?_
  have hbuf := add_two_mul_le_of_le_visBuffer hRV (by omega : 1 + u ≤ vB V_exec S.R)
  have hcast : ((1 + u : ℕ) : ℝ) = 1 + (u : ℝ) := by push_cast; ring
  have hd_s₁ : stateDist (s₁ ⟨i, him⟩) (s₁ ⟨j, hjm⟩) ≤ S.R + 2 * (u : ℝ) := by
    have hbw := stateDist_backward hmov (Nat.zero_le u) (by omega) ⟨i, him⟩ ⟨j, hjm⟩
    rw [h0, Nat.sub_zero] at hbw; linarith
  have hd_s₀ : stateDist (s₀ ⟨i, him⟩) (s₀ ⟨j, hjm⟩) ≤ V_exec := by
    have h2 := stateDist_triangle (s₁ ⟨i, him⟩) (s₁ ⟨j, hjm⟩) (s₀ ⟨j, hjm⟩)
    rw [stateDist_comm (s₁ ⟨j, hjm⟩) (s₀ ⟨j, hjm⟩)] at h2
    linarith [stateDist_triangle (s₀ ⟨i, him⟩) (s₁ ⟨i, him⟩) (s₀ ⟨j, hjm⟩),
      hs₀₁ ⟨i, him⟩, hs₀₁ ⟨j, hjm⟩]
  obtain ⟨g₀, hg₀, hig₀⟩ := (gDP V_exec m s₀).exists_mem him
  obtain ⟨q₀, hq₀, hg₀q₀⟩ := hprev hg₀
  obtain ⟨q', hq', hiq'⟩ := (gDP V_comp q₀ (rGS (P_prev.subset hq₀) s₁)).exists_mem (hg₀q₀ hig₀)
  have hjq' : j ∈ q' := same_part_of_stateDist_le hq' hiq'
    (hg₀q₀ (same_part_of_stateDist_le hg₀ hig₀ hjm hd_s₀))
    (by simpa using (by linarith : stateDist (s₁ ⟨i, him⟩) (s₁ ⟨j, hjm⟩) ≤ V_comp))
  rw [cutoffNextPartition_def]
  refine ⟨mem_partEdges_inf heQ₁ (mem_partEdges_iff.2
    ⟨q', Finpartition.mem_bind.2 ⟨q₀, hq₀, hq'⟩, hiq', hjq'⟩), fun v hvu ↦ ?_⟩
  have hbw := stateDist_backward hmov hvu (by omega) ⟨i, him⟩ ⟨j, hjm⟩
  have hle : ((u - (v + 1) : ℕ) : ℝ) ≤ ((1 + u : ℕ) : ℝ) := Nat.cast_le.2 (by omega); linarith
end TrajAndCoupling

/-! ### Lemma 6 and Corollary 7 -/
section Lemma6AndCorollary7
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  [Nonempty X] {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
omit [Nonempty X] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (A i)] in
/-- Subgroup `cutoffStepsVal` decomposes additively across a coarser partition on `g ⊆ m`. -/
theorem cutoffStepsVal_eq_sum_restrict_closed (S : StandardLIMDP N X Y A) (V : ℝ)
    {m g : Finset N} (μ : GCH m X Y A) (hg : g ⊆ m) (h k : ℕ) (s : GS X Y m) {Q R : FP m}
    (hRQ : R ≤ Q) (P' : FP m) :
    cSV S° V μ hg h k s R P' = ∑ q ∈ (Q.restrict hg).parts.attach,
      cSV S° V μ (((Q.restrict hg).subset q.2).trans hg) h k s R P' := by
  induction k generalizing h s R P' with
  | zero => simp
  | succ k ih =>
    have hR_le : R.restrict hg ≤ Q.restrict hg := fun r hr ↦ by
      rw [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image] at hr
      rcases hr with ⟨hr_ne, r', hr', rfl⟩; obtain ⟨q', hq', hr'q'⟩ := hRQ hr'
      exact ⟨q' ∩ g, mem_erase.2 ⟨nonempty_iff_ne_empty.1 ((nonempty_iff_ne_empty.2 hr_ne).mono
        (inter_subset_inter_right hr'q')), mem_image.2 ⟨q', hq', rfl⟩⟩,
        inter_subset_inter_right hr'q'⟩
    simp_rw [GeneralizedLIMDP.cutoffStepsVal_succ]; rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_; rw [← mul_sum]; congr 1
    let f (p : Finset N) : ℝ :=
      if hp : p ⊆ m then S°.subgroupReward p (rGS hp s) (rGA hp a) else 0
    have hrew : S°.cutoffSubReward hg s R a = ∑ q ∈ (Q.restrict hg).parts.attach,
        S°.cutoffSubReward (((Q.restrict hg).subset q.2).trans hg) s R a := by
      have hL : S°.cutoffSubReward hg s R a = ∑ p ∈ (R.restrict hg).parts, f p := by
        rw [S°.cutoffSubReward_def, ← sum_attach (R.restrict hg).parts f]
        exact sum_congr rfl fun p _ ↦ by simp [f, ((R.restrict hg).subset p.2).trans hg]
      rw [hL, sum_parts_eq_sum_restrict hR_le f]; refine sum_congr rfl fun q _ ↦ ?_
      have hrest_eq : (R.restrict hg).restrict ((Q.restrict hg).subset q.2) =
          R.restrict (((Q.restrict hg).subset q.2).trans hg) := by
        ext p; simp only [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image]
        exact ⟨fun ⟨hp, _, ⟨_, r, hr, h₁⟩, h₂⟩ ↦ ⟨hp, r, hr,
            by rw [← h₂, ← h₁, inter_assoc, inter_eq_right.2 ((Q.restrict hg).subset q.2)]⟩,
          fun ⟨hp, r, hr, h⟩ ↦ ⟨hp, r ∩ g, ⟨nonempty_iff_ne_empty.1 ((nonempty_iff_ne_empty.2
            hp).mono (h ▸ inter_subset_inter le_rfl ((Q.restrict hg).subset q.2))), r, hr, rfl⟩,
            by rw [← h, inter_assoc, inter_eq_right.2 ((Q.restrict hg).subset q.2)]⟩⟩
      let hqm : q.1 ⊆ m := ((Q.restrict hg).subset q.2).trans hg
      rw [hrest_eq, S°.cutoffSubReward_def, ← sum_attach (R.restrict hqm).parts f]
      exact sum_congr rfl fun p _ ↦ by simp [f, ((R.restrict hqm).subset p.2).trans hqm]
    rw [hrew, sum_add_distrib, ← mul_sum]; congr 2; rw [sum_comm]
    refine sum_congr rfl fun s' _ ↦ ?_; rw [← mul_sum]; congr 1
    exact ih (h + 1) s' ((cutoffNextPartition_le_self V R s').trans hRQ) _
omit [Nonempty X] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (A i)] in
private lemma cutoffSubValue_sum_parts_le_of_proper (S : StandardLIMDP N X Y A) {V : ℝ}
    {H h : ℕ} {π : PCH N X Y A} {m : Finset N} (s : GS X Y m) (Q R : FP m)
    (hle : ∀ q (hq : q ∈ Q.parts),
      cMGV S° V π H h (Q.subset hq) s Q R ≤ cGV S° V π H h (Q.subset hq) s Q) :
    cMGV S° V π H h (Subset.refl m) s Q R ≤ cGV S° V π H h (Subset.refl m) s Q := by
  simp only [S°.cutoffMismatchGroupValue_def, S°.cutoffGroupValue_def, S°.cutoffSubValue_def]
  split_ifs with hh
  · rw [S°.cutoffStepsVal_eq_sum_coarse V (π.toGeneral m) h (H + 1 - h) s le_rfl R,
      S°.cutoffStepsVal_eq_sum_coarse V (π.toGeneral m) h (H + 1 - h) s le_rfl Q]
    refine sum_le_sum fun q _ ↦ ?_; have hq := hle q.1 q.2
    simp only [S°.cutoffMismatchGroupValue_def, S°.cutoffGroupValue_def, S°.cutoffSubValue_def,
      hh, ↓reduceIte] at hq; exact hq
  · exact le_rfl
private lemma abs_cutoffStepsVal_sub_le_tildeRSub (S : StandardLIMDP N X Y A) (V_comp : ℝ)
    {m : Finset N} (μ : GCH m X Y A) (h k : ℕ) (s : GS X Y m) {Q₁ Q₂ : FP m} (hQ : Q₂ ≤ Q₁)
    (P_pol : FP m) :
    |cSV S° V_comp μ (Subset.refl m) h k s Q₁ P_pol -
        cSV S° V_comp μ (Subset.refl m) h k s Q₂ P_pol| ≤ S°.tildeRSub m / (1 - S.γ) := by
  have h1m : 0 < 1 - S.γ := sub_pos.2 S.γ_lt_one
  induction k generalizing h s Q₁ Q₂ P_pol with
  | zero => simp [div_nonneg (S°.tildeRSub_nonneg m) h1m.le]
  | succ k ih =>
    rw [S°.cutoffStepsVal_succ, S°.cutoffStepsVal_succ, ← sum_sub_distrib]; simp_rw [← mul_sub]
    refine abs_sum_pmf (μ h s P_pol) _ (div_nonneg (S°.tildeRSub_nonneg m) h1m.le) fun a ↦ ?_
    simp_rw [S.cutoffStateTransition_eq_subgroupTransition]
    rw [add_sub_add_comm, ← mul_sub, ← sum_sub_distrib]; simp_rw [← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [← S°.cutoffReward_def, ← S°.cutoffReward_def, S.toGeneralizedLIMDP_γ, abs_mul,
      abs_of_nonneg S.γ_nonneg]
    have hcont := abs_sum_pmf (S°.subgroupTransition m s a) _
      (div_nonneg (S°.tildeRSub_nonneg m) h1m.le) fun s' ↦
        ih (h + 1) s' (cutoffNextPartition_mono_part V_comp hQ s') (cNP V_comp P_pol s')
    linarith [S.abs_cutoffReward_sub_le s hQ a, mul_le_mul_of_nonneg_left hcont S.γ_nonneg,
      show S°.tildeRSub m + S.γ * (S°.tildeRSub m / (1 - S.γ)) = S°.tildeRSub m / (1 - S.γ) by
        field_simp [h1m.ne']; ring]
private lemma abs_cutoffStepsVal_sub_le_of_coupled (S : StandardLIMDP N X Y A) (V_comp : ℝ)
    {m : Finset N} (μ : GCH m X Y A) (h k r : ℕ) (s : GS X Y m) {Q₁ Q₂ : FP m} (P_pol : FP m)
    (hc : CoupledStd S V_comp r s Q₁ Q₂) :
    |cSV S° V_comp μ (Subset.refl m) h k s Q₁ P_pol -
        cSV S° V_comp μ (Subset.refl m) h k s Q₂ P_pol| ≤
      S.γ ^ r / (1 - S.γ) * S°.tildeRSub m := by
  have h1m : 0 < 1 - S.γ := sub_pos.2 S.γ_lt_one
  induction r generalizing h k s Q₁ Q₂ P_pol with
  | zero => rw [pow_zero, one_div_mul_eq_div]
            exact S.abs_cutoffStepsVal_sub_le_tildeRSub V_comp μ h k s hc.1 P_pol
  | succ r ih =>
    have hBnn : 0 ≤ S.γ ^ (r + 1) / (1 - S.γ) * S°.tildeRSub m :=
      mul_nonneg (div_nonneg (pow_nonneg S.γ_nonneg _) h1m.le) (S°.tildeRSub_nonneg m)
    cases k with
    | zero => simp [hBnn]
    | succ k =>
      have hR0 := hc.2 0 (fun _ ↦ s) rfl (isGroupLocalMovementTraj_const m (r + 1) s)
        (Nat.zero_lt_succ r)
      simp only [iterGroupDistPartition_zero] at hR0
      rw [S°.cutoffStepsVal_succ, S°.cutoffStepsVal_succ, ← sum_sub_distrib]; simp_rw [← mul_sub]
      refine abs_sum_pmf (μ h s P_pol) _ hBnn fun a ↦ ?_
      have hrew : S°.cutoffSubReward (Subset.refl m) s Q₁ a =
          S°.cutoffSubReward (Subset.refl m) s Q₂ a := by
        rw [← S°.cutoffReward_def, ← S°.cutoffReward_def, S.cutoffReward_eq_sum_partEdges s Q₁ a,
          S.cutoffReward_eq_sum_partEdges s Q₂ a, ← sub_eq_zero,
          ← sum_sdiff_eq_sub (partEdges_mono hc.1)]
        refine sum_eq_zero fun e he ↦ ?_; rcases mem_sdiff.1 he with ⟨he₁, he₂⟩
        obtain ⟨q, hq, h1, h2⟩ := mem_partEdges_iff.1 he₁
        have hi : e.1 ∈ m := Q₁.subset hq h1; have hj : e.2 ∈ m := Q₁.subset hq h2
        by_contra hne; exact he₂ (hR0 hi hj he₁ (le_of_not_gt fun hgt ↦ by
          simp [pairRewAt, hi, hj, S.reward_local e.1 e.2 _ _ _ _ hgt] at hne))
      rw [hrew, S.cutoffStateTransition_eq_subgroupTransition,
        S.cutoffStateTransition_eq_subgroupTransition, add_sub_add_left_eq_sub, ← mul_sub,
        ← sum_sub_distrib, S.toGeneralizedLIMDP_γ, abs_mul, abs_of_nonneg S.γ_nonneg]
      simp_rw [← mul_sub]
      have hcont := abs_sum_pmf_supp (S°.subgroupTransition m s a) _
        (mul_nonneg (div_nonneg (pow_nonneg S.γ_nonneg r) h1m.le) (S°.tildeRSub_nonneg m))
        fun s' hs' ↦ ih (h + 1) k s' (cNP V_comp P_pol s') (hc.step fun i ↦ le_of_not_gt fun hgt ↦
          (PMF.mem_support_iff _ _).1 hs' (S°.subgroupTransition_eq_zero_of_lt_stateDist hgt))
      refine (mul_le_mul_of_nonneg_left hcont S.γ_nonneg).trans_eq ?_; rw [pow_succ']; ring
private lemma abs_cutoffSubValue_sub_le_of_coupled (S : StandardLIMDP N X Y A) (V_comp : ℝ)
    {m : Finset N} (π : PCH N X Y A) (H h r : ℕ) (s : GS X Y m) {Q₁ Q₂ : FP m} (P_pol : FP m)
    (hc : CoupledStd S V_comp r s Q₁ Q₂) :
    |cSubV S° V_comp (π.toGeneral m) (Subset.refl m) h H s Q₁ P_pol -
        cSubV S° V_comp (π.toGeneral m) (Subset.refl m) h H s Q₂ P_pol| ≤
      S.γ ^ r / (1 - S.γ) * S°.tildeRSub m := by
  rw [S°.cutoffSubValue_def, S°.cutoffSubValue_def]; split_ifs
  · exact S.abs_cutoffStepsVal_sub_le_of_coupled V_comp (π.toGeneral m) h (H + 1 - h) r s P_pol hc
  · simp [mul_nonneg (div_nonneg (pow_nonneg S.γ_nonneg r) (sub_pos.2 S.γ_lt_one).le)
      (S°.tildeRSub_nonneg m)]
private lemma abs_cutoffValue_sub_of_coupled (S : StandardLIMDP N X Y A) {V_comp : ℝ} {H : ℕ}
    {π : PCH N X Y A} (hcons : CPP S° V_comp H π) {m : Finset N} (s : GS X Y m) {Q₁ Q₂ : FP m}
    (hQ₁ : Q₁ ≤ gDP V_comp m s) (r : ℕ) {h : ℕ} (hh : h ∈ ({0, 1} : Set ℕ))
    (hc : CoupledStd S V_comp r s Q₁ Q₂) :
    |S°.cutoffValue V_comp π H h s Q₂ - S°.cutoffValue V_comp π H h s Q₁| ≤
      S.γ ^ r / (1 - S.γ) * S°.tildeRSub m := by
  have hBA := (abs_le.1 (S.abs_cutoffSubValue_sub_le_of_coupled V_comp π H h r s Q₁ hc)).2
  have hCD := (abs_le.1 (S.abs_cutoffSubValue_sub_le_of_coupled V_comp π H h r s Q₂ hc)).1
  rw [← S°.cutoffValue_def, ← S°.cutoffMismatchGroupValue_def] at hBA
  rw [← S°.cutoffMismatchGroupValue_def, ← S°.cutoffValue_def] at hCD
  obtain ⟨_, hprops⟩ := S°.isConsistentPerformancePolicy_iff.1 hcons
  obtain ⟨hdec, hcon, _, _⟩ := hprops m s Q₁ Q₂ hQ₁ hc.1
  have hBC := S.cutoffSubValue_sum_parts_le_of_proper s Q₂ Q₁ (hcon h hh)
  have hDA := S.cutoffSubValue_sum_parts_le_of_proper s Q₁ Q₂ (hdec h hh)
  rw [S°.cutoffGroupValue_def, ← S°.cutoffValue_def] at hBC hDA
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
private lemma coupled_to_visBuffer_bound (S : StandardLIMDP N X Y A) {m : Finset N} {a b : ℝ}
    (c δ h : ℕ) (hab : |a - b| ≤ S.γ ^ (c + 1 - δ) / (1 - S.γ) * S°.tildeRSub m) :
    |a - b| ≤ S.γ ^ (c + 1 - δ - h) / (1 - S.γ) * S°.tildeRSub m :=
  hab.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one S.γ_nonneg S.γ_lt_one.le (Nat.sub_le (c + 1 - δ) h))
    (sub_pos.2 S.γ_lt_one).le) (S°.tildeRSub_nonneg m))
private lemma abs_cutoffSubValue_inf_sub_le (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) (H h : ℕ) (π : PCH N X Y A) {m : Finset N}
    {calT : ℕ} {s_traj : ℕ → GS X Y m} (hs : IsGroupLocalMovementTraj m calT s_traj) {T δ : ℕ}
    (hT : T ≤ calT) (hδT : δ ≤ T) (hδc : δ ≤ vB V_exec S.R) (P : FP m) {P' : FP m}
    (hP' : gDP V_exec m (s_traj (T - δ)) ≤ P') (P_pol : FP m) :
    |cSubV S° V_comp (π.toGeneral m) (Subset.refl m) h H (s_traj T) P P_pol -
        cSubV S° V_comp (π.toGeneral m) (Subset.refl m) h H (s_traj T) (P ⊓ P') P_pol| ≤
      S.γ ^ (vB V_exec S.R + 1 - δ - h) / (1 - S.γ) * S°.tildeRSub m :=
  S.coupled_to_visBuffer_bound _ δ h (S.abs_cutoffSubValue_sub_le_of_coupled V_comp π H h _
    (s_traj T) P_pol (coupledStd_inf hRV hV hs hT hδT hδc P hP'))
/-- Lemma 6 (`\label{z_intersect}`, `appendix.tex:568`): partition-intersection value closeness
$|V^{\pi_{\mathrm{comp}}}_h(s(T), \mathcal P \cap \mathcal P') - V^{\pi_{\mathrm{comp}}}_h(s(T),
\mathcal P)| \le \gamma^{c - \delta - h + 1} \tilde r_m / (1 - \gamma)$ in a `StandardLIMDP`. -/
theorem abs_cutoffValue_inf_sub_le (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) {H : ℕ} {π : PCH N X Y A}
    (hcons : CPP S° V_comp H π) {m : Finset N} {calT : ℕ} {s_traj : ℕ → GS X Y m}
    (hs : IsGroupLocalMovementTraj m calT s_traj) {T δ : ℕ} (hT : T ≤ calT) (hδT : δ ≤ T)
    (hδc : δ ≤ vB V_exec S.R) {P P' : FP m} (hP : P ≤ gDP V_comp m (s_traj T))
    (hP' : gDP V_exec m (s_traj (T - δ)) ≤ P') {h : ℕ} (hh : h ∈ ({0, 1} : Set ℕ)) :
    |S°.cutoffValue V_comp π H h (s_traj T) (P ⊓ P') -
        S°.cutoffValue V_comp π H h (s_traj T) P| ≤
      S.γ ^ (vB V_exec S.R + 1 - δ - h) / (1 - S.γ) * S°.tildeRSub m :=
  S.coupled_to_visBuffer_bound _ δ h (S.abs_cutoffValue_sub_of_coupled hcons (s_traj T) hP _ hh
    (coupledStd_inf hRV hV hs hT hδT hδc P hP'))
/-- Lemma 6 (`\label{z_intersect}`, `appendix.tex:569`): mismatch partition-intersection bound. -/
theorem abs_cutoffMismatch_sub_cutoffValue_le (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) (H h : ℕ) (π : PCH N X Y A) {m : Finset N}
    {calT : ℕ} {s_traj : ℕ → GS X Y m} (hs : IsGroupLocalMovementTraj m calT s_traj) {T δ : ℕ}
    (hT : T ≤ calT) (hδT : δ ≤ T) (hδc : δ ≤ vB V_exec S.R) (P : FP m) {P' : FP m}
    (hP' : gDP V_exec m (s_traj (T - δ)) ≤ P') :
    |cMGV S° V_comp π H h (Subset.refl m) (s_traj T) (P ⊓ P') P -
        S°.cutoffValue V_comp π H h (s_traj T) P| ≤
      S.γ ^ (vB V_exec S.R + 1 - δ - h) / (1 - S.γ) * S°.tildeRSub m := by
  rw [S°.cutoffMismatchGroupValue_def, S°.cutoffValue_def, abs_sub_comm]
  exact S.abs_cutoffSubValue_inf_sub_le hRV hV H h π hs hT hδT hδc P hP' P
/-- Lemma 6 (`\label{z_intersect}`, `appendix.tex:570`): reverse mismatch intersection bound. -/
theorem abs_cutoffValue_inf_sub_cutoffMismatch_le (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) (H h : ℕ) (π : PCH N X Y A) {m : Finset N}
    {calT : ℕ} {s_traj : ℕ → GS X Y m} (hs : IsGroupLocalMovementTraj m calT s_traj) {T δ : ℕ}
    (hT : T ≤ calT) (hδT : δ ≤ T) (hδc : δ ≤ vB V_exec S.R) (P : FP m) {P' : FP m}
    (hP' : gDP V_exec m (s_traj (T - δ)) ≤ P') :
    |S°.cutoffValue V_comp π H h (s_traj T) (P ⊓ P') -
        cMGV S° V_comp π H h (Subset.refl m) (s_traj T) P (P ⊓ P')| ≤
      S.γ ^ (vB V_exec S.R + 1 - δ - h) / (1 - S.γ) * S°.tildeRSub m := by
  rw [S°.cutoffValue_def, S°.cutoffMismatchGroupValue_def, abs_sub_comm]
  exact S.abs_cutoffSubValue_inf_sub_le hRV hV H h π hs hT hδT hδc P hP' (P ⊓ P')
/-- Joint-agent specialization of Lemma 6 (`appendix.tex:568`) on `Finset.univ`. -/
theorem abs_cutoffJointValue_inf_sub_le (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) {H : ℕ} {π : PCH N X Y A}
    (hcons : CPP S° V_comp H π) {calT : ℕ} {s_traj : ℕ → JS X Y}
    (hs : IsLocalMovementTraj calT s_traj) {T δ : ℕ} (hT : T ≤ calT) (hδT : δ ≤ T)
    (hδc : δ ≤ vB V_exec S.R) {P P' : FP (univ : Finset N)}
    (hP : P ≤ dP V_comp (s_traj T)) (hP' : dP V_exec (s_traj (T - δ)) ≤ P') {h : ℕ}
    (hh : h ∈ ({0, 1} : Set ℕ)) :
    |cJV S° V_comp π H h (s_traj T) (P ⊓ P') - cJV S° V_comp π H h (s_traj T) P| ≤
      S.γ ^ (vB V_exec S.R + 1 - δ - h) / (1 - S.γ) * S°.tildeR := by
  rw [GeneralizedLIMDP.cutoffJointValue_def, GeneralizedLIMDP.cutoffJointValue_def,
    ← S°.tildeRSub_univ]; rw [distPartition_def] at hP hP'
  exact S.abs_cutoffValue_inf_sub_le hRV hV hcons (hs.restrict univ) hT hδT hδc hP hP' hh
omit [Nonempty X] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (A i)] in
private lemma cutoffGroupValue_sub_mismatch_nonneg_of_closed (S : StandardLIMDP N X Y A)
    {V_comp : ℝ} {H : ℕ} {π : PCH N X Y A} (hcons : CPP S° V_comp H π) {m g : Finset N} (hg : g ⊆ m)
    (s : GS X Y m) {P Q : FP m} (hP : P ≤ gDP V_comp m s) (hQP : Q ≤ P) (hQsplit : Q ≤ sP hg)
    {h : ℕ} (hh : h ∈ ({0, 1} : Set ℕ)) :
    0 ≤ cGV S° V_comp π H h hg s Q - cMGV S° V_comp π H h hg s Q P := by
  obtain ⟨_, hprops⟩ := S°.isConsistentPerformancePolicy_iff.1 hcons
  obtain ⟨_, hcon, _, _⟩ := hprops m s P Q hP hQP
  simp only [S°.cutoffGroupValue_def, S°.cutoffMismatchGroupValue_def, S°.cutoffSubValue_def]
  split_ifs with hhH
  · rw [S.cutoffStepsVal_eq_sum_restrict_closed V_comp (π.toGeneral m) hg h (H + 1 - h) s le_rfl Q,
      S.cutoffStepsVal_eq_sum_restrict_closed V_comp (π.toGeneral m) hg h (H + 1 - h) s le_rfl P,
      ← sum_sub_distrib]
    refine sum_nonneg fun q _ ↦ ?_
    have hle := hcon h hh q.1 (mem_parts_of_mem_parts_restrict_closed hg
      ((part_closed_iff_le_splitPartition hg).2 hQsplit) q.2)
    simp only [S°.cutoffMismatchGroupValue_def, S°.cutoffGroupValue_def, S°.cutoffSubValue_def,
      hhH, ↓reduceIte] at hle; exact sub_nonneg.2 hle
  · simp
omit [Nonempty X] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (A i)] in
/-- Corollary 7 (`\label{make_coarser}`, `appendix.tex:636`): subgroup coarsening nonnegativity. -/
theorem cutoffGroupValue_sub_mismatch_nonneg (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    {H : ℕ} {π : PCH N X Y A} (hcons : CPP S° V_comp H π) {m : Finset N} {s_T s_past : GS X Y m}
    {P : FP m} (hP : P ≤ gDP V_comp m s_T) {z : Finset N} (hz_mem : z ∈ (gDP V_exec m s_past).parts)
    {h : ℕ} (hh : h ∈ ({0, 1} : Set ℕ)) :
    let hz : z ⊆ m := (gDP V_exec m s_past).subset hz_mem
    0 ≤ cGV S° V_comp π H h hz s_T (P ⊓ sP hz) - cMGV S° V_comp π H h hz s_T (P ⊓ sP hz) P :=
  S.cutoffGroupValue_sub_mismatch_nonneg_of_closed hcons _ s_T hP inf_le_left inf_le_right hh
private lemma abs_cutoffGroupValue_sub_mismatch_of_coupled (S : StandardLIMDP N X Y A)
    {V_comp : ℝ} {H : ℕ} {π : PCH N X Y A} (hcons : CPP S° V_comp H π) {m z : Finset N} (hz : z ⊆ m)
    (s : GS X Y m) {P Q : FP m} (hP : P ≤ gDP V_comp m s) (hQsplit : Q ≤ sP hz) (r : ℕ) {h : ℕ}
    (hh : h ∈ ({0, 1} : Set ℕ)) (hc : CoupledStd S V_comp r s P Q) :
    |cGV S° V_comp π H h hz s Q - cMGV S° V_comp π H h hz s Q P| ≤
      2 * S.γ ^ r / (1 - S.γ) * S°.tildeRSub m := by
  have hnonneg := S.cutoffGroupValue_sub_mismatch_nonneg_of_closed hcons hz s hP hc.1 hQsplit hh
  have hsdiff : Q ≤ sP (sdiff_subset : m \ z ⊆ m) := by
    rw [← part_closed_iff_le_splitPartition]; intro q hq
    rcases (part_closed_iff_le_splitPartition hz).2 hQsplit q hq with hqz | hd
    · exact Or.inr (disjoint_sdiff_self_right.mono_left hqz)
    · exact Or.inl fun x hx ↦ mem_sdiff.2 ⟨Q.subset hq hx, disjoint_left.1 hd hx⟩
  have hcompl := S.cutoffGroupValue_sub_mismatch_nonneg_of_closed hcons
    (sdiff_subset : m \ z ⊆ m) s hP hc.1 hsdiff hh
  have hsp₁ := S°.cutoffSubValue_splitPartition V_comp (π.toGeneral m) hz h H s hQsplit Q
  have hsp₂ := S°.cutoffSubValue_splitPartition V_comp (π.toGeneral m) hz h H s hQsplit P
  rw [← S°.cutoffValue_def, ← S°.cutoffGroupValue_def, ← S°.cutoffGroupValue_def] at hsp₁
  rw [← S°.cutoffMismatchGroupValue_def, ← S°.cutoffMismatchGroupValue_def,
    ← S°.cutoffMismatchGroupValue_def] at hsp₂
  have hCA := (abs_le.1 (S.abs_cutoffValue_sub_of_coupled hcons s hP r hh hc)).2
  have hAB := (abs_le.1 (S.abs_cutoffSubValue_sub_le_of_coupled V_comp π H h r s P hc)).2
  rw [← S°.cutoffValue_def, ← S°.cutoffMismatchGroupValue_def] at hAB; rw [abs_of_nonneg hnonneg]
  linarith [show S.γ ^ r / (1 - S.γ) * S°.tildeRSub m + S.γ ^ r / (1 - S.γ) * S°.tildeRSub m =
    2 * S.γ ^ r / (1 - S.γ) * S°.tildeRSub m by ring]
/-- Corollary 7 (`\label{make_coarser}`, `appendix.tex:619`): subgroup coarsening bound. -/
theorem abs_cutoffGroupValue_sub_mismatch_le (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) {H : ℕ} {π : PCH N X Y A}
    (hcons : CPP S° V_comp H π) {m : Finset N} {calT : ℕ} {s_traj : ℕ → GS X Y m}
    (hs : IsGroupLocalMovementTraj m calT s_traj) {T δ : ℕ} (hT : T ≤ calT) (hδT : δ ≤ T)
    (hδc : δ ≤ vB V_exec S.R) {P : FP m} (hP : P ≤ gDP V_comp m (s_traj T)) {z : Finset N}
    (hz_mem : z ∈ (gDP V_exec m (s_traj (T - δ))).parts) {h : ℕ} (hh : h ∈ ({0, 1} : Set ℕ)) :
    let hz : z ⊆ m := (gDP V_exec m (s_traj (T - δ))).subset hz_mem
    |cGV S° V_comp π H h hz (s_traj T) (P ⊓ sP hz) -
        cMGV S° V_comp π H h hz (s_traj T) (P ⊓ sP hz) P| ≤
      2 * S.γ ^ (vB V_exec S.R + 1 - δ - h) / (1 - S.γ) * S°.tildeRSub m :=
  (S.abs_cutoffGroupValue_sub_mismatch_of_coupled hcons _ (s_traj T) hP inf_le_right _ hh
    (coupledStd_inf hRV hV hs hT hδT hδc P (splitPartition_coarser hz_mem))).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one S.γ_nonneg S.γ_lt_one.le (Nat.sub_le (vB V_exec S.R + 1 - δ) h))
      zero_le_two) (sub_pos.2 S.γ_lt_one).le) (S°.tildeRSub_nonneg m))
/-- One-step `h = 1` subgroup mismatch bound after `cutoffNextPartition` (`appendix.tex:703`). -/
theorem abs_cutoffGroupValue_oneStep_sub_mismatch_le (S : StandardLIMDP N X Y A)
    {V_exec V_comp : ℝ} (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) {H : ℕ} {π : PCH N X Y A}
    (hcons : CPP S° V_comp H π) {m z : Finset N} (hz : z ⊆ m) {s₀ s₁ : GS X Y m}
    (hz_mem : z ∈ (gDP V_exec m s₀).parts) (hs₀₁ : ∀ i : m, stateDist (s₀ i) (s₁ i) ≤ 1) :
    S.γ * |cGV S° V_comp π H 1 hz s₁ (cNP V_comp (sP hz) s₁) -
        cMGV S° V_comp π H 1 hz s₁ (cNP V_comp (sP hz) s₁) (gDP V_comp m s₁)| ≤
      2 * S.γ ^ (vB V_exec S.R + 1) / (1 - S.γ) * S°.tildeRSub m := by
  have hc_step := coupledStd_cutoffNext_oneStep hRV hV hs₀₁
    (Q₁ := gDP V_comp m s₁) (splitPartition_coarser hz_mem)
  rw [inf_eq_right.2 (cutoffNextPartition_le_groupDistPartition V_comp (sP hz) s₁)] at hc_step
  refine (mul_le_mul_of_nonneg_left (S.abs_cutoffGroupValue_sub_mismatch_of_coupled hcons hz s₁
    le_rfl (cutoffNextPartition_le_self V_comp (sP hz) s₁) (vB V_exec S.R) (Or.inr rfl) hc_step)
    S.γ_nonneg).trans_eq ?_
  rw [pow_succ']; ring
/-- Step-2 difference bound $|\Delta_t^\tau| \le (1 + \gamma)\gamma^c \tilde r / (1 - \gamma)$
(`appendix.tex:522-525`). -/
theorem abs_cutoffJointValue_oneStep_pred_sub_le (S : StandardLIMDP N X Y A)
    {V_exec V_comp : ℝ} (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) (H : ℕ) {π : PCH N X Y A}
    (hcons : CPP S° V_comp H π) {s_prev s_curr : JS X Y}
    (hloc : ∀ i : N, stateDist (s_prev i) (s_curr i) ≤ 1) :
    |cJV S° V_comp π H 0 s_curr (cNP V_comp (dP V_exec s_prev) (rSt univ s_curr)) -
        cJV S° V_comp π H 0 s_curr (dP V_exec s_curr)| ≤
      (1 + S.γ) * S.γ ^ vB V_exec S.R / (1 - S.γ) * S°.tildeR := by
  let c := vB V_exec S.R; let PB := cNP V_comp (dP V_exec s_prev) (rSt univ s_curr)
  let Zc := dP V_exec s_curr; let s_const : ℕ → JS X Y := fun _ ↦ s_curr
  have hPB_le : PB ≤ dP V_comp (s_const 0) :=
    distPartition_def V_comp s_curr ▸ cutoffNextPartition_le_groupDistPartition V_comp _ _
  have hp1 := S.abs_cutoffJointValue_inf_sub_le (s_traj := s_const) hRV hV hcons
    (isLocalMovementTraj_const_zero s_curr) le_rfl le_rfl (Nat.zero_le c) hPB_le le_rfl (Or.inl rfl)
  simp only [Nat.sub_zero] at hp1
  have hp2 : |cJV S° V_comp π H 0 s_curr (Zc ⊓ PB) - cJV S° V_comp π H 0 s_curr Zc| ≤
      S.γ ^ c / (1 - S.γ) * S°.tildeR := by
    have hprev : gDP V_exec univ (rSt univ s_prev) ≤ dP V_exec s_prev := by rw [distPartition_def]
    rw [S°.cutoffJointValue_def, S°.cutoffJointValue_def, ← S°.tildeRSub_univ]
    exact S.abs_cutoffValue_sub_of_coupled hcons (rSt univ s_curr)
      (distPartition_def V_comp s_curr ▸ distPartition_mono hV s_curr) c (Or.inl rfl)
      (coupledStd_cutoffNext_oneStep hRV hV
        (fun l ↦ by simpa only [restrictState_apply] using hloc l.1) hprev)
  rw [inf_comm PB Zc] at hp1
  have htri := abs_sub_le (cJV S° V_comp π H 0 s_curr PB) (cJV S° V_comp π H 0 s_curr (Zc ⊓ PB))
    (cJV S° V_comp π H 0 s_curr Zc)
  rw [abs_sub_comm (cJV S° V_comp π H 0 s_curr PB) (cJV S° V_comp π H 0 s_curr (Zc ⊓ PB))] at htri
  have hsum_ed : S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeR + S.γ ^ c / (1 - S.γ) * S°.tildeR =
      (1 + S.γ) * S.γ ^ c / (1 - S.γ) * S°.tildeR := by rw [pow_succ']; ring
  dsimp only [c, PB, Zc, s_const] at hp1 hp2 htri hsum_ed ⊢; linarith
end Lemma6AndCorollary7

/-! ### Theorem 10: Stationary vs. Improper Cutoff Policy Values -/
section Theorem10Def
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
/-- Finite-horizon Cutoff value $V_0^\pi(s, Z_{\mathrm{comp}}(s))$ of a stationary policy $\pi$
viewed as an improper Cutoff policy (`appendix.tex:754`). -/
def cutoffStationaryValue (S : StandardLIMDP N X Y A) (V_comp : ℝ) (π : StationaryPolicy N X Y A)
    (H : ℕ) (s : JS X Y) : ℝ :=
  cSubV S° V_comp π.toCutoff (Subset.refl univ) 0 H (rSt univ s) (dP V_comp s) (dP V_comp s)
lemma cutoffStationaryValue_def (S : StandardLIMDP N X Y A) (V_comp : ℝ)
    (π : StationaryPolicy N X Y A) (H : ℕ) (s : JS X Y) : S.cutoffStationaryValue V_comp π H s =
      cSubV S° V_comp π.toCutoff (Subset.refl univ) 0 H (rSt univ s) (dP V_comp s)
        (dP V_comp s) := by rfl
end Theorem10Def

section Theorem10
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  [Nonempty X] {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
private def JointStatCoupled (S : StandardLIMDP N X Y A) (V_comp : ℝ) (r : ℕ) (s : JS X Y)
    (Q : FP (univ : Finset N)) : Prop :=
  ∀ (u : ℕ) (τ_s : ℕ → GS X Y univ), τ_s 0 = rSt univ s → IsGroupLocalMovementTraj univ r τ_s →
    u < r → gDP S.R univ (τ_s u) ≤ iGDP V_comp Q τ_s u
private lemma abs_stationaryValue_sub_cutoffStepsVal_le (S : StandardLIMDP N X Y A) (V_comp : ℝ)
    (π : StationaryPolicy N X Y A) {r h k : ℕ} (s : JS X Y) {Q : FP (univ : Finset N)}
    (P' : FP (univ : Finset N)) (hc : JointStatCoupled S V_comp r s Q) :
    |S°.stationaryValue π s -
        cSV S° V_comp π.toCutoff (Subset.refl univ) h k (rSt univ s) Q P'| ≤
      S.γ ^ min r k / (1 - S.γ) * S°.tildeR := by
  have h1m : 0 < 1 - S.γ := sub_pos.2 S.γ_lt_one
  induction k generalizing r h s Q P' with
  | zero =>
    rw [S°.cutoffStepsVal_zero, sub_zero, Nat.min_zero, pow_zero, ← S°.nonMarkovValue_ofStationary]
    have hb := S°.abs_nonMarkovValue_le (NonMarkovPolicy.ofStationary π) s
    rw [S.toGeneralizedLIMDP_γ] at hb
    linarith [show 1 / (1 - S.γ) * S°.tildeR = S°.tildeR / (1 - S.γ) by ring]
  | succ k ih =>
    have hbell : S°.stationaryValue π s = ∑ a : JointAction A, (π s a).toReal *
        (S°.jointReward s a + S.γ * ∑ s' : JS X Y, (S°.jointTransition s a s').toReal *
          S°.stationaryValue π s') := by
      rw [S°.stationaryValue_def]
      conv_lhs => rw [← ProbabilityTheory.randPolicyBellmanOp_randPolicyValue S°.jointTransition
        S°.jointReward S°.γ_nonneg S°.γ_lt_one π]
      rw [ProbabilityTheory.randPolicyBellmanOp_apply]
      simp_rw [ProbabilityTheory.bellmanActionVal_def, ← S.toGeneralizedLIMDP_γ]
    have hcut : cSV S° V_comp π.toCutoff (Subset.refl univ) h (k + 1) (rSt univ s) Q P' =
        ∑ a : JointAction A, (π s a).toReal *
          (S°.cutoffSubReward (Subset.refl univ) (rSt univ s) Q (rAct univ a) +
            S.γ * ∑ s' : JS X Y, (S°.jointTransition s a s').toReal *
              cSV S° V_comp π.toCutoff (Subset.refl univ) (h + 1) k (rSt univ s')
                (cNP V_comp Q (rSt univ s')) (cNP V_comp P' (rSt univ s'))) := by
      rw [S°.cutoffStepsVal_succ, StationaryPolicy.toCutoff_apply,
        show univPiEquiv (fun i ↦ X × Y i) (rSt univ s) = s by funext i; simp,
        sum_map_toReal_mul, ← S.toGeneralizedLIMDP_γ]
      refine sum_congr rfl fun a _ ↦ congrArg _ ?_
      have htr_pmf : S°.cutoffStateTransition (rSt univ s) Q (rAct univ a) =
          (S°.jointTransition s a).map (univPiEquiv (fun i ↦ X × Y i)).symm := by
        rw [S.cutoffStateTransition_eq_subgroupTransition]; ext θ
        rw [PMF.map_apply, tsum_eq_single (univPiEquiv (fun i ↦ X × Y i) θ)]
        · simp only [GeneralizedLIMDP.jointTransition_apply, Equiv.symm_apply_apply, ↓reduceIte]
          congr 1; funext ⟨i, _⟩; simp
        · intro s' hs'; split_ifs with heq
          · exfalso; apply hs'; rw [heq, (univPiEquiv _).apply_symm_apply]
          · rfl
      rw [show (univPiEquiv A).symm a = rAct univ a by funext ⟨i, _⟩; simp]
      congr 2; rw [htr_pmf, sum_map_toReal_mul]; refine sum_congr rfl fun s' _ ↦ ?_
      rw [show (univPiEquiv (fun i ↦ X × Y i)).symm s' = rSt univ s' by funext ⟨i, _⟩; simp]
    rw [hbell, hcut, ← sum_sub_distrib]; simp_rw [← mul_sub, add_sub_add_comm, ← mul_sub,
      ← sum_sub_distrib, ← mul_sub]
    refine abs_sum_pmf (π s) _ (mul_nonneg (div_nonneg (pow_nonneg S.γ_nonneg _) h1m.le)
      S°.tildeR_nonneg) fun a ↦ (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg S.γ_nonneg]
    cases r with
    | zero =>
      rw [Nat.zero_min, pow_zero]
      have hrew_bd : |S°.jointReward s a -
          S°.cutoffSubReward (Subset.refl univ) (rSt univ s) Q (rAct univ a)| ≤ S°.tildeR := by
        rw [S°.jointReward_def, ← S°.cutoffReward_top, ← S°.cutoffReward_def, ← S°.tildeRSub_univ]
        exact S.abs_cutoffReward_sub_le (rSt univ s) le_top (rAct univ a)
      have hcont := abs_sum_pmf (S°.jointTransition s a) _ (div_nonneg S°.tildeR_nonneg h1m.le)
        fun s' ↦ by
          simpa only [Nat.zero_min, pow_zero, one_div_mul_eq_div] using ih (r := 0) (h := h + 1) s'
            (Q := cNP V_comp Q (rSt univ s')) (cNP V_comp P' (rSt univ s'))
            fun _ _ _ _ hu ↦ (Nat.not_lt_zero _ hu).elim
      linarith [mul_le_mul_of_nonneg_left hcont S.γ_nonneg,
        show S°.tildeR + S.γ * (S°.tildeR / (1 - S.γ)) = 1 / (1 - S.γ) * S°.tildeR by
          field_simp [h1m.ne']; ring]
    | succ r =>
      have hR0 : gDP S°.R univ (rSt univ s) ≤ Q := S.toGeneralizedLIMDP_R ▸ by
        simpa [iterGroupDistPartition_zero] using
          hc 0 _ rfl (isGroupLocalMovementTraj_const univ (r + 1) (rSt univ s)) (Nat.zero_lt_succ r)
      have hrew_eq : S°.jointReward s a -
          S°.cutoffSubReward (Subset.refl univ) (rSt univ s) Q (rAct univ a) = 0 := by
        rw [← S°.cutoffReward_def, S°.cutoffReward_eq_sum_parts, S°.jointReward_def,
          S°.subgroupReward_eq_sum_coarse hR0, sub_self]
      rw [hrew_eq, abs_zero, zero_add]
      have hcont := abs_sum_pmf_supp (S°.jointTransition s a) _
        (mul_nonneg (div_nonneg (pow_nonneg S.γ_nonneg (min r k)) h1m.le) S°.tildeR_nonneg)
        fun s' hs' ↦ by
          have hs'_step : ∀ i : (univ : Finset N), stateDist (rSt univ s i) (rSt univ s' i) ≤ 1 :=
            fun i ↦ le_of_not_gt fun hgt ↦ (PMF.mem_support_iff _ _).1 hs'
              (S°.jointTransition_eq_zero_of_lt_stateDist (i := i.1)
                (by simpa only [restrictState_apply] using hgt))
          refine ih (r := r) (h := h + 1) s' (Q := cNP V_comp Q (rSt univ s'))
            (cNP V_comp P' (rSt univ s')) fun u τ'_s h0 hmov hu ↦ ?_
          let τ_s : ℕ → GS X Y univ := fun v ↦ Nat.casesOn v (rSt univ s) τ'_s
          have hmov_cons : IsGroupLocalMovementTraj univ (r + 1) τ_s :=
            isGroupLocalMovementTraj_iff.2 fun v _ i ↦ match v with
              | 0 => by simpa [τ_s, h0] using hs'_step i
              | v + 1 => isGroupLocalMovementTraj_iff.1 hmov v (by omega) i
          have hc' := iterGroupDistPartition_cons V_comp Q (rSt univ s) τ'_s u; rw [h0] at hc'
          rw [hc']; exact hc (u + 1) τ_s rfl hmov_cons (by omega)
      exact (mul_le_mul_of_nonneg_left hcont S.γ_nonneg).trans_eq
        (by rw [Nat.succ_min_succ, pow_succ']; ring)
/-- Theorem 10 (`\label{same_policy}`, `appendix.tex:752-787`, unconditional form): for all
horizons $H \in \mathbb N$, $|V^\pi(s) - V_0^\pi(s, Z_{\mathrm{comp}}(s))| \le
\gamma^{\min(c' + 1, H + 1)} \tilde r / (1 - \gamma)$. -/
theorem abs_stationaryValue_sub_cutoffStationaryValue_le_min (S : StandardLIMDP N X Y A)
    {V_comp : ℝ} (hRV : S.R ≤ V_comp) (π : StationaryPolicy N X Y A) (H : ℕ) (s : JS X Y) :
    |S°.stationaryValue π s - S.cutoffStationaryValue V_comp π H s| ≤
      S.γ ^ min (vB V_comp S.R + 1) (H + 1) / (1 - S.γ) * S°.tildeR := by
  rw [S.cutoffStationaryValue_def, S°.cutoffSubValue_def]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  exact S.abs_stationaryValue_sub_cutoffStepsVal_le V_comp π s _ fun u τ_s h0 hmov hu ↦
    groupDistPartition_le_iterGroupDistPartition hRV (by rw [distPartition_def, h0]) hmov hu.le
      (Nat.lt_succ_iff.1 hu)
/-- Theorem 10 (`\label{same_policy}`, `appendix.tex:754`, `## Formalization Notes` Item 3): when
$c' \le H$, $|V^\pi(s) - V_0^\pi(s, Z_{\mathrm{comp}}(s))| \le \gamma^{c'} \tilde r /
(1 - \gamma)$. -/
theorem abs_stationaryValue_sub_cutoffStationaryValue_le (S : StandardLIMDP N X Y A) {V_comp : ℝ}
    (hRV : S.R ≤ V_comp) (π : StationaryPolicy N X Y A) {H : ℕ} (hc' : vB V_comp S.R ≤ H)
    (s : JS X Y) :
    |S°.stationaryValue π s - S.cutoffStationaryValue V_comp π H s| ≤
      S.γ ^ vB V_comp S.R / (1 - S.γ) * S°.tildeR := by
  have hm := S.abs_stationaryValue_sub_cutoffStationaryValue_le_min hRV π H s
  rw [min_eq_left (Nat.succ_le_succ hc')] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one S.γ_nonneg S.γ_lt_one.le (Nat.le_succ _)) (sub_pos.2 S.γ_lt_one).le)
    S°.tildeR_nonneg)
end Theorem10
end StandardLIMDP
end Papers.arxiv_2506_04215
