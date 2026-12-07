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

public import Papers.arxiv_2506_04215.StandardLemmas
public import Papers.arxiv_2506_04215.Scalability

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Near-Optimality Guarantees for Standard Locally Interdependent Multi-Agent MDPs

One-step extracted-policy value telescoping (Lemma 9), Consistent
Performance Policy extraction closeness bounds (Theorem 2), and Extended
Cutoff Policy Class near-optimality guarantees (Theorem 1) for
`arXiv:2506.04215v1` (Section 3.2 and Appendix F.1) under standard Lean axioms.

Formalization notes (`## Formalization Notes` Item 2): Theorems 1–2 retain the reward bound factor
$\tilde r$, proving both the $n$-independent constant $4$ under `IsDisjointBeliefExtraction`
(including `trivialExtendedPolicy`) and the general factor $2 |\mathcal N|$ for arbitrary
`IsValidExtraction`.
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
local notation "vB" => visBuffer
local notation "cNP" => cutoffNextPartition
local notation "rSt" => restrictState
local notation "rAct" => restrictAction
local notation "rGS" => restrictGroupState
local notation "rGA" => restrictGroupAction
local notation "cGV" => GeneralizedLIMDP.cutoffGroupValue
local notation "cMGV" => GeneralizedLIMDP.cutoffMismatchGroupValue
local notation "cJV" => GeneralizedLIMDP.cutoffJointValue
local notation "PCH" => ProperCutoffHorizon
local notation "TP" => TrajectoryPrefix
local notation "CGS" => CompGroupState
local notation "ES" => ExtractionStrategy
local notation "FP" => Finpartition
local notation "JS" => JointState
local notation "GS" => GroupState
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
private lemma geom_sum_range_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : ℕ) :
    ∑ m ∈ range k, γ ^ m ≤ 1 / (1 - γ) := by
  have hid : (∑ m ∈ range k, γ ^ m) * (1 - γ) = 1 - γ ^ k := by
    induction k with | zero => simp | succ k ih => rw [sum_range_succ, add_mul, ih]; ring
  rw [le_div_iff₀ (sub_pos.2 hγ1), hid]; linarith [pow_nonneg hγ0 k]
private lemma abs_tsum_sub_zero_le_of_tele {γ Et Ed Bv : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hEt : 0 ≤ Et) (hEd : 0 ≤ Ed) {r_hat v v' : ℕ → ℝ}
    (hsum : Summable fun t : ℕ ↦ γ ^ t * r_hat t) (hBv : ∀ t, |v' t| ≤ Bv)
    (htele : ∀ t, |r_hat t - (v t - γ * v' (t + 1))| ≤ Et)
    (hdelta : ∀ t, |v' (t + 1) - v (t + 1)| ≤ Ed) :
    |(∑' t : ℕ, γ ^ t * r_hat t) - v 0| ≤ Et / (1 - γ) + γ * Ed / (1 - γ) := by
  have hgeom (n : ℕ) {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ c) :
      |∑ t ∈ range n, γ ^ t * f t| ≤ c / (1 - γ) :=
    (abs_sum_le_sum_abs _ _).trans (((sum_le_sum fun t _ ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
      exact mul_le_mul_of_nonneg_left (hf t) (pow_nonneg hγ0 t)).trans_eq
        (sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (geom_sum_range_le hγ0 hγ1 n) hc).trans_eq (by ring)))
  have hfin (K : ℕ) : |(∑ t ∈ range (K + 1), γ ^ t * r_hat t) - v 0| ≤
      Et / (1 - γ) + γ * Ed / (1 - γ) + γ ^ (K + 1) * max Bv 0 := by
    have hid : ∑ t ∈ range (K + 1), γ ^ t * (v t - γ * v' (t + 1)) - v 0 =
        -((∑ t ∈ range K, γ ^ (t + 1) * (v' (t + 1) - v (t + 1))) + γ ^ (K + 1) * v' (K + 1)) := by
      induction K with | zero => simp | succ K ih =>
        rw [sum_range_succ (n := K + 1), add_sub_right_comm, ih, sum_range_succ]; ring
    have hb2 : |∑ t ∈ range K, γ ^ (t + 1) * (v' (t + 1) - v (t + 1))| ≤ γ * Ed / (1 - γ) := by
      simpa only [pow_succ', mul_assoc, ← mul_sum, abs_mul, abs_of_nonneg hγ0, mul_div_assoc']
        using mul_le_mul_of_nonneg_left (hgeom K hEd hdelta) hγ0
    have hb3 : |γ ^ (K + 1) * v' (K + 1)| ≤ γ ^ (K + 1) * max Bv 0 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 (K + 1))]
      exact mul_le_mul_of_nonneg_left ((hBv (K + 1)).trans (le_max_left _ _)) (pow_nonneg hγ0 _)
    have htri := abs_sub_le (∑ t ∈ range (K + 1), γ ^ t * r_hat t)
      (∑ t ∈ range (K + 1), γ ^ t * (v t - γ * v' (t + 1))) (v 0)
    simp_rw [← sum_sub_distrib, ← mul_sub] at htri; rw [hid, abs_neg] at htri
    linarith [hgeom (K + 1) hEt htele, abs_add_le (∑ t ∈ range K, γ ^ (t + 1) *
      (v' (t + 1) - v (t + 1))) (γ ^ (K + 1) * v' (K + 1))]
  exact le_of_tendsto_of_tendsto ((hsum.hasSum.tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)).sub_const (v 0)).abs
    (by simpa using tendsto_const_nhds.add (((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp
      (Filter.tendsto_add_atTop_nat 1)).mul_const (max Bv 0))) (Filter.Eventually.of_forall hfin)
private lemma isGroupLocalMovementTraj_const {N X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
    (p : Finset N) (calT : ℕ) (s : GS X Y p) : IsGroupLocalMovementTraj p calT (fun _ ↦ s) :=
  isGroupLocalMovementTraj_iff.2 fun _ _ _ ↦ by rw [stateDist_self]; exact zero_le_one
private lemma isLocalMovementTraj_const_zero {N X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
    (s : JS X Y) : IsLocalMovementTraj 0 (fun _ ↦ s) :=
  isLocalMovementTraj_iff.2 fun _ ht ↦ (Nat.not_lt_zero _ ht).elim
private lemma finpartition_parts_card_le {N : Type*} [DecidableEq N] {m : Finset N} (P : FP m) :
    P.parts.card ≤ m.card := by
  conv_rhs => rw [← P.biUnion_parts]
  simpa using P.parts.card_le_card_biUnion P.disjoint fun p hp ↦ P.nonempty_of_mem_parts hp
private lemma restrict_self_mem_parts {N : Type*} [DecidableEq N] {m p : Finset N} {P : FP m}
    (hp : p ∈ P.parts) : P.restrict (P.subset hp) = ⊤ :=
  le_antisymm le_top fun q hq ↦ by
    obtain rfl : q = p := mem_singleton.1 (Finpartition.parts_top_subset p hq)
    exact ⟨q, mem_erase.2 ⟨P.ne_empty hp, mem_image.2 ⟨q, hp, inter_self q⟩⟩, Subset.refl q⟩
private lemma mem_parts_of_mem_parts_restrict_closed {N : Type*} [DecidableEq N] {m g : Finset N}
    (hg : g ⊆ m) {Q : FP m} (hclosed : ∀ r ∈ Q.parts, r ⊆ g ∨ Disjoint r g) {q : Finset N}
    (hq : q ∈ (Q.restrict hg).parts) : q ∈ Q.parts := by
  rcases mem_image.1 (mem_erase.1 hq).2 with ⟨r, hr, hrg⟩
  rw [← hrg]; rcases hclosed r hr with h | hd
  · rwa [inter_eq_left.2 h]
  · exact ((mem_erase.1 hq).1 (hrg ▸ disjoint_iff_inter_eq_empty.1 hd)).elim
private lemma properCutoffStationary_act_top {N : Type*} [DecidableEq N] {X : Type*}
    {Y A : N → Type*} [∀ i, Finite (A i)] (π₀ : ProperCutoffStationary N X Y A) {m : Finset N}
    (s : GS X Y m) : π₀.act s (⊤ : FP m) = π₀ m s := by
  rcases m.eq_empty_or_nonempty with rfl | hm
  · ext a; have h1 := (π₀.act s ⊤).tsum_coe; have h2 := (π₀ ∅ s).tsum_coe
    rw [tsum_eq_single a fun b hb ↦ (hb (Subsingleton.elim b a)).elim] at h1 h2
    exact h1.trans h2.symm
  · obtain ⟨p, hp⟩ := (⊤ : FP m).parts_nonempty hm.ne_empty
    obtain rfl : p = m := mem_singleton.1 (Finpartition.parts_top_subset m hp)
    have h := map_restrict_partProdPMF (⊤ : FP p)
      (fun q hq ↦ π₀ q (rGS ((⊤ : FP p).subset hq) s)) hp
    rw [← ProperCutoffStationary.act_def] at h; change (π₀.act s ⊤).map id = _ at h
    rwa [PMF.map_id, restrictGroupState_refl] at h
end Helpers

namespace StandardLIMDP
/-! ### Lemma 9: One-Step Extracted-Policy Value Telescoping -/
section Lemma9Def
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
/-- One-step extracted-policy value telescoping residual (`appendix.tex:669-675`). -/
def stepTeleDiff (S : StandardLIMDP N X Y A) (V_exec V_comp : ℝ) (η : ℕ) (π : PCH N X Y A)
    (ρ : ES N X Y V_comp) (s₀ : JS X Y) (T : ℕ) : ℝ :=
  let H := vB V_exec S.R + η; let π_exec := extractedPolicy V_exec (π 0) ρ
  S°.expectedStepReward π_exec s₀ T -
    ((∑ τ : TP N X Y A T, (S°.trajPrefixPMF π_exec s₀ T τ).toReal *
        cJV S° V_comp π H 0 τ.currentState (dP V_exec τ.currentState)) -
      S.γ * ∑ τ' : TP N X Y A (T + 1), (S°.trajPrefixPMF π_exec s₀ (T + 1) τ').toReal *
        cJV S° V_comp π H 0 τ'.currentState
          (cNP V_comp (dP V_exec (τ'.states (Fin.last T).castSucc)) (rSt univ τ'.currentState)))
lemma stepTeleDiff_def (S : StandardLIMDP N X Y A) (V_exec V_comp : ℝ) (η : ℕ) (π : PCH N X Y A)
    (ρ : ES N X Y V_comp) (s₀ : JS X Y) (T : ℕ) : S.stepTeleDiff V_exec V_comp η π ρ s₀ T =
      let H := vB V_exec S.R + η; let π_exec := extractedPolicy V_exec (π 0) ρ
      S°.expectedStepReward π_exec s₀ T - ((∑ τ : TP N X Y A T,
        (S°.trajPrefixPMF π_exec s₀ T τ).toReal * cJV S° V_comp π H 0 τ.currentState
          (dP V_exec τ.currentState)) - S.γ * ∑ τ' : TP N X Y A (T + 1),
        (S°.trajPrefixPMF π_exec s₀ (T + 1) τ').toReal * cJV S° V_comp π H 0 τ'.currentState
          (cNP V_comp (dP V_exec (τ'.states (Fin.last T).castSucc))
            (rSt univ τ'.currentState))) := by rfl
end Lemma9Def

section Lemma9
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  [Nonempty X] {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
private lemma tildeRSub_mono (S : StandardLIMDP N X Y A) {g₁ g₂ : Finset N} (hg : g₁ ⊆ g₂) :
    S°.tildeRSub g₁ ≤ S°.tildeRSub g₂ := by
  simp only [GeneralizedLIMDP.tildeRSub_def, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg (product_subset_product hg hg)
    fun e _ _ ↦ S°.pairRewardMax_nonneg e.1 e.2
private lemma extracted_compGroup_tele_bound (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) (η : ℕ) {π : PCH N X Y A}
    (hcons : CPP S° V_comp (vB V_exec S.R + η) π) {z : Finset N} (hz_ne : z.Nonempty)
    (s_z : GS X Y z) {b : CGS N X Y V_comp} (hz : z ⊆ b.p)
    (hz_mem : z ∈ (gDP V_exec b.p b.state).parts) (hstate : rGS hz b.state = s_z) :
    let c := vB V_exec S.R; let H := c + η
    let valZ (s_z' : GS X Y z) : ℝ := S°.cutoffValue V_comp π H 0 s_z' (gDP V_comp z s_z')
    |(∑ a_p, (π 0 b.p b.state a_p).toReal * S°.subgroupReward z s_z (rGA hz a_p)) -
      (valZ s_z - S.γ * ∑ a_p, (π 0 b.p b.state a_p).toReal *
        ∑ s''_p, (S°.subgroupTransition b.p b.state a_p s''_p).toReal * valZ (rGS hz s''_p))| ≤
      4 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p + S.γ ^ (H + 1) * S°.tildeRSub z := by
  intro c H valZ
  have h1m : 0 < 1 - S.γ := sub_pos.2 S.γ_lt_one; let P_z := sP hz
  have hPz_rest : P_z.restrict hz = ⊤ := le_antisymm le_top fun q hq ↦ by
    obtain rfl : q = z := mem_singleton.1 (Finpartition.parts_top_subset z hq)
    exact ⟨q, mem_erase.2 ⟨hz_ne.ne_empty, mem_image.2
      ⟨q, mem_parts_splitPartition_of_nonempty hz hz_ne, inter_self q⟩⟩, Subset.refl q⟩
  have hgDP_top : gDP V_comp z s_z = ⊤ := le_antisymm le_top <| by
    have h2 : gDP V_exec z s_z = ⊤ := by
      rw [← hstate, ← groupDistPartition_eq_restrict (le_rfl : gDP V_exec b.p b.state ≤ _) hz_mem]
      exact restrict_self_mem_parts hz_mem
    exact h2 ▸ groupDistPartition_mono hV z s_z
  have hB_eq : valZ s_z = cGV S° V_comp π H 0 hz b.state P_z := by
    have h2 := S°.cutoffGroupValue_restrict_agents V_comp π H 0 hz (Subset.refl z) hz b.state
      ((part_closed_iff_le_splitPartition hz).2 le_rfl)
    dsimp only [valZ]; rw [h2, hPz_rest, hstate, hgDP_top, S°.cutoffGroupValue_def,
      S°.cutoffValue_def]
  have hunroll : cMGV S° V_comp π H 0 hz b.state P_z ⊤ =
      (∑ a_p, (π 0 b.p b.state a_p).toReal * S°.subgroupReward z s_z (rGA hz a_p)) +
      S.γ * ∑ a_p, (π 0 b.p b.state a_p).toReal *
        ∑ s''_p, (S°.subgroupTransition b.p b.state a_p s''_p).toReal *
          cMGV S° V_comp π H 1 hz s''_p (cNP V_comp P_z s''_p) (gDP V_comp b.p s''_p) := by
    rw [S°.cutoffMismatchGroupValue_def, S°.cutoffSubValue_def]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_add, S°.cutoffStepsVal_succ,
      S.cutoffStateTransition_eq_subgroupTransition, ProperCutoffHorizon.toGeneral_apply,
      properCutoffStationary_act_top, cutoffNextPartition_top]
    have hRV' : S°.R ≤ V_exec := by rw [S.toGeneralizedLIMDP_R]; exact hRV
    have hRPz : gDP S°.R b.p b.state ≤ P_z :=
      (groupDistPartition_mono hRV' b.p b.state).trans (splitPartition_coarser hz_mem)
    simp_rw [S°.cutoffSubReward_eq_subgroupReward_of_mem_exec hRV' hz hz_mem hRPz,
      show S°.γ = S.γ from S.toGeneralizedLIMDP_γ, hstate, mul_add, sum_add_distrib, ← mul_assoc,
      mul_comm _ S.γ, mul_assoc, ← mul_sum]
    congr 2; refine sum_congr rfl fun a_p _ ↦ congrArg _ (sum_congr rfl fun s''_p _ ↦ congrArg _ ?_)
    rw [S°.cutoffMismatchGroupValue_def, S°.cutoffSubValue_def]; rcases H with _ | H' <;> simp
  have herr0 : |cGV S° V_comp π H 0 hz b.state P_z - cMGV S° V_comp π H 0 hz b.state P_z ⊤| ≤
      2 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p := by
    have h0 := S.abs_cutoffGroupValue_sub_mismatch_le (s_traj := fun _ ↦ b.state) hRV hV hcons
      (isGroupLocalMovementTraj_const b.p 0 b.state) le_rfl le_rfl (Nat.zero_le c) b.valid hz_mem
      (Or.inl rfl)
    dsimp only [P_z] at h0 ⊢; simpa only [top_inf_eq, Nat.sub_zero] using h0
  have herr_cont : ∀ s''_p, (∀ i : b.p, stateDist (b.state i) (s''_p i) ≤ 1) →
      S.γ * |cMGV S° V_comp π H 1 hz s''_p (cNP V_comp P_z s''_p) (gDP V_comp b.p s''_p) -
          valZ (rGS hz s''_p)| ≤
        2 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p + S.γ ^ (H + 1) * S°.tildeRSub z := by
    intro s''_p hs''; let Q_n := cNP V_comp P_z s''_p
    have hQn_split : Q_n ≤ P_z := cutoffNextPartition_le_self V_comp P_z s''_p
    have hvalZ_bp : valZ (rGS hz s''_p) = cGV S° V_comp π H 0 hz s''_p Q_n := by
      have h1 := S°.cutoffGroupValue_restrict_agents V_comp π H 0 hz (Subset.refl z) hz s''_p
        ((part_closed_iff_le_splitPartition hz).2 hQn_split)
      dsimp only [valZ]; rw [h1, cutoffNextPartition_restrict_of_closed V_comp hz
        ((part_closed_iff_le_splitPartition hz).2 le_rfl), hPz_rest, cutoffNextPartition_top,
        S°.cutoffGroupValue_def, S°.cutoffValue_def]
    rw [hvalZ_bp]
    have hshift : |cGV S° V_comp π H 0 hz s''_p Q_n - cGV S° V_comp π H 1 hz s''_p Q_n| ≤
        S.γ ^ H * S°.tildeRSub z := by
      have h01 (hi : ℕ) : cGV S° V_comp π H hi hz s''_p Q_n = ∑ w ∈ (Q_n.restrict hz).parts.attach,
          cGV S° V_comp π H hi (((Q_n.restrict hz).subset w.2).trans hz) s''_p Q_n := by
        simp only [GeneralizedLIMDP.cutoffGroupValue_def, GeneralizedLIMDP.cutoffSubValue_def]
        split_ifs
        · exact S.cutoffStepsVal_eq_sum_restrict_closed V_comp (π.toGeneral b.p) hz hi _ s''_p
            le_rfl Q_n
        · simp
      rw [h01 0, h01 1, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ ↦ ?_).trans
        ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
          ((sum_attach _ S°.tildeRSub).trans_le (S°.sum_tildeRSub_parts_le (Q_n.restrict hz)))
          (pow_nonneg S.γ_nonneg H))))
      exact S.abs_cutoffGroupValue_zero_sub_one_le hcons s''_p
        (cutoffNextPartition_le_groupDistPartition V_comp P_z s''_p)
        (mem_parts_of_mem_parts_restrict_closed hz
          ((part_closed_iff_le_splitPartition hz).2 hQn_split) w.2)
    have hmism := S.abs_cutoffGroupValue_oneStep_sub_mismatch_le hRV hV hcons hz hz_mem hs''
    have htri := abs_sub_le (cMGV S° V_comp π H 1 hz s''_p Q_n (gDP V_comp b.p s''_p))
      (cGV S° V_comp π H 1 hz s''_p Q_n) (cGV S° V_comp π H 0 hz s''_p Q_n)
    rw [abs_sub_comm (cMGV S° V_comp π H 1 hz s''_p Q_n (gDP V_comp b.p s''_p))
      (cGV S° V_comp π H 1 hz s''_p Q_n),
      abs_sub_comm (cGV S° V_comp π H 1 hz s''_p Q_n) (cGV S° V_comp π H 0 hz s''_p Q_n)] at htri
    have hmul := mul_le_mul_of_nonneg_left htri S.γ_nonneg; rw [mul_add] at hmul
    have hsh_mul := (mul_le_mul_of_nonneg_left hshift S.γ_nonneg).trans_eq
      (by rw [pow_succ']; ring : S.γ * (S.γ ^ H * S°.tildeRSub z) = S.γ ^ (H + 1) * S°.tildeRSub z)
    dsimp only [Q_n, P_z, c] at hshift hmism hmul hsh_mul ⊢; linarith
  have hdiff : (∑ a_p, (π 0 b.p b.state a_p).toReal * S°.subgroupReward z s_z (rGA hz a_p)) -
      (valZ s_z - S.γ * ∑ a_p, (π 0 b.p b.state a_p).toReal *
        ∑ s''_p, (S°.subgroupTransition b.p b.state a_p s''_p).toReal * valZ (rGS hz s''_p)) =
      (cMGV S° V_comp π H 0 hz b.state P_z ⊤ - cGV S° V_comp π H 0 hz b.state P_z) -
      S.γ * ∑ a_p, (π 0 b.p b.state a_p).toReal *
        ∑ s''_p, (S°.subgroupTransition b.p b.state a_p s''_p).toReal *
          (cMGV S° V_comp π H 1 hz s''_p (cNP V_comp P_z s''_p) (gDP V_comp b.p s''_p) -
            valZ (rGS hz s''_p)) := by
    rw [hB_eq, hunroll]; simp_rw [mul_sub, sum_sub_distrib, mul_sub, sum_sub_distrib]; ring
  rw [hdiff]; refine (abs_sub _ _).trans ?_; rw [abs_sub_comm (cMGV _ _ _ _ _ _ _ _ ⊤)]
  have hB_b : 0 ≤ 2 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p +
      S.γ ^ (H + 1) * S°.tildeRSub z :=
    add_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (pow_nonneg S.γ_nonneg _)) h1m.le)
      (S°.tildeRSub_nonneg _)) (mul_nonneg (pow_nonneg S.γ_nonneg _) (S°.tildeRSub_nonneg _))
  have hexp_cont : |S.γ * ∑ a_p, (π 0 b.p b.state a_p).toReal *
      ∑ s''_p, (S°.subgroupTransition b.p b.state a_p s''_p).toReal *
        (cMGV S° V_comp π H 1 hz s''_p (cNP V_comp P_z s''_p) (gDP V_comp b.p s''_p) -
          valZ (rGS hz s''_p))| ≤
      2 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p + S.γ ^ (H + 1) * S°.tildeRSub z := by
    rw [mul_sum]; simp_rw [mul_left_comm S.γ]
    refine abs_sum_pmf (π 0 b.p b.state) _ hB_b fun a_p ↦ ?_
    rw [mul_sum]; simp_rw [mul_left_comm S.γ]
    refine abs_sum_pmf_supp (S°.subgroupTransition b.p b.state a_p) _ hB_b fun s''_p hs'' ↦ ?_
    rw [abs_mul, abs_of_nonneg S.γ_nonneg]
    exact herr_cont s''_p fun i ↦ le_of_not_gt fun hgt ↦
      (PMF.mem_support_iff _ _).1 hs'' (S°.subgroupTransition_eq_zero_of_lt_stateDist hgt)
  linarith [show 2 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p +
    2 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p =
    4 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p by ring]
private lemma abs_step_tele_sharp_of_factor (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) (η : ℕ) {π : PCH N X Y A}
    (hcons : CPP S° V_comp (vB V_exec S.R + η) π) {ρ : ES N X Y V_comp}
    (hρ : IsValidExtraction V_exec V_comp A ρ) {K_val : ℝ} (hK_nn : 0 ≤ K_val)
    (hbelief_sum : ∀ (t : ℕ) (τ : TP N X Y A t),
      ∑ z ∈ (dP V_exec τ.currentState).parts.attach, ∑ b : CGS N X Y V_comp,
        (ρ z.1 (infoHistory V_exec τ z.1) (rSt z.1 τ.currentState) b).toReal * S°.tildeRSub b.p ≤
          K_val * S°.tildeR) (s₀ : JS X Y) (T : ℕ) :
    |S.stepTeleDiff V_exec V_comp η π ρ s₀ T| ≤
      4 * K_val * S.γ ^ (vB V_exec S.R + 1) / (1 - S.γ) * S°.tildeR +
        S.γ ^ (vB V_exec S.R + η + 1) * S°.tildeR := by
  let c := vB V_exec S.R; let H := c + η; let π_exec := extractedPolicy V_exec (π 0) ρ
  have h1m : 0 < 1 - S.γ := sub_pos.2 S.γ_lt_one
  have hE_nn : 0 ≤ 4 * K_val * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeR +
      S.γ ^ (H + 1) * S°.tildeR :=
    add_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK_nn)
      (pow_nonneg S.γ_nonneg _)) h1m.le) S°.tildeR_nonneg)
      (mul_nonneg (pow_nonneg S.γ_nonneg _) S°.tildeR_nonneg)
  have hsnoc_exp : ∑ τ' : TP N X Y A (T + 1),
      (S°.trajPrefixPMF π_exec s₀ (T + 1) τ').toReal * cJV S° V_comp π H 0 τ'.currentState
        (cNP V_comp (dP V_exec (τ'.states (Fin.last T).castSucc)) (rSt univ τ'.currentState)) =
      ∑ τ : TP N X Y A T, (S°.trajPrefixPMF π_exec s₀ T τ).toReal *
        ∑ a, (π_exec T τ a).toReal * ∑ s_next, (S°.jointTransition τ.currentState a s_next).toReal *
          cJV S° V_comp π H 0 s_next
            (cNP V_comp (dP V_exec τ.currentState) (rSt univ s_next)) := by
    rw [S°.trajPrefixPMF_succ, sum_bind_toReal_mul]; refine sum_congr rfl fun τ _ ↦ congrArg _ ?_
    rw [sum_bind_toReal_mul]; refine sum_congr rfl fun a _ ↦ congrArg _ ?_
    rw [sum_map_toReal_mul]; simp_rw [TrajectoryPrefix.currentState_snoc,
      TrajectoryPrefix.states_snoc_castSucc, ← TrajectoryPrefix.currentState_def]
  have hrew_sum : S.stepTeleDiff V_exec V_comp η π ρ s₀ T =
      ∑ τ : TP N X Y A T, (S°.trajPrefixPMF π_exec s₀ T τ).toReal *
        ((∑ a, (π_exec T τ a).toReal * S°.jointReward τ.currentState a) -
          cJV S° V_comp π H 0 τ.currentState (dP V_exec τ.currentState) +
          S.γ * ∑ a, (π_exec T τ a).toReal *
            ∑ s_next, (S°.jointTransition τ.currentState a s_next).toReal *
              cJV S° V_comp π H 0 s_next
                (cNP V_comp (dP V_exec τ.currentState) (rSt univ s_next))) := by
    rw [S.stepTeleDiff_def]; dsimp only
    change S°.expectedStepReward π_exec s₀ T -
      ((∑ τ, (S°.trajPrefixPMF π_exec s₀ T τ).toReal *
          cJV S° V_comp π H 0 τ.currentState (dP V_exec τ.currentState)) -
        S.γ * ∑ τ', (S°.trajPrefixPMF π_exec s₀ (T + 1) τ').toReal *
          cJV S° V_comp π H 0 τ'.currentState (cNP V_comp
            (dP V_exec (τ'.states (Fin.last T).castSucc)) (rSt univ τ'.currentState))) = _
    rw [S°.expectedStepReward_def, hsnoc_exp, mul_sum, ← sub_add, ← sum_sub_distrib,
      ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hrew_sum]; refine abs_sum_pmf (S°.trajPrefixPMF π_exec s₀ T) _ hE_nn fun τ ↦ ?_
  let s := τ.currentState; let Z_e := dP V_exec s
  rw [S°.expectedImmediateReward_extractedPolicy (by rwa [S.toGeneralizedLIMDP_R]) (π 0) hρ T τ]
  have hpart_sum (y : JS X Y) {Q : FP (univ : Finset N)} (hQ : Q ≤ Z_e) :
      cJV S° V_comp π H 0 y Q =
        ∑ z ∈ Z_e.parts.attach, cGV S° V_comp π H 0 (Z_e.subset z.2) (rSt univ y) Q := by
    simp only [GeneralizedLIMDP.cutoffJointValue_def, GeneralizedLIMDP.cutoffValue_def,
      GeneralizedLIMDP.cutoffGroupValue_def, GeneralizedLIMDP.cutoffSubValue_def, Nat.zero_le,
      ↓reduceIte]
    exact S°.cutoffStepsVal_eq_sum_coarse V_comp (π.toGeneral univ) 0 (H + 1) _ hQ Q
  have hcont_part : (∑ a, (π_exec T τ a).toReal * ∑ s_next, (S°.jointTransition s a s_next).toReal *
      cJV S° V_comp π H 0 s_next (cNP V_comp Z_e (rSt univ s_next))) =
      ∑ z ∈ Z_e.parts.attach, ∑ a, (π_exec T τ a).toReal *
        ∑ s_next, (S°.jointTransition s a s_next).toReal *
          cGV S° V_comp π H 0 (Z_e.subset z.2) (rSt univ s_next)
            (cNP V_comp Z_e (rSt univ s_next)) :=
    (sum_congr rfl fun a _ ↦ by
      simp_rw [hpart_sum _ (cutoffNextPartition_le_self V_comp Z_e _), mul_sum]
      rw [sum_comm]).trans sum_comm
  rw [hpart_sum s le_rfl, hcont_part, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ z ∈ Z_e.parts.attach,
    ∑ b : CGS N X Y V_comp, (ρ z.1 (infoHistory V_exec τ z.1) (rSt z.1 s) b).toReal *
      (4 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p + S.γ ^ (H + 1) * S°.tildeRSub z.1))
    (sum_le_sum fun z _ ↦ ?_) ?_)
  · let ν_ρ := ρ z.1 (infoHistory V_exec τ z.1) (rSt z.1 s)
    let valZ (s_z' : GS X Y z.1) := S°.cutoffValue V_comp π H 0 s_z' (gDP V_comp z.1 s_z')
    have hZ_e_rest : Z_e.restrict (Z_e.subset z.2) = ⊤ := restrict_self_mem_parts z.2
    have hRV' : S°.R ≤ V_exec := S.toGeneralizedLIMDP_R ▸ hRV
    have hgDP_top (s_z' : GS X Y z.1) (h : gDP V_exec z.1 s_z' = ⊤) : gDP V_comp z.1 s_z' = ⊤ :=
      le_antisymm le_top (h ▸ groupDistPartition_mono hV z.1 s_z')
    have hvalZ_univ (s_next : JS X Y) : cGV S° V_comp π H 0 (Z_e.subset z.2) (rSt univ s_next)
        (cNP V_comp Z_e (rSt univ s_next)) = valZ (rSt z.1 s_next) := by
      have hcl := (part_closed_iff_le_splitPartition (Z_e.subset z.2)).2
        ((cutoffNextPartition_le_self V_comp Z_e (rSt univ s_next)).trans
          (splitPartition_coarser z.2))
      rw [S°.cutoffGroupValue_restrict_agents V_comp π H 0 (Z_e.subset z.2) (Subset.refl z.1)
        (Z_e.subset z.2) (rSt univ s_next) hcl, cutoffNextPartition_restrict_of_closed
        V_comp (Z_e.subset z.2) (part_closed_of_mem_parts z.2), hZ_e_rest, cutoffNextPartition_top,
        restrictGroupState_restrictState, S°.cutoffGroupValue_def, ← S°.cutoffValue_def]
    have hmarg_univ : (∑ a, (π_exec T τ a).toReal * ∑ s_next, (S°.jointTransition s a s_next).toReal
        * cGV S° V_comp π H 0 (Z_e.subset z.2) (rSt univ s_next)
            (cNP V_comp Z_e (rSt univ s_next))) = ∑ b : CGS N X Y V_comp, (ν_ρ b).toReal *
        if hz : z.1 ⊆ b.p then ∑ a_p, (π 0 b.p b.state a_p).toReal *
          ∑ s''_p, (S°.subgroupTransition b.p b.state a_p s''_p).toReal * valZ (rGS hz s''_p)
        else 0 := by
      simp_rw [hvalZ_univ]
      have htr_z (a : JointAction A) : ∑ s_next, (S°.jointTransition s a s_next).toReal *
          valZ (rSt z.1 s_next) = ∑ s'_z,
          (S°.subgroupTransition z.1 (rSt z.1 s) (rAct z.1 a) s'_z).toReal * valZ s'_z := by
        have hm : (S°.jointTransition s a).map (rSt z.1) =
            S°.subgroupTransition z.1 (rSt z.1 s) (rAct z.1 a) := by
          rw [S°.jointTransition_eq_coarse (distPartition_mono hRV' s), PMF.map_comp]
          have hcomp : rSt z.1 ∘ univPiEquiv (fun i ↦ X × Y i) =
              fun (θ : GS X Y univ) (i : z.1) ↦ θ ⟨i.1, Z_e.subset z.2 i.2⟩ := by funext θ i; simp
          rw [hcomp]; exact map_restrict_partProdPMF Z_e _ z.2
        rw [← hm, sum_map_toReal_mul]
      simp_rw [htr_z]; rw [← sum_map_toReal_mul (π_exec T τ) (rAct z.1)
        (fun a_z ↦ ∑ s'_z, (S°.subgroupTransition z.1 (rSt z.1 s) a_z s'_z).toReal * valZ s'_z),
        map_restrictAction_extractedPolicy V_exec (π 0) ρ T τ z.2, extractedSubPolicy_def,
        sum_bind_toReal_mul]
      refine sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b ∈ ν_ρ.support
      · obtain ⟨hz, hz_mem, hstate⟩ := isValidExtraction_iff.1 hρ T τ z.2 b hb
        congr 1; simp only [hz, ↓reduceDIte]; rw [sum_map_toReal_mul]
        refine sum_congr rfl fun a_p _ ↦ congrArg _ ?_
        have hbp_m : (S°.subgroupTransition b.p b.state a_p).map (rGS hz) =
            S°.subgroupTransition z.1 (rSt z.1 s) (rGA hz a_p) := by
          rw [S°.subgroupTransition_eq_coarse (groupDistPartition_mono hRV' b.p b.state)]
          have hm := map_restrict_partProdPMF (gDP V_exec b.p b.state) (Θ := fun i ↦ X × Y i)
            (fun q hq ↦ S°.subgroupTransition q (rGS ((gDP V_exec b.p b.state).subset hq) b.state)
              (rGA ((gDP V_exec b.p b.state).subset hq) a_p)) hz_mem
          have hfn : (fun (θ : GS X Y b.p) (i : z.1) ↦
              θ ⟨i.1, (gDP V_exec b.p b.state).subset hz_mem i.2⟩) = rGS hz := by funext θ i; simp
          rw [hfn] at hm; simpa only [hstate] using hm
        rw [← hbp_m, sum_map_toReal_mul]
      · have h0 : ν_ρ b = 0 := not_ne_iff.1 ((PMF.mem_support_iff ν_ρ b).not.1 hb)
        dsimp only [ν_ρ, s] at h0 ⊢; rw [h0]; simp
    have hgDP_s : gDP V_comp z.1 (rSt z.1 s) = ⊤ := hgDP_top _ <| by
      rw [← distPartition_restrict_eq (le_rfl : Z_e ≤ Z_e) z.2]; exact restrict_self_mem_parts z.2
    have hB_exp : cGV S° V_comp π H 0 (Z_e.subset z.2) (rSt univ s) Z_e =
        ∑ b : CGS N X Y V_comp, (ν_ρ b).toReal * valZ (rSt z.1 s) := by
      dsimp only [valZ]; rw [S°.cutoffGroupValue_restrict_agents V_comp π H 0 (Z_e.subset z.2)
        (Subset.refl z.1) (Z_e.subset z.2) (rSt univ s) (part_closed_of_mem_parts z.2), hZ_e_rest,
        restrictGroupState_restrictState, S°.cutoffGroupValue_def, ← S°.cutoffValue_def, hgDP_s,
        ← sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hmarg_univ, hB_exp, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
    by_cases hb : b ∈ ν_ρ.support
    · obtain ⟨hz, hz_mem, hstate⟩ := isValidExtraction_iff.1 hρ T τ z.2 b hb
      simp only [hz, ↓reduceDIte]
      have hrew_b : (∑ a_p, (π 0 b.p b.state a_p).toReal * S°.cutoffSubReward hz b.state ⊤ a_p) =
          ∑ a_p, (π 0 b.p b.state a_p).toReal * S°.subgroupReward z.1 (rSt z.1 s) (rGA hz a_p) :=
        sum_congr rfl fun a_p _ ↦ congrArg _
          (by rw [S°.cutoffSubReward_eq_subgroupReward_of_mem_exec hRV' hz hz_mem le_top, hstate])
      rw [hrew_b, show (ν_ρ b).toReal * (∑ a_p, (π 0 b.p b.state a_p).toReal *
          S°.subgroupReward z.1 (rSt z.1 s) (rGA hz a_p)) - (ν_ρ b).toReal * valZ (rSt z.1 s) +
          S.γ * ((ν_ρ b).toReal * ∑ a_p, (π 0 b.p b.state a_p).toReal *
            ∑ s''_p, (S°.subgroupTransition b.p b.state a_p s''_p).toReal * valZ (rGS hz s''_p)) =
          (ν_ρ b).toReal * ((∑ a_p, (π 0 b.p b.state a_p).toReal *
            S°.subgroupReward z.1 (rSt z.1 s) (rGA hz a_p)) - (valZ (rSt z.1 s) -
            S.γ * ∑ a_p, (π 0 b.p b.state a_p).toReal * ∑ s''_p,
              (S°.subgroupTransition b.p b.state a_p s''_p).toReal * valZ (rGS hz s''_p))) by ring,
        abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (S.extracted_compGroup_tele_bound hRV hV η hcons
        (Z_e.nonempty_of_mem_parts z.2) (rSt z.1 s) hz hz_mem hstate) ENNReal.toReal_nonneg
    · have h0 : ν_ρ b = 0 := not_ne_iff.1 ((PMF.mem_support_iff ν_ρ b).not.1 hb)
      dsimp only [ν_ρ, s] at h0 ⊢; rw [h0]; simp
  · simp_rw [mul_add, sum_add_distrib]
    have hpull : ∑ x ∈ Z_e.parts.attach, ∑ b : CGS N X Y V_comp,
        (ρ x.1 (infoHistory V_exec τ x.1) (rSt x.1 s) b).toReal *
          (4 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p) =
        (4 * S.γ ^ (c + 1) / (1 - S.γ)) * ∑ x ∈ Z_e.parts.attach, ∑ b,
          (ρ x.1 (infoHistory V_exec τ x.1) (rSt x.1 s) b).toReal * S°.tildeRSub b.p := by
      rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_; rw [mul_sum]
      exact sum_congr rfl fun b _ ↦ by ring
    have hfirst : ∑ x ∈ Z_e.parts.attach, ∑ b : CGS N X Y V_comp,
        (ρ x.1 (infoHistory V_exec τ x.1) (rSt x.1 s) b).toReal *
          (4 * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeRSub b.p) ≤
        4 * K_val * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeR := by
      rw [hpull]; exact (mul_le_mul_of_nonneg_left (hbelief_sum T τ) (div_nonneg
        (mul_nonneg (by norm_num) (pow_nonneg S.γ_nonneg _)) h1m.le)).trans_eq (by ring)
    have hsecond : ∑ x ∈ Z_e.parts.attach, ∑ b : CGS N X Y V_comp,
        (ρ x.1 (infoHistory V_exec τ x.1) (rSt x.1 s) b).toReal *
          (S.γ ^ (H + 1) * S°.tildeRSub x.1) ≤ S.γ ^ (H + 1) * S°.tildeR := by
      simp_rw [← sum_mul, PMF.sum_toReal_eq_one, one_mul, ← mul_sum, sum_attach]
      exact mul_le_mul_of_nonneg_left (S°.sum_tildeRSub_parts_le_tildeR Z_e)
        (pow_nonneg S.γ_nonneg _)
    exact add_le_add hfirst hsecond
private lemma belief_sum_le_of_disjoint (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    {ρ : ES N X Y V_comp} (hdisj : IsDisjointBeliefExtraction V_exec V_comp A ρ) (t : ℕ)
    (τ : TP N X Y A t) : ∑ z ∈ (dP V_exec τ.currentState).parts.attach, ∑ b : CGS N X Y V_comp,
      (ρ z.1 (infoHistory V_exec τ z.1) (rSt z.1 τ.currentState) b).toReal * S°.tildeRSub b.p ≤
        1 * S°.tildeR := by
  classical
  let Z := dP V_exec τ.currentState
  let p_z (z : Z.parts) := ρ z.1 (infoHistory V_exec τ z.1) (rSt z.1 τ.currentState)
  let U (z : Z.parts) : Finset N :=
    univ.biUnion fun b : CGS N X Y V_comp ↦ if b ∈ (p_z z).support then b.p else ∅
  have hb_le (z : Z.parts) : ∑ b, (p_z z b).toReal * S°.tildeRSub b.p ≤ S°.tildeRSub (U z) :=
    (sum_le_sum (g := fun b ↦ (p_z z b).toReal * S°.tildeRSub (U z)) fun b _ ↦ by
      by_cases hb : b ∈ (p_z z).support
      · exact mul_le_mul_of_nonneg_left (S.tildeRSub_mono fun i hi ↦ mem_biUnion.2
          ⟨b, mem_univ b, by simp only [hb, ↓reduceIte]; exact hi⟩) ENNReal.toReal_nonneg
      · rw [not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 hb)]; simp).trans_eq
      (by rw [← sum_mul, PMF.sum_toReal_eq_one (p_z z), one_mul])
  have hU_disj : ∀ z₁ ∈ Z.parts.attach, ∀ z₂ ∈ Z.parts.attach, z₁ ≠ z₂ →
      Disjoint (U z₁ ×ˢ U z₁) (U z₂ ×ˢ U z₂) := by
    intro z₁ _ z₂ _ hne; rw [disjoint_left]; rintro ⟨i, _⟩ h1 h2
    rcases mem_biUnion.1 (mem_product.1 h1).1 with ⟨b₁, _, hb₁⟩
    rcases mem_biUnion.1 (mem_product.1 h2).1 with ⟨b₂, _, hb₂⟩
    split_ifs at hb₁ with hs₁; swap; · exact notMem_empty i hb₁
    split_ifs at hb₂ with hs₂; swap; · exact notMem_empty i hb₂
    exact disjoint_left.1 ((isDisjointBeliefExtraction_iff.1 hdisj) t τ z₁.2 z₂.2
      (fun h ↦ hne (Subtype.ext h)) b₁ hs₁ b₂ hs₂) hb₁ hb₂
  have hsum_U : ∑ z ∈ Z.parts.attach, S°.tildeRSub (U z) ≤ S°.tildeR := by
    simp_rw [S°.tildeRSub_def, ← sum_product']; rw [← sum_biUnion hU_disj, S°.tildeR_def,
      ← sum_product']
    exact sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ mem_product.2 ⟨mem_univ _, mem_univ _⟩)
      fun e _ _ ↦ S°.pairRewardMax_nonneg e.1 e.2
  linarith [sum_le_sum (s := Z.parts.attach) fun z _ ↦ hb_le z]
private lemma belief_sum_le_card (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (ρ : ES N X Y V_comp) (t : ℕ) (τ : TP N X Y A t) :
    ∑ z ∈ (dP V_exec τ.currentState).parts.attach, ∑ b : CGS N X Y V_comp,
      (ρ z.1 (infoHistory V_exec τ z.1) (rSt z.1 τ.currentState) b).toReal * S°.tildeRSub b.p ≤
        (Fintype.card N : ℝ) * S°.tildeR := by
  let Z := dP V_exec τ.currentState
  have hb_le (z : Z.parts) : ∑ b, (ρ z.1 (infoHistory V_exec τ z.1)
      (rSt z.1 τ.currentState) b).toReal * S°.tildeRSub b.p ≤ S°.tildeR :=
    (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
      (S°.tildeRSub_univ ▸ S.tildeRSub_mono (subset_univ b.p)) ENNReal.toReal_nonneg).trans_eq
      (by rw [← sum_mul, PMF.sum_toReal_eq_one, one_mul])
  calc ∑ z ∈ Z.parts.attach, _ ≤ ∑ _z ∈ Z.parts.attach, S°.tildeR := sum_le_sum fun z _ ↦ hb_le z
    _ = (Z.parts.card : ℝ) * S°.tildeR := by simp
    _ ≤ (Fintype.card N : ℝ) * S°.tildeR := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (finpartition_parts_card_le Z).trans_eq Finset.card_univ)
        S°.tildeR_nonneg
private lemma pow_succ_le_one_add_sq_zpow {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℕ) :
    2 * γ ^ (c + 1) ≤ (1 + γ ^ 2) * γ ^ ((c : ℤ) - 1) := by
  rcases c with _ | m
  · rcases eq_or_lt_of_le hγ0 with rfl | hpos
    · simp
    · simp only [zero_add, pow_one, Nat.cast_zero, zero_sub, zpow_neg_one]
      have hmul : (1 + γ ^ 2) * γ⁻¹ = γ⁻¹ + γ := by field_simp [hpos.ne']
      nlinarith [one_le_inv₀ hpos |>.2 hγ1.le]
  · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast,
      show m + 1 + 1 = m + 2 by omega, pow_add]
    nlinarith [pow_nonneg hγ0 m, pow_le_one₀ hγ0 hγ1.le (n := 2)]
private lemma abs_step_tele_bound_of_belief_sum (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ}
    (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) (η : ℕ) {π : PCH N X Y A}
    (hcons : CPP S° V_comp (vB V_exec S.R + η) π) {ρ : ES N X Y V_comp}
    (hρ : IsValidExtraction V_exec V_comp A ρ) {K_val : ℝ} (hK_nn : 0 ≤ K_val)
    (hbelief_sum : ∀ (t : ℕ) (τ : TP N X Y A t),
      ∑ z ∈ (dP V_exec τ.currentState).parts.attach, ∑ b : CGS N X Y V_comp,
        (ρ z.1 (infoHistory V_exec τ z.1) (rSt z.1 τ.currentState) b).toReal * S°.tildeRSub b.p ≤
          K_val * S°.tildeR) (s₀ : JS X Y) (T : ℕ) :
    |S.stepTeleDiff V_exec V_comp η π ρ s₀ T| ≤
      2 * K_val * (1 + S.γ ^ 2) / (1 - S.γ) * S.γ ^ ((vB V_exec S.R : ℤ) - 1) * S°.tildeR +
        S.γ ^ (vB V_exec S.R + η) * S°.tildeR := by
  have hsh := S.abs_step_tele_sharp_of_factor hRV hV η hcons hρ hK_nn hbelief_sum s₀ T
  have hmul := mul_le_mul_of_nonneg_left (pow_succ_le_one_add_sq_zpow S.γ_nonneg S.γ_lt_one
    (vB V_exec S.R)) (mul_nonneg zero_le_two hK_nn)
  have h4 : 4 * K_val * S.γ ^ (vB V_exec S.R + 1) ≤
      2 * K_val * (1 + S.γ ^ 2) * S.γ ^ ((vB V_exec S.R : ℤ) - 1) := by linarith
  exact hsh.trans (add_le_add (mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right h4 (sub_pos.2 S.γ_lt_one).le).trans_eq (by ring)) S°.tildeR_nonneg)
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one S.γ_nonneg S.γ_lt_one.le (Nat.le_succ _))
      S°.tildeR_nonneg))
/-- Lemma 9 (`\label{tele_condition}`, `appendix.tex:669-677`): one-step extracted-policy value
telescoping with the $n$-independent constant $4$ under `IsDisjointBeliefExtraction`. -/
theorem abs_expectedStepReward_extractedPolicy_sub_tele_le_of_disjoint
    (S : StandardLIMDP N X Y A) {V_exec V_comp : ℝ} (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp)
    (η : ℕ) {π : PCH N X Y A} (hcons : CPP S° V_comp (vB V_exec S.R + η) π) {ρ : ES N X Y V_comp}
    (hρ : IsValidExtraction V_exec V_comp A ρ)
    (hdisj : IsDisjointBeliefExtraction V_exec V_comp A ρ) (s₀ : JS X Y) (T : ℕ) :
    |S.stepTeleDiff V_exec V_comp η π ρ s₀ T| ≤
      4 * (1 + S.γ ^ 2) / (1 - S.γ) * S.γ ^ ((vB V_exec S.R : ℤ) - 1) * S°.tildeR +
        S.γ ^ (vB V_exec S.R + η) * S°.tildeR := by
  refine (S.abs_step_tele_bound_of_belief_sum hRV hV η hcons hρ zero_le_one
    (S.belief_sum_le_of_disjoint hdisj) s₀ T).trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (by linarith [sq_nonneg S.γ]) (sub_pos.2 S.γ_lt_one).le) (zpow_nonneg S.γ_nonneg _))
    S°.tildeR_nonneg
/-- Lemma 9 (`\label{tele_condition}`, `appendix.tex:669-677`, `## Formalization Notes` Item 2):
one-step extracted-policy value telescoping for arbitrary `IsValidExtraction` strategies with factor
$2 |\mathcal N|$. -/
theorem abs_expectedStepReward_extractedPolicy_sub_tele_le (S : StandardLIMDP N X Y A)
    {V_exec V_comp : ℝ} (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) (η : ℕ) {π : PCH N X Y A}
    (hcons : CPP S° V_comp (vB V_exec S.R + η) π) {ρ : ES N X Y V_comp}
    (hρ : IsValidExtraction V_exec V_comp A ρ) (s₀ : JS X Y) (T : ℕ) :
    |S.stepTeleDiff V_exec V_comp η π ρ s₀ T| ≤
      2 * (Fintype.card N : ℝ) * (1 + S.γ ^ 2) / (1 - S.γ) *
        S.γ ^ ((vB V_exec S.R : ℤ) - 1) * S°.tildeR + S.γ ^ (vB V_exec S.R + η) * S°.tildeR :=
  S.abs_step_tele_bound_of_belief_sum hRV hV η hcons hρ (Nat.cast_nonneg _)
    (S.belief_sum_le_card ρ) s₀ T
end Lemma9

/-! ### Theorem 2 and Theorem 1 -/
section Theorems1And2
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  [Nonempty X] {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
private lemma abs_cutoffJointValue_sub_extractedPolicy_sharp (S : StandardLIMDP N X Y A)
    {V_exec V_comp : ℝ} (hRV : S.R ≤ V_exec) (hV : V_exec ≤ V_comp) (η : ℕ) {π : PCH N X Y A}
    (hcons : CPP S° V_comp (vB V_exec S.R + η) π) {ρ : ES N X Y V_comp}
    (hρ : IsValidExtraction V_exec V_comp A ρ) {K_val : ℝ} (hK_nn : 0 ≤ K_val)
    (hbelief_sum : ∀ (t : ℕ) (τ : TP N X Y A t),
      ∑ z ∈ (dP V_exec τ.currentState).parts.attach, ∑ b : CGS N X Y V_comp,
        (ρ z.1 (infoHistory V_exec τ z.1) (rSt z.1 τ.currentState) b).toReal * S°.tildeRSub b.p ≤
          K_val * S°.tildeR) (s : JS X Y) :
    let c := vB V_exec S.R
    |cJV S° V_comp π (c + η) 0 s (dP V_comp s) -
        S°.nonMarkovValue (extractedPolicy V_exec (π 0) ρ) s| ≤
      (S.γ ^ (c + 1) / (1 - S.γ) + (1 + S.γ) * S.γ ^ (c + 1) / (1 - S.γ) ^ 2 +
        4 * K_val * S.γ ^ (c + 1) / (1 - S.γ) ^ 2 + S.γ ^ (c + η + 1) / (1 - S.γ)) *
        S°.tildeR := by
  intro c; let H := c + η; let π_exec := extractedPolicy V_exec (π 0) ρ
  have h1m : 0 < 1 - S.γ := sub_pos.2 S.γ_lt_one
  let v : ℕ → ℝ := fun t ↦ ∑ τ : TP N X Y A t,
    (S°.trajPrefixPMF π_exec s t τ).toReal * cJV S° V_comp π H 0 τ.currentState
      (dP V_exec τ.currentState)
  let v' : ℕ → ℝ := fun t ↦ match t with
    | 0 => v 0
    | t + 1 => ∑ τ' : TP N X Y A (t + 1),
        (S°.trajPrefixPMF π_exec s (t + 1) τ').toReal * cJV S° V_comp π H 0 τ'.currentState
          (cNP V_comp (dP V_exec (τ'.states (Fin.last t).castSucc)) (rSt univ τ'.currentState))
  have hv0 : v 0 = cJV S° V_comp π H 0 s (dP V_exec s) := by
    dsimp [v]; rw [S°.trajPrefixPMF_zero, Fintype.sum_eq_single (TrajectoryPrefix.initial s)
      fun τ hτ ↦ by simp [PMF.pure_apply, hτ]]; simp
  have hBv (t : ℕ) : |v' t| ≤ S°.tildeR / (1 - S.γ) := by
    have hval_bd (y : JS X Y) (Q : FP (univ : Finset N)) :
        |cJV S° V_comp π H 0 y Q| ≤ S°.tildeR / (1 - S.γ) := by
      rw [S°.cutoffJointValue_def, S°.cutoffValue_def, S°.cutoffSubValue_def]
      simp only [Nat.zero_le, ↓reduceIte, ← S°.tildeRSub_univ, ← S.toGeneralizedLIMDP_γ]
      exact S°.abs_cutoffStepsVal_le V_comp (π.toGeneral univ) (Subset.refl univ) 0 _ _ _ _
    cases t <;> exact abs_sum_pmf _ _ (div_nonneg S°.tildeR_nonneg h1m.le) fun _ ↦ hval_bd _ _
  let Ed := (1 + S.γ) * S.γ ^ c / (1 - S.γ) * S°.tildeR
  have hEd_nn : 0 ≤ Ed := mul_nonneg (div_nonneg (mul_nonneg (by linarith [S.γ_nonneg])
    (pow_nonneg S.γ_nonneg c)) h1m.le) S°.tildeR_nonneg
  have hdelta (t : ℕ) : |v' (t + 1) - v (t + 1)| ≤ Ed := by
    dsimp [v', v]; rw [← sum_sub_distrib]; simp_rw [← mul_sub]
    refine abs_sum_pmf_supp (S°.trajPrefixPMF π_exec s (t + 1)) _ hEd_nn fun τ' hτ' ↦ ?_
    have hloc := S°.isLocalMovementTraj_of_trajPrefixPMF_ne_zero
      ((PMF.mem_support_iff _ _).1 hτ') t (Nat.lt_succ_self t)
    exact S.abs_cutoffJointValue_oneStep_pred_sub_le hRV hV H hcons
      fun i ↦ by rw [TrajectoryPrefix.currentState_def]; exact hloc i
  let Et := 4 * K_val * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeR + S.γ ^ (H + 1) * S°.tildeR
  have hEt_nn : 0 ≤ Et := add_nonneg (mul_nonneg (div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hK_nn) (pow_nonneg S.γ_nonneg _)) h1m.le)
    S°.tildeR_nonneg) (mul_nonneg (pow_nonneg S.γ_nonneg _) S°.tildeR_nonneg)
  have hsum_r : Summable fun t : ℕ ↦ S.γ ^ t * S°.expectedStepReward π_exec s t := by
    simpa only [S.toGeneralizedLIMDP_γ] using S°.summable_discounted_stepReward π_exec s
  have htele (t : ℕ) : |S°.expectedStepReward π_exec s t - (v t - S.γ * v' (t + 1))| ≤ Et := by
    have h := S.abs_step_tele_sharp_of_factor hRV hV η hcons hρ hK_nn hbelief_sum s t
    rw [S.stepTeleDiff_def] at h; exact h
  have hstep1 := abs_tsum_sub_zero_le_of_tele S.γ_nonneg S.γ_lt_one hEt_nn hEd_nn hsum_r hBv
    htele hdelta
  simp_rw [← S.toGeneralizedLIMDP_γ] at hstep1; rw [← S°.nonMarkovValue_def] at hstep1
  change |S°.nonMarkovValue π_exec s - v 0| ≤ Et / (1 - S°.γ) + S°.γ * Ed / (1 - S°.γ) at hstep1
  rw [hv0, S.toGeneralizedLIMDP_γ] at hstep1
  have hstep3 : |cJV S° V_comp π H 0 s (dP V_comp s) - cJV S° V_comp π H 0 s (dP V_exec s)| ≤
      S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeR := by
    let s_const : ℕ → JS X Y := fun _ ↦ s
    have h3 := S.abs_cutoffJointValue_inf_sub_le (s_traj := s_const) hRV hV hcons
      (isLocalMovementTraj_const_zero s) le_rfl le_rfl (Nat.zero_le c) le_rfl le_rfl (Or.inl rfl)
    dsimp only [s_const] at h3; rw [abs_sub_comm]
    rwa [inf_of_le_right (distPartition_mono hV s)] at h3
  have htri := abs_sub_le (cJV S° V_comp π H 0 s (dP V_comp s))
    (cJV S° V_comp π H 0 s (dP V_exec s)) (S°.nonMarkovValue π_exec s)
  rw [abs_sub_comm (cJV S° V_comp π H 0 s (dP V_exec s))] at htri
  have hid : S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeR + (Et / (1 - S.γ) + S.γ * Ed / (1 - S.γ)) =
      (S.γ ^ (c + 1) / (1 - S.γ) + (1 + S.γ) * S.γ ^ (c + 1) / (1 - S.γ) ^ 2 +
        4 * K_val * S.γ ^ (c + 1) / (1 - S.γ) ^ 2 + S.γ ^ (c + η + 1) / (1 - S.γ)) *
        S°.tildeR := by
    dsimp [Et, Ed, H]; rw [show S.γ * ((1 + S.γ) * S.γ ^ c / (1 - S.γ) * S°.tildeR) =
      (1 + S.γ) * S.γ ^ (c + 1) / (1 - S.γ) * S°.tildeR by rw [pow_succ']; ring]
    field_simp [h1m.ne']; ring
  dsimp only [H, π_exec] at hstep1 hstep3 htri hid; linarith
private lemma pow_le_zpow {γ : ℝ} (hpos : 0 < γ) (c d : ℕ) :
    γ ^ (c + d + 1) ≤ γ ^ (d + 2) * γ ^ ((c : ℤ) - 1) := by
  rcases c with _ | m
  · simp only [zero_add, Nat.cast_zero, zero_sub, zpow_neg_one]
    rw [show γ ^ (d + 2) * γ⁻¹ = γ ^ (d + 1) * (γ * γ⁻¹) by rw [pow_succ]; ring,
      mul_inv_cancel₀ hpos.ne', mul_one]
  · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast, ← pow_add,
      show d + 2 + m = m + 1 + d + 1 by omega]
private lemma algebraic_combined_bound {γ K_val A_cst w r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hK : 0 ≤ K_val) (hKA : 2 * K_val ≤ A_cst) (hw : w = 0 ∨ (w = 1 ∧ 1 ≤ K_val)) (hr : 0 ≤ r)
    {c c' : ℕ} (hcc' : c ≤ c') (η : ℕ) :
    w * (γ ^ min (c' + 1) (c + η + 1) / (1 - γ)) * r +
      (γ ^ (c + 1) / (1 - γ) + (1 + γ) * γ ^ (c + 1) / (1 - γ) ^ 2 +
        4 * K_val * γ ^ (c + 1) / (1 - γ) ^ 2 + γ ^ (c + η + 1) / (1 - γ)) * r ≤
      (w * γ ^ (c' - c + 1) + γ ^ 2 + γ ^ (η + 1) +
          (A_cst + γ + (A_cst + 1) * γ ^ 2) / (1 - γ)) * (γ ^ ((c : ℤ) - 1) / (1 - γ)) * r := by
  have h1m : 0 < 1 - γ := sub_pos.2 hγ1; have hA0 : 0 ≤ A_cst := by linarith
  rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hr
  rcases eq_or_lt_of_le hγ0 with rfl | hpos
  · rw [Nat.succ_min_succ]; simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, add_zero]
    exact mul_nonneg (add_nonneg (by positivity) (div_nonneg (by linarith) h1m.le))
      (div_nonneg (zpow_nonneg (le_refl 0) _) h1m.le)
  · have hcore (w₂ : ℝ) (hw₂ : w₂ = 1 ∨ (w₂ = 2 ∧ 2 ≤ A_cst)) :
        γ ^ (c + 1) / (1 - γ) + (1 + γ) * γ ^ (c + 1) / (1 - γ) ^ 2 +
          4 * K_val * γ ^ (c + 1) / (1 - γ) ^ 2 + w₂ * (γ ^ (c + η + 1) / (1 - γ)) ≤
        (γ ^ 2 + γ ^ (η + 1) + (A_cst + γ + (A_cst + 1) * γ ^ 2) / (1 - γ)) *
          (γ ^ ((c : ℤ) - 1) / (1 - γ)) := by
      have hp0 := pow_le_zpow hpos c 0; have hpη := pow_le_zpow hpos c η
      rw [Nat.add_zero] at hp0
      have hw₂_nn : 0 ≤ w₂ := by rcases hw₂ with rfl | ⟨rfl, _⟩ <;> norm_num
      have hstep : γ ^ (c + 1) / (1 - γ) + (1 + γ) * γ ^ (c + 1) / (1 - γ) ^ 2 +
          4 * K_val * γ ^ (c + 1) / (1 - γ) ^ 2 + w₂ * (γ ^ (c + η + 1) / (1 - γ)) ≤
          (γ ^ 2 * (1 - γ) + (1 + γ) * γ ^ 2 + 4 * K_val * γ ^ 2 + w₂ * γ ^ (η + 2) * (1 - γ)) *
            (γ ^ ((c : ℤ) - 1) / (1 - γ) ^ 2) := by
        have hL : γ ^ (c + 1) / (1 - γ) + (1 + γ) * γ ^ (c + 1) / (1 - γ) ^ 2 +
            4 * K_val * γ ^ (c + 1) / (1 - γ) ^ 2 + w₂ * (γ ^ (c + η + 1) / (1 - γ)) =
            (((1 - γ) + (1 + γ) + 4 * K_val) * γ ^ (c + 1) + w₂ * (1 - γ) * γ ^ (c + η + 1)) /
              (1 - γ) ^ 2 := by field_simp [h1m.ne']
        rw [hL, show (γ ^ 2 * (1 - γ) + (1 + γ) * γ ^ 2 + 4 * K_val * γ ^ 2 +
            w₂ * γ ^ (η + 2) * (1 - γ)) * (γ ^ ((c : ℤ) - 1) / (1 - γ) ^ 2) =
          (((1 - γ) + (1 + γ) + 4 * K_val) * (γ ^ 2 * γ ^ ((c : ℤ) - 1)) +
            w₂ * (1 - γ) * (γ ^ (η + 2) * γ ^ ((c : ℤ) - 1))) / (1 - γ) ^ 2 by ring]
        exact div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left hp0 (by linarith))
          (mul_le_mul_of_nonneg_left hpη (mul_nonneg hw₂_nn h1m.le))) (sq_pos_of_pos h1m).le
      have hR : (γ ^ 2 + γ ^ (η + 1) + (A_cst + γ + (A_cst + 1) * γ ^ 2) / (1 - γ)) *
          (γ ^ ((c : ℤ) - 1) / (1 - γ)) =
          (γ ^ 2 * (1 - γ) + γ ^ (η + 1) * (1 - γ) + (A_cst + γ + (A_cst + 1) * γ ^ 2)) *
            (γ ^ ((c : ℤ) - 1) / (1 - γ) ^ 2) := by field_simp [h1m.ne']
      rw [hR]; refine hstep.trans (mul_le_mul_of_nonneg_right ?_
        (div_nonneg (zpow_nonneg hγ0 _) (sq_pos_of_pos h1m).le))
      have h3 : γ ^ 3 ≤ γ := by nlinarith [pow_le_one₀ hγ0 hγ1.le (n := 2)]
      rcases hw₂ with rfl | ⟨rfl, hA2⟩
      · have hη := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ0 hγ1.le
          (by omega : η + 1 ≤ η + 2)) h1m.le
        nlinarith [mul_le_mul hKA (by nlinarith : 2 * γ ^ 2 ≤ 1 + γ ^ 2) (by positivity) hA0]
      · have hη2 := mul_le_mul_of_nonneg_right (pow_le_one₀ hγ0 hγ1.le (n := η + 2)) h1m.le
        have hη0 : 0 ≤ γ ^ (η + 1) * (1 - γ) := mul_nonneg (pow_nonneg hγ0 _) h1m.le
        have hA_slack : 2 * (1 - γ) ≤ A_cst * (1 - γ ^ 2) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hKA (sq_nonneg γ)]
    rcases hw with rfl | ⟨rfl, hK1⟩
    · simpa using hcore 1 (Or.inl rfl)
    · have hsplit : (γ ^ (c' - c + 1) + γ ^ 2 + γ ^ (η + 1) +
          (A_cst + γ + (A_cst + 1) * γ ^ 2) / (1 - γ)) * (γ ^ ((c : ℤ) - 1) / (1 - γ)) =
          γ ^ (c' - c + 1) * (γ ^ ((c : ℤ) - 1) / (1 - γ)) +
          (γ ^ 2 + γ ^ (η + 1) + (A_cst + γ + (A_cst + 1) * γ ^ 2) / (1 - γ)) *
            (γ ^ ((c : ℤ) - 1) / (1 - γ)) := by ring
      by_cases hle : c' ≤ c + η
      · rw [min_eq_left (Nat.succ_le_succ hle), one_mul, one_mul, hsplit]
        have h1 : γ ^ (c' + 1) / (1 - γ) ≤ γ ^ (c' - c + 1) * (γ ^ ((c : ℤ) - 1) / (1 - γ)) := by
          have hp : γ ^ (c' + 1) ≤ γ ^ (c' - c + 1) * γ ^ ((c : ℤ) - 1) := by
            rcases c with _ | m
            · simp only [Nat.sub_zero, Nat.cast_zero, zero_sub, zpow_neg_one]
              exact le_mul_of_one_le_right (pow_nonneg hγ0 _) (one_le_inv₀ hpos |>.2 hγ1.le)
            · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast, ← pow_add,
                show c' - (m + 1) + 1 + m = c' by omega]
              exact pow_le_pow_of_le_one hγ0 hγ1.le (Nat.le_succ c')
          exact (div_le_div_of_nonneg_right hp h1m.le).trans_eq (by ring)
        simp only [Nat.succ_eq_add_one]; linarith [hcore 1 (Or.inl rfl)]
      · push Not at hle; rw [min_eq_right (Nat.succ_le_succ hle.le), one_mul, one_mul, hsplit]
        have hc'_nn : 0 ≤ γ ^ (c' - c + 1) * (γ ^ ((c : ℤ) - 1) / (1 - γ)) := by positivity
        simp only [Nat.succ_eq_add_one]; linarith [hcore 2 (Or.inr ⟨rfl, by linarith⟩)]
/-- Theorem 2 — Standard (`\label{extract_bound}`, `main.tex:328-333`, `appendix.tex:491-541`):
extraction closeness guarantee with the exact $n$-independent constant $4$ for any Consistent
Performance Policy and any `IsDisjointBeliefExtraction` strategy. -/
theorem abs_cutoffJointValue_sub_extractedPolicy_le_of_disjoint (S : StandardLIMDP N X Y A)
    {V_exec ξ : ℝ} (hRV : S.R ≤ V_exec) (hξ : 0 ≤ ξ) (η : ℕ) {π : PCH N X Y A}
    (hcons : CPP S° (V_exec + ξ) (vB V_exec S.R + η) π) {ρ : ES N X Y (V_exec + ξ)}
    (hρ : IsValidExtraction V_exec (V_exec + ξ) A ρ)
    (hdisj : IsDisjointBeliefExtraction V_exec (V_exec + ξ) A ρ) (s : JS X Y) :
    |cJV S° (V_exec + ξ) π (vB V_exec S.R + η) 0 s (dP (V_exec + ξ) s) -
        S°.nonMarkovValue (extractedPolicy V_exec (π 0) ρ) s| ≤
      (S.γ ^ 2 + S.γ ^ (η + 1) + (4 + S.γ + 5 * S.γ ^ 2) / (1 - S.γ)) *
        (S.γ ^ ((vB V_exec S.R : ℤ) - 1) / (1 - S.γ)) * S°.tildeR := by
  have hsh := S.abs_cutoffJointValue_sub_extractedPolicy_sharp hRV (by linarith) η hcons hρ
    zero_le_one (S.belief_sum_le_of_disjoint hdisj) s
  have halg := algebraic_combined_bound S.γ_nonneg S.γ_lt_one (K_val := 1) (A_cst := 4)
    zero_le_one (by norm_num) (Or.inl rfl) S°.tildeR_nonneg
    (le_rfl : vB V_exec S.R ≤ vB V_exec S.R) η
  simp only [zero_mul, zero_add] at halg; exact hsh.trans (halg.trans_eq (by ring))
/-- Theorem 2 — Standard (`\label{extract_bound}`, `main.tex:328-333`,
`## Formalization Notes` Item 2): extraction closeness guarantee for arbitrary `IsValidExtraction`
strategies with factor $2 |\mathcal N|$. -/
theorem abs_cutoffJointValue_sub_extractedPolicy_le (S : StandardLIMDP N X Y A) {V_exec ξ : ℝ}
    (hRV : S.R ≤ V_exec) (hξ : 0 ≤ ξ) (η : ℕ) {π : PCH N X Y A}
    (hcons : CPP S° (V_exec + ξ) (vB V_exec S.R + η) π) {ρ : ES N X Y (V_exec + ξ)}
    (hρ : IsValidExtraction V_exec (V_exec + ξ) A ρ) (s : JS X Y) :
    |cJV S° (V_exec + ξ) π (vB V_exec S.R + η) 0 s (dP (V_exec + ξ) s) -
        S°.nonMarkovValue (extractedPolicy V_exec (π 0) ρ) s| ≤
      (S.γ ^ 2 + S.γ ^ (η + 1) +
          (2 * (Fintype.card N : ℝ) + S.γ + (2 * (Fintype.card N : ℝ) + 1) * S.γ ^ 2) / (1 - S.γ)) *
        (S.γ ^ ((vB V_exec S.R : ℤ) - 1) / (1 - S.γ)) * S°.tildeR := by
  have hsh := S.abs_cutoffJointValue_sub_extractedPolicy_sharp hRV (by linarith) η hcons hρ
    (Nat.cast_nonneg _) (S.belief_sum_le_card ρ) s
  have halg := algebraic_combined_bound S.γ_nonneg S.γ_lt_one (K_val := (Fintype.card N : ℝ))
    (A_cst := 2 * (Fintype.card N : ℝ)) (Nat.cast_nonneg _) le_rfl (Or.inl rfl) S°.tildeR_nonneg
    (le_rfl : vB V_exec S.R ≤ vB V_exec S.R) η
  simp only [zero_mul, zero_add] at halg; exact hsh.trans halg
private lemma optJointValue_sub_cutoffOpt_le (S : StandardLIMDP N X Y A) {V_comp : ℝ}
    (hRV : S.R ≤ V_comp) (H : ℕ) (s : JS X Y) :
    S°.optJointValue s - cJV S° V_comp (S°.optCutoffPolicy V_comp H) H 0 s (dP V_comp s) ≤
      S.γ ^ min (vB V_comp S.R + 1) (H + 1) / (1 - S.γ) * S°.tildeR := by
  let P₀ := dP V_comp s
  have hopt_ge : S.cutoffStationaryValue V_comp S°.optJointPolicy H s ≤
      cJV S° V_comp (S°.optCutoffPolicy V_comp H) H 0 s P₀ := by
    rw [S.cutoffStationaryValue_def, S°.cutoffJointValue_def, S°.cutoffValue_def,
      S°.cutoffSubValue_def, S°.cutoffSubValue_def]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [S°.cutoffStepsVal_eq_sum_coarse V_comp _ 0 (H + 1) _ le_rfl P₀,
      S°.cutoffStepsVal_eq_sum_coarse V_comp _ 0 (H + 1) _ le_rfl P₀]
    refine sum_le_sum fun p _ ↦ ?_
    have h2 := S°.cutoffGroupValue_optCutoffPolicy_of_mem_parts V_comp (Nat.zero_le H)
      (rSt univ s) p.2
    rw [S°.cutoffGroupValue_def, S°.cutoffSubValue_def] at h2
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h2
    linarith [S°.cutoffGroupValue_le_opt_of_mem_parts V_comp S°.optJointPolicy.toCutoff p.2 P₀
      0 (H + 1) (rSt univ s)]
  have hsame := (abs_le.1 (S.abs_stationaryValue_sub_cutoffStationaryValue_le_min hRV
    S°.optJointPolicy H s)).2
  rw [S°.stationaryValue_optJointPolicy] at hsame; linarith
private lemma optJointValue_sub_optExtractedPolicy_of_factor (S : StandardLIMDP N X Y A)
    {V_exec ξ : ℝ} (hRV : S.R ≤ V_exec) (hξ : 0 ≤ ξ) (η : ℕ) {ρ : ES N X Y (V_exec + ξ)}
    (hρ : IsValidExtraction V_exec (V_exec + ξ) A ρ) {K_val A_cst : ℝ} (hK1 : 1 ≤ K_val)
    (hKA : 2 * K_val ≤ A_cst)
    (hbelief_sum : ∀ (t : ℕ) (τ : TP N X Y A t),
      ∑ z ∈ (dP V_exec τ.currentState).parts.attach, ∑ b : CGS N X Y (V_exec + ξ),
        (ρ z.1 (infoHistory V_exec τ z.1) (rSt z.1 τ.currentState) b).toReal * S°.tildeRSub b.p ≤
          K_val * S°.tildeR) (s : JS X Y) :
    let c := vB V_exec S.R; let c' := vB (V_exec + ξ) S.R
    S°.optJointValue s - S°.nonMarkovValue (S°.optExtractedPolicy V_exec ξ η ρ) s ≤
      (S.γ ^ (c' - c + 1) + S.γ ^ 2 + S.γ ^ (η + 1) +
          (A_cst + S.γ + (A_cst + 1) * S.γ ^ 2) / (1 - S.γ)) *
        (S.γ ^ ((c : ℤ) - 1) / (1 - S.γ)) * S°.tildeR := by
  intro c c'; have hV : V_exec ≤ V_exec + ξ := by linarith
  have hcons := S°.isConsistentPerformancePolicy_optCutoffPolicy (V_exec + ξ) (c + η)
  have h1 := S.optJointValue_sub_cutoffOpt_le (hRV.trans hV) (c + η) s
  have h2 := (abs_le.1 (S.abs_cutoffJointValue_sub_extractedPolicy_sharp hRV hV η hcons hρ
    (zero_le_one.trans hK1) hbelief_sum s)).2
  rw [S°.optExtractedPolicy_def, S.toGeneralizedLIMDP_R]
  have halg := algebraic_combined_bound S.γ_nonneg S.γ_lt_one (zero_le_one.trans hK1) hKA
    (Or.inr ⟨rfl, hK1⟩) S°.tildeR_nonneg (visBuffer_mono (R := S.R) hV) η
  simp only [one_mul] at halg; linarith
/-- Theorem 1 — Standard (`\label{extract_opt_bound}`, `main.tex:319-324`, `appendix.tex:478-490`):
near-optimality for `optExtractedPolicy` with constant $4$ under `IsDisjointBeliefExtraction`. -/
theorem optJointValue_sub_optExtractedPolicy_le_of_disjoint (S : StandardLIMDP N X Y A)
    {V_exec ξ : ℝ} (hRV : S.R ≤ V_exec) (hξ : 0 ≤ ξ) (η : ℕ) {ρ : ES N X Y (V_exec + ξ)}
    (hρ : IsValidExtraction V_exec (V_exec + ξ) A ρ)
    (hdisj : IsDisjointBeliefExtraction V_exec (V_exec + ξ) A ρ) (s : JS X Y) :
    let c := vB V_exec S.R; let c' := vB (V_exec + ξ) S.R
    S°.optJointValue s - S°.nonMarkovValue (S°.optExtractedPolicy V_exec ξ η ρ) s ≤
      (S.γ ^ (c' - c + 1) + S.γ ^ 2 + S.γ ^ (η + 1) + (4 + S.γ + 5 * S.γ ^ 2) / (1 - S.γ)) *
        (S.γ ^ ((c : ℤ) - 1) / (1 - S.γ)) * S°.tildeR :=
  (S.optJointValue_sub_optExtractedPolicy_of_factor hRV hξ η hρ (K_val := 1) (A_cst := 4)
    le_rfl (by norm_num) (S.belief_sum_le_of_disjoint hdisj) s).trans_eq (by ring)
/-- Theorem 1 specialized to `trivialExtraction` (`main.tex:281, 291`). -/
theorem optJointValue_sub_optExtractedPolicy_trivialExtraction_le (S : StandardLIMDP N X Y A)
    {V_exec ξ : ℝ} (hRV : S.R ≤ V_exec) (hξ : 0 ≤ ξ) (η : ℕ) (s : JS X Y) :
    let c := vB V_exec S.R; let c' := vB (V_exec + ξ) S.R
    S°.optJointValue s -
        S°.nonMarkovValue (S°.optExtractedPolicy V_exec ξ η (trivialExtraction (V_exec + ξ))) s ≤
      (S.γ ^ (c' - c + 1) + S.γ ^ 2 + S.γ ^ (η + 1) + (4 + S.γ + 5 * S.γ ^ 2) / (1 - S.γ)) *
        (S.γ ^ ((c : ℤ) - 1) / (1 - S.γ)) * S°.tildeR :=
  S.optJointValue_sub_optExtractedPolicy_le_of_disjoint hRV hξ η
    (isValidExtraction_trivialExtraction (by linarith) A)
    (isDisjointBeliefExtraction_trivialExtraction (by linarith) A) s
/-- Theorem 1 specialized to `trivialExtendedPolicy` (`main.tex:281, 291`, Figure 2). -/
theorem optJointValue_sub_trivialExtendedPolicy_le (S : StandardLIMDP N X Y A)
    {V_exec ξ : ℝ} (hRV : S.R ≤ V_exec) (hξ : 0 ≤ ξ) (η : ℕ) (s : JS X Y) :
    let c := vB V_exec S.R; let c' := vB (V_exec + ξ) S.R
    S°.optJointValue s - S°.nonMarkovValue (S°.trivialExtendedPolicy V_exec ξ η) s ≤
      (S.γ ^ (c' - c + 1) + S.γ ^ 2 + S.γ ^ (η + 1) + (4 + S.γ + 5 * S.γ ^ 2) / (1 - S.γ)) *
        (S.γ ^ ((c : ℤ) - 1) / (1 - S.γ)) * S°.tildeR := by
  rw [S°.trivialExtendedPolicy_def]
  exact S.optJointValue_sub_optExtractedPolicy_trivialExtraction_le hRV hξ η s
/-- Theorem 1 — Standard (`\label{extract_opt_bound}`, `main.tex:319-324`,
`## Formalization Notes` Item 2): near-optimality for arbitrary `IsValidExtraction` strategies with
factor $2 |\mathcal N|$. -/
theorem optJointValue_sub_optExtractedPolicy_le (S : StandardLIMDP N X Y A) {V_exec ξ : ℝ}
    (hRV : S.R ≤ V_exec) (hξ : 0 ≤ ξ) (η : ℕ) {ρ : ES N X Y (V_exec + ξ)}
    (hρ : IsValidExtraction V_exec (V_exec + ξ) A ρ) (s : JS X Y) :
    let c := vB V_exec S.R; let c' := vB (V_exec + ξ) S.R
    S°.optJointValue s - S°.nonMarkovValue (S°.optExtractedPolicy V_exec ξ η ρ) s ≤
      (S.γ ^ (c' - c + 1) + S.γ ^ 2 + S.γ ^ (η + 1) +
          (2 * (Fintype.card N : ℝ) + S.γ + (2 * (Fintype.card N : ℝ) + 1) * S.γ ^ 2) / (1 - S.γ)) *
        (S.γ ^ ((c : ℤ) - 1) / (1 - S.γ)) * S°.tildeR := by
  intro c c'; by_cases hN : Fintype.card N = 0
  · have : IsEmpty N := Fintype.card_eq_zero_iff.1 hN
    have hr0 : S°.tildeR = 0 := by simp [S°.tildeR_def]
    have hopt0 : |S°.optJointValue s| ≤ 0 := by
      rw [← S°.stationaryValue_optJointPolicy, ← S°.nonMarkovValue_ofStationary]
      simpa [hr0] using S°.abs_nonMarkovValue_le _ s
    have hex0 : |S°.nonMarkovValue (S°.optExtractedPolicy V_exec ξ η ρ) s| ≤ 0 := by
      simpa [hr0] using S°.abs_nonMarkovValue_le _ s
    rw [hr0, mul_zero]; linarith [abs_le.1 hopt0, abs_le.1 hex0]
  · exact S.optJointValue_sub_optExtractedPolicy_of_factor hRV hξ η hρ
      (by exact_mod_cast Nat.pos_of_ne_zero hN) le_rfl (S.belief_sum_le_card ρ) s
end Theorems1And2
end StandardLIMDP

local instance instNonemptyChebyshevGrid6Std : Nonempty (ChebyshevGrid 6) := ⟨⟨0, 0⟩⟩

private def stdGridStep6 (p : ChebyshevGrid 6) : ChebyshevGrid 6 :=
  if h : p.fst.1 + 1 < 6 then ⟨⟨p.fst.1 + 1, h⟩, p.snd⟩ else p

/-- Concrete 3-agent Standard LIMDP on `ChebyshevGrid 6` ($R = 1$, $\gamma = 1 / 2$). -/
def collisionStdGridLIMDP :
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
  indepKernel _ s_i a_i := if a_i = 1 then PMF.pure (stdGridStep6 s_i.1, ()) else PMF.pure s_i
  speed_limit _ s_i a_i s'_i hd := by
    split_ifs with ha <;> rw [PMF.pure_apply] <;> split_ifs with heq <;> try rfl
    · subst heq; rw [stateDist_apply] at hd; refine (not_le_of_gt hd ?_).elim
      dsimp [stdGridStep6]; split_ifs <;> simp [dist_chebyshevGrid_eq, sub_self]
    · have hs := stateDist_self s_i; subst heq; linarith

/-- Concrete 3-agent `ChebyshevGrid 6` witness jointly inhabiting all hypotheses of Theorems 1
and 2 (`IsDisjointBeliefExtraction` constant-$4$ and arbitrary-extraction $2 |\mathcal N|$
bounds). -/
theorem exists_nondegenerate_standardLIMDP_witness :
    let S := collisionStdGridLIMDP; let V_exec : ℝ := 3; let ξ : ℝ := 2; let η : ℕ := 1
    let W := V_exec + ξ; let c := vB V_exec S.R; let c' := vB W S.R
    let ρ := trivialExtraction (N := Fin 3) (X := ChebyshevGrid 6) (Y := fun _ ↦ Unit) W
    let π_comp := S°.optCutoffPolicy W (c + η); let E := S.γ ^ ((c : ℤ) - 1) / (1 - S.γ)
    let B₄ := S.γ ^ 2 + S.γ ^ (η + 1) + (4 + S.γ + 5 * S.γ ^ 2) / (1 - S.γ)
    let Bn := S.γ ^ 2 + S.γ ^ (η + 1) + (2 * (Fintype.card (Fin 3) : ℝ) + S.γ +
      (2 * (Fintype.card (Fin 3) : ℝ) + 1) * S.γ ^ 2) / (1 - S.γ)
    Fintype.card (Fin 3) = 3 ∧ S.R < V_exec ∧ 0 < ξ ∧ c = 1 ∧ c' = 2 ∧ 0 < S°.tildeR ∧
    S.indepKernel ⟨0, by decide⟩ (⟨0, 0⟩, ()) 1 ≠
      S.indepKernel ⟨0, by decide⟩ (⟨0, 0⟩, ()) 0 ∧
    S°.IsConsistentPerformancePolicy W (c + η) π_comp ∧
    IsValidExtraction V_exec W (fun _ ↦ Fin 2) ρ ∧
    IsDisjointBeliefExtraction V_exec W (fun _ ↦ Fin 2) ρ ∧
    (∀ s, |cJV S° W π_comp (c + η) 0 s (dP W s) -
        S°.nonMarkovValue (extractedPolicy V_exec (π_comp 0) ρ) s| ≤ B₄ * E * S°.tildeR) ∧
    (∀ s, |cJV S° W π_comp (c + η) 0 s (dP W s) -
        S°.nonMarkovValue (extractedPolicy V_exec (π_comp 0) ρ) s| ≤ Bn * E * S°.tildeR) ∧
    (∀ s, S°.optJointValue s - S°.nonMarkovValue (S°.trivialExtendedPolicy V_exec ξ η) s ≤
      (S.γ ^ (c' - c + 1) + B₄) * E * S°.tildeR) ∧
    (∀ s, S°.optJointValue s - S°.nonMarkovValue (S°.optExtractedPolicy V_exec ξ η ρ) s ≤
      (S.γ ^ (c' - c + 1) + Bn) * E * S°.tildeR) := by
  intro S V_exec ξ η W c c' ρ π_comp E B₄ Bn
  have hξ : 0 ≤ ξ := by norm_num [ξ]
  have hRV : S.R ≤ V_exec := by norm_num [S, collisionStdGridLIMDP, V_exec]
  let p₀ : ChebyshevGrid 6 := ⟨0, 0⟩
  have htilde : 0 < S°.tildeR := by
    have h1 : (1 : ℝ) ≤ S°.pairRewardMax 0 0 := by
      simpa [S, collisionStdGridLIMDP] using S°.abs_pairReward_le 0 0 (p₀, ()) 0 (p₀, ()) 0
    rw [S°.tildeR_def]
    linarith [(single_le_sum (fun j _ ↦ S°.pairRewardMax_nonneg 0 j) (mem_univ 0)).trans
      (single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ S°.pairRewardMax_nonneg i j) (mem_univ 0))]
  have hcons := S°.isConsistentPerformancePolicy_optCutoffPolicy W (c + η)
  have hρ := isValidExtraction_trivialExtraction (N := Fin 3) (X := ChebyshevGrid 6)
    (Y := fun _ ↦ Unit) (by linarith : V_exec ≤ W) (fun _ ↦ Fin 2)
  have hdisj := isDisjointBeliefExtraction_trivialExtraction (N := Fin 3) (X := ChebyshevGrid 6)
    (Y := fun _ ↦ Unit) (by linarith : V_exec ≤ W) (fun _ ↦ Fin 2)
  refine ⟨by decide, by norm_num [S, collisionStdGridLIMDP, V_exec], by norm_num [ξ],
    by norm_num [c, visBuffer_def, S, collisionStdGridLIMDP, V_exec],
    by norm_num [c', W, visBuffer_def, S, collisionStdGridLIMDP, V_exec, ξ], htilde,
    fun heq ↦ ?_, hcons, hρ, hdisj,
    fun s ↦ S.abs_cutoffJointValue_sub_extractedPolicy_le_of_disjoint hRV hξ η hcons hρ hdisj s,
    fun s ↦ S.abs_cutoffJointValue_sub_extractedPolicy_le hRV hξ η hcons hρ s,
    fun s ↦ (S.optJointValue_sub_trivialExtendedPolicy_le hRV hξ η s).trans_eq
      (by dsimp only [B₄, E, W, c, c']; ring),
    fun s ↦ (S.optJointValue_sub_optExtractedPolicy_le hRV hξ η hρ s).trans_eq
      (by dsimp only [Bn, E, W, c, c']; ring)⟩
  have hval := congrArg (fun ν ↦ ν (p₀, ())) heq; dsimp only [S, collisionStdGridLIMDP] at hval
  have hne : (p₀, ()) ≠ (stdGridStep6 p₀, ()) := fun h ↦ by
    have hf := congrArg (fun x ↦ x.1.fst.1) h; dsimp [p₀, stdGridStep6] at hf; omega
  have h11 : (if (1 : Fin 2) = 1 then PMF.pure (stdGridStep6 p₀, ()) else PMF.pure (p₀, ()))
      (p₀, ()) = PMF.pure (stdGridStep6 p₀, ()) (p₀, ()) := by simp
  have h01 : (if (0 : Fin 2) = 1 then PMF.pure (stdGridStep6 p₀, ()) else PMF.pure (p₀, ()))
      (p₀, ()) = PMF.pure (p₀, ()) (p₀, ()) := by simp
  rw [h11, h01, PMF.pure_apply_of_ne _ _ hne, PMF.pure_apply_self] at hval
  exact zero_ne_one hval

end Papers.arxiv_2506_04215
