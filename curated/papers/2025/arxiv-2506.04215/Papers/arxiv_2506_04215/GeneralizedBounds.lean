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

/-! # Generalized LIMDP Extraction Performance Bounds
Near-optimality and value-closeness bounds for the Extended Cutoff Policy Class in Generalized
LIMDPs (`arXiv:2506.04215v1`, Section 3.2, Appendix F.2) under standard Lean axioms: Lemma 12,
Corollary 13, Lemma 15, Theorem 16 (`## Formalization Notes` Item 3), Theorems 1 & 2, and
`collisionGridLIMDP`.
-/
public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Finset ProbabilityTheory
namespace Papers.arxiv_2506_04215
local notation "Fp" => Finpartition
local notation "rGS" => restrictGroupState
local notation "rGA" => restrictGroupAction
local notation "rS" => restrictState
local notation "gDP" => groupDistPartition
local notation "dP" => distPartition
local notation "cNP" => cutoffNextPartition
local notation "iGDP" => iterGroupDistPartition
local notation "vB" => visBuffer
local notation "cSV" => GeneralizedLIMDP.cutoffStepsVal
local notation "cVal" => GeneralizedLIMDP.cutoffValue
local notation "cGV" => GeneralizedLIMDP.cutoffGroupValue
local notation "cMGV" => GeneralizedLIMDP.cutoffMismatchGroupValue
local notation "cJV" => GeneralizedLIMDP.cutoffJointValue
local notation "sTr" => GeneralizedLIMDP.subgroupTransition
local notation "ICPP" => GeneralizedLIMDP.IsConsistentPerformancePolicy
local notation "IGLMT" => IsGroupLocalMovementTraj
local notation "PCH" => ProperCutoffHorizon
local notation "IVE" => IsValidExtraction
local notation "exP" => extractedPolicy
local notation "mmnl" => mul_le_mul_of_nonneg_left
local notation "mmnr" => mul_le_mul_of_nonneg_right
local notation "ddnr" => div_le_div_of_nonneg_right
local notation "pcl" => part_closed_iff_le_splitPartition
local notation "ssd" => sum_sub_distrib
private lemma pmf_sup_le {α : Type*} [Fintype α] (ν : PMF α) {f : α → ℝ} {B : ℝ}
    (hf : ∀ a ∈ ν.support, |f a| ≤ B) : |∑ a : α, (ν a).toReal * f a| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ ↦ (?_ : _ ≤ (ν a).toReal * B)).trans_eq
    (by rw [← sum_mul, PMF.sum_toReal_eq_one, one_mul])); by_cases ha : a ∈ ν.support
  · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]; exact mmnl (hf a ha) ENNReal.toReal_nonneg
  · simp [not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 ha)]
private lemma pmf_le {α : Type*} [Fintype α] (ν : PMF α) {f : α → ℝ} {B : ℝ} (hf : ∀ a, |f a| ≤ B) :
    |∑ a : α, (ν a).toReal * f a| ≤ B := pmf_sup_le ν fun a _ ↦ hf a
private lemma tsum_tele_le {γ B E₁ E₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r u w : ℕ → ℝ}
    (hr : Summable fun t ↦ γ ^ t * r t) (hu : ∀ t, |u t| ≤ B)
    (h1 : ∀ t, |r t - (u t - γ * w t)| ≤ E₁) (h2 : ∀ t, |w t - u (t + 1)| ≤ E₂) :
    |(∑' t, γ ^ t * r t) - u 0| ≤ (E₁ + γ * E₂) / (1 - γ) := by
  have hg := summable_geometric_of_lt_one hγ₀ hγ₁
  have hsu : Summable fun t : ℕ ↦ γ ^ t * u t := Summable.of_norm_bounded (hg.mul_right B) fun t ↦
    by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
       exact mmnl (hu t) (pow_nonneg hγ₀ t)
  have hfn : (fun t : ℕ ↦ γ ^ t * (u t - γ * u (t + 1))) = fun t ↦ γ ^ t * u t - γ ^ (t + 1) *
      u (t + 1) := funext fun _ ↦ by rw [pow_succ']; ring
  have hsu1 := (summable_nat_add_iff 1).2 hsu; have hst := hfn ▸ hsu.sub hsu1
  have htele : ∑' t : ℕ, γ ^ t * (u t - γ * u (t + 1)) = u 0 := by
    rw [hfn, hsu.tsum_sub hsu1, hsu.tsum_eq_zero_add]; simp
  rw [← htele, ← hr.tsum_sub hst, ← Real.norm_eq_abs]; simp_rw [← mul_sub]
  refine (tsum_of_norm_bounded (hg.mul_right (E₁ + γ * E₂)).hasSum fun t ↦ ?_).trans_eq
    (by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁]; ring)
  have hp := pow_nonneg hγ₀ t; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]; refine mmnl ?_ hp
  have ht := abs_sub_le (r t) (u t - γ * w t) (u t - γ * u (t + 1))
  rw [show (u t - γ * w t) - (u t - γ * u (t + 1)) = γ * (u (t + 1) - w t) by ring, abs_mul,
    abs_of_nonneg hγ₀, abs_sub_comm (u (t + 1))] at ht; linarith [h1 t, mmnl (h2 t) hγ₀]
private lemma pow_le_zpow {γ : ℝ} (hγ₀ : 0 ≤ γ) (c d : ℕ) :
    γ ^ (c + d + 1) ≤ γ ^ (d + 2) * γ ^ ((c : ℤ) - 1) := by
  rcases eq_or_lt_of_le hγ₀ with h0 | hpos; · rw [← h0, zero_pow (Nat.succ_ne_zero _)]; positivity
  · exact (by rw [← zpow_natCast γ, ← zpow_natCast γ, ← zpow_add₀ hpos.ne']; congr 1; omega :
      γ ^ (c + d + 1) = γ ^ (d + 2) * γ ^ ((c : ℤ) - 1)).le
private def shT2 (γ n : ℝ) (c η : ℕ) : ℝ := 2 * γ ^ (c + 1) / (1 - γ) + 2 * (1 + γ) * γ ^ (c + 1) /
  (1 - γ) ^ 2 + 8 * n * γ ^ (c + 1) / (1 - γ) ^ 2 + γ ^ (c + η + 1) / (1 - γ)
private def betaGen (γ n : ℝ) (η : ℕ) : ℝ :=
  2 * γ ^ 2 + γ ^ (η + 1) + (2 * γ * (1 + γ) + 4 * n * (1 + γ ^ 2)) / (1 - γ)
private lemma shT2_le {γ n : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hn : 0 ≤ n) (c η : ℕ) :
    shT2 γ n c η ≤ (2 * γ ^ 2 + γ ^ (η + 2) + (2 * γ ^ 2 * (1 + γ) + 8 * n * γ ^ 2) / (1 - γ)) *
      (γ ^ ((c : ℤ) - 1) / (1 - γ)) := by
  have h1m : 0 < 1 - γ := sub_pos.2 hγ₁; dsimp [shT2]
  have hc1 : γ ^ (c + 1) ≤ γ ^ 2 * γ ^ ((c : ℤ) - 1) := (by simpa using pow_le_zpow hγ₀ c 0)
  have t2 := ddnr (mmnl hc1 (by positivity : 0 ≤ 2 * (1 + γ))) (sq_nonneg (1 - γ))
  have t3 := ddnr (mmnl hc1 (by positivity : 0 ≤ 8 * n)) (sq_nonneg (1 - γ))
  exact (add_le_add (add_le_add (add_le_add (ddnr (mmnl hc1 zero_le_two) h1m.le) t2) t3)
    (ddnr (pow_le_zpow hγ₀ c η) h1m.le)).trans_eq (by field_simp [h1m.ne']; ring)
private lemma shT2_sub_beta {γ n : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hn : 0 ≤ n) (η : ℕ) :
    2 * γ ^ 2 + γ ^ (η + 2) + (2 * γ ^ 2 * (1 + γ) + 8 * n * γ ^ 2) / (1 - γ) ≤ betaGen γ n η := by
  have h1m : 0 < 1 - γ := sub_pos.2 hγ₁; dsimp [betaGen]
  have h2 : 0 ≤ 4 * n * (1 - γ ^ 2) := mul_nonneg (by positivity) (by nlinarith)
  linarith [pow_le_pow_of_le_one hγ₀ hγ₁.le (by omega : η + 1 ≤ η + 2), ddnr (by
    linarith [show 0 ≤ 2 * γ * (1 - γ) * (1 + γ) by positivity] : 2 * γ ^ 2 * (1 + γ) +
      8 * n * γ ^ 2 ≤ 2 * γ * (1 + γ) + 4 * n * (1 + γ ^ 2)) h1m.le]
private lemma alg2 {γ n R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hn : 0 ≤ n) (hR : 0 ≤ R) (c η : ℕ) :
    shT2 γ n c η * R ≤ betaGen γ n η * (γ ^ ((c : ℤ) - 1) / (1 - γ)) * R :=
  mmnr ((shT2_le hγ₀ hγ₁ hn c η).trans (mmnr (shT2_sub_beta hγ₀ hγ₁ hn η)
    (div_nonneg (zpow_nonneg hγ₀ _) (sub_pos.2 hγ₁).le))) hR
private lemma alg1 {γ n R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hn : 1 ≤ n) (hR : 0 ≤ R) {c c' : ℕ}
    (hcc' : c ≤ c') (η : ℕ) : 2 * γ ^ min (c' + 1) (c + η + 1) / (1 - γ) * R + shT2 γ n c η * R ≤
      (2 * γ ^ (c' - c + 1) + betaGen γ n η) * (γ ^ ((c : ℤ) - 1) / (1 - γ)) * R := by
  have h1m : 0 < 1 - γ := sub_pos.2 hγ₁; let B := γ ^ ((c : ℤ) - 1) / (1 - γ)
  rw [← add_mul]; refine mmnr ?_ hR; let m := min (c' - c) η
  have h1 : 2 * γ ^ min (c' + 1) (c + η + 1) / (1 - γ) ≤ 2 * γ ^ (m + 2) * B := by
    rw [show min (c' + 1) (c + η + 1) = c + m + 1 by dsimp [m]; omega]
    exact (ddnr (mmnl (pow_le_zpow hγ₀ c m) zero_le_two) h1m.le).trans_eq (by dsimp [B]; ring)
  refine (add_le_add h1 (shT2_le hγ₀ hγ₁ (by linarith) c η)).trans ?_; rw [← add_mul]
  refine mmnr ?_ (div_nonneg (zpow_nonneg hγ₀ _) h1m.le); by_cases hc : c' ≤ c + η
  · linarith [pow_le_pow_of_le_one hγ₀ hγ₁.le (by dsimp [m]; omega : c' - c + 1 ≤ m + 2),
      shT2_sub_beta hγ₀ hγ₁ (by linarith : 0 ≤ n) η]
  · dsimp [betaGen]; have hη := pow_le_pow_of_le_one hγ₀ hγ₁.le (by omega : η + 1 ≤ η + 2)
    have hlin : 0 ≤ 4 * (1 - γ) * (n * (1 + γ) - 1) := mul_nonneg (by linarith) (by nlinarith)
    have hdiv := ddnr (by linarith [show 0 ≤ 2 * γ * (1 - γ) * (1 + γ) by positivity] :
      4 * (1 - γ) + (2 * γ ^ 2 * (1 + γ) + 8 * n * γ ^ 2) ≤ 2 * γ * (1 + γ) + 4 * n * (1 + γ ^ 2))
        h1m.le; rw [add_div, mul_div_assoc, div_self h1m.ne', mul_one] at hdiv
    linarith [pow_le_one₀ hγ₀ hγ₁.le (n := m + 2), pow_nonneg hγ₀ (c' - c + 1)]
private lemma pcs_act_top {N X : Type*} [DecidableEq N] {Y A : N → Type*} [∀ i, Finite (A i)]
    (π₀ : ProperCutoffStationary N X Y A) {m : Finset N} (s : GroupState X Y m) :
    π₀.act s (⊤ : Fp m) = π₀ m s := by
  rcases m.eq_empty_or_nonempty with rfl | hm
  · ext a; have h1 := (π₀.act s ⊤).tsum_coe; have h2 := (π₀ ∅ s).tsum_coe; rw [tsum_eq_single a
      fun b hb ↦ (hb (Subsingleton.elim b a)).elim] at h1 h2; exact h1.trans h2.symm
  · obtain ⟨p, hp⟩ := (⊤ : Fp m).parts_nonempty hm.ne_empty
    obtain rfl : p = m := mem_singleton.1 (Finpartition.parts_top_subset m hp)
    have h := map_restrict_partProdPMF (⊤ : Fp p) (fun q hq ↦ π₀ q (rGS ((⊤ : Fp p).subset hq) s))
      hp; rw [← ProperCutoffStationary.act_def] at h; change (π₀.act s ⊤).map id = _ at h
    rwa [PMF.map_id, restrictGroupState_refl] at h
section Helpers
variable {N X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
local notation "GS" => GroupState X Y
private lemma iglmt_const {m : Finset N} (K : ℕ) (s : GS m) : IGLMT m K (fun _ ↦ s) :=
  isGroupLocalMovementTraj_iff.2 fun _ _ _ ↦ (stateDist_self _).trans_le zero_le_one
private lemma iglmt_cons {m : Finset N} {r : ℕ} {s : GS m} {σ : ℕ → GS m}
    (hs' : ∀ i : m, stateDist (s i) (σ 0 i) ≤ 1) (hmov : IGLMT m r σ) :
    IGLMT m (r + 1) (fun v ↦ Nat.casesOn v s σ) := isGroupLocalMovementTraj_iff.2 fun
  | 0, _, i => hs' i | v + 1, _, i => isGroupLocalMovementTraj_iff.1 hmov v (by omega) i
private lemma sDist_bw {p : Finset N} {K : ℕ} {s : ℕ → GS p} (hs : IGLMT p K s) {u t : ℕ}
    (hut : u ≤ t) (ht : t ≤ K) (i j : p) :
    stateDist (s u i) (s u j) ≤ stateDist (s t i) (s t j) + 2 * ((t - u : ℕ) : ℝ) := by
  have hm := stateDist_le_of_isGroupLocalMovementTraj hs (t := u) (δ := t - u) (by omega)
  linarith [Nat.add_sub_of_le hut ▸ hm i, Nat.add_sub_of_le hut ▸ hm j, stateDist_triangle (s u i)
    (s t i) (s u j), stateDist_comm (s t j) (s u j) ▸ stateDist_triangle (s t i) (s t j) (s u j)]
variable [DecidableEq N]
private lemma pcard_le {m : Finset N} (P : Fp m) : P.parts.card ≤ m.card := by
  conv_rhs => rw [← P.biUnion_parts]
  simpa using P.parts.card_le_card_biUnion P.disjoint fun p hp ↦ P.nonempty_of_mem_parts hp
private lemma rest_eq_top {m z : Finset N} {P : Fp m} (hz : z ∈ P.parts) :
    P.restrict (P.subset hz) = ⊤ := le_antisymm le_top fun q hq ↦ by
  obtain rfl : q = z := mem_singleton.1 (Finpartition.parts_top_subset z hq)
  exact ⟨q, mem_erase.2 ⟨P.ne_empty hz, mem_image.2 ⟨q, hz, inter_self q⟩⟩, Subset.rfl⟩
private lemma mem_inf {m p q : Finset N} {A B : Fp m} (hp : p ∈ A.parts) (hq : q ∈ B.parts)
    (hne : (p ∩ q).Nonempty) : p ∩ q ∈ (A ⊓ B).parts := by
  rw [Finpartition.parts_inf, bot_eq_empty, mem_erase, mem_image]
  exact ⟨nonempty_iff_ne_empty.1 hne, (p, q), mem_product.2 ⟨hp, hq⟩, rfl⟩
private lemma gDP_step {R : ℝ} {p : Finset N} {s : GS p} {P : Fp p}
    (hstep : ∀ ⦃i j : N⦄ (hi : i ∈ p) (hj : j ∈ p), stateDist (s ⟨i, hi⟩) (s ⟨j, hj⟩) ≤ R →
      ∃ q ∈ P.parts, i ∈ q ∧ j ∈ q) : gDP R p s ≤ P := by
  have hrel {q} (hq : q ∈ P.parts) {i j} (hr : Relation.EqvGen (DistStepRel R s) i j) :
      i ∈ q ↔ j ∈ q := by induction hr with
    | rel x y hxy =>
      obtain ⟨hx, hy, hd⟩ := distStepRel_iff.1 hxy; obtain ⟨q₀, hq₀, h1, h2⟩ := hstep hx hy hd
      exact ⟨fun hxq ↦ P.eq_of_mem_parts hq hq₀ hxq h1 ▸ h2,
        fun hyq ↦ P.eq_of_mem_parts hq hq₀ hyq h2 ▸ h1⟩
    | refl _ => exact .rfl | symm _ _ _ i => exact i.symm | trans _ _ _ _ _ a b => exact a.trans b
  intro g hg; obtain ⟨i, hi⟩ := (gDP R p s).nonempty_of_mem_parts hg
  obtain ⟨q, hq, hiq⟩ := P.exists_mem ((gDP R p s).subset hg hi)
  exact ⟨q, hq, fun j hj ↦ (hrel hq ((same_part_groupDistPartition_iff hg hi).1 hj).2).1 hiq⟩
private lemma iGDP_cons (W : ℝ) {m : Finset N} (Q : Fp m) (s : GS m) (σ : ℕ → GS m) :
    ∀ u, iGDP W (cNP W Q (σ 0)) σ u = iGDP W Q (fun v ↦ Nat.casesOn v s σ) (u + 1)
  | 0 => by rw [iterGroupDistPartition_zero, iterGroupDistPartition_succ,
      iterGroupDistPartition_zero, cutoffNextPartition_def]
  | u + 1 => by
    have ih := iGDP_cons W Q s σ u; rw [iterGroupDistPartition_succ, iterGroupDistPartition_succ]
    ext p; simp only [Finpartition.mem_bind]
    exact ⟨fun ⟨q, hq, hp⟩ ↦ ⟨q, ih ▸ hq, hp⟩, fun ⟨q, hq, hp⟩ ↦ ⟨q, ih.symm ▸ hq, hp⟩⟩
private lemma iGDP_le_self (W : ℝ) {m : Finset N} (Q : Fp m) (σ : ℕ → GS m) : ∀ u, iGDP W Q σ u ≤ Q
  | 0 => (iterGroupDistPartition_zero W Q σ).le
  | u + 1 => by rw [iterGroupDistPartition_succ, ← cutoffNextPartition_def]; exact
      (cutoffNextPartition_le_self W _ _).trans (iGDP_le_self W Q σ u)
private lemma iGDP_mono (W : ℝ) {m : Finset N} {Q₂ Q₁ : Fp m} (hQ : Q₂ ≤ Q₁) (σ : ℕ → GS m) :
    ∀ u, iGDP W Q₂ σ u ≤ iGDP W Q₁ σ u
  | 0 => by simpa only [iterGroupDistPartition_zero] using hQ
  | u + 1 => by simpa only [iterGroupDistPartition_succ, ← cutoffNextPartition_def] using
      cutoffNextPartition_mono_part W (iGDP_mono W hQ σ u) _
end Helpers
section CoupledDefs
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}
local notation "GS" => GroupState X Y
private lemma cRew_eq (M : GeneralizedLIMDP N X Y A) {m : Finset N} (s : GS m) {Q₁ Q₂ : Fp m}
    (hQ : Q₂ ≤ Q₁) (hR : ∀ q₁ (hq₁ : q₁ ∈ Q₁.parts), gDP M.R q₁ (rGS (Q₁.subset hq₁) s) ≤
      Q₂.restrict (Q₁.subset hq₁)) (a) : M.cutoffReward s Q₁ a = M.cutoffReward s Q₂ a := by
  let f (p : Finset N) : ℝ := if hp : p ⊆ m then M.subgroupReward p (rGS hp s) (rGA hp a) else 0
  rw [M.cutoffReward_eq_sum_parts, M.cutoffReward_eq_sum_parts, show (∑ p ∈ Q₂.parts.attach, _) =
      ∑ p ∈ Q₂.parts, f p from (sum_congr rfl fun p _ ↦ by simp [f, Q₂.subset p.2]).trans
      (sum_attach Q₂.parts f), sum_parts_eq_sum_restrict hQ f]; refine sum_congr rfl fun q₁ _ ↦ ?_
  let hq₁ := Q₁.subset q₁.2; rw [M.subgroupReward_eq_sum_coarse (hR q₁.1 q₁.2),
    ← sum_attach (Q₂.restrict hq₁).parts f]
  exact sum_congr rfl fun q₂ _ ↦ by simp [f, ((Q₂.restrict hq₁).subset q₂.2).trans hq₁]
private lemma cTr_eq [Finite X] [∀ i, Finite (Y i)] (M : GeneralizedLIMDP N X Y A) {m : Finset N}
    (s : GS m) {Q₁ Q₂ : Fp m} (hQ : Q₂ ≤ Q₁) (hR : ∀ q₁ (hq₁ : q₁ ∈ Q₁.parts),
      gDP M.R q₁ (rGS (Q₁.subset hq₁) s) ≤ Q₂.restrict (Q₁.subset hq₁)) (a) :
    M.cutoffStateTransition s Q₁ a = M.cutoffStateTransition s Q₂ a := by
  rw [M.cutoffStateTransition_def, M.cutoffStateTransition_def, ← partProdPMF_restrict_eq hQ]
  exact partProdPMF_congr rfl _ _ fun q₁ hq₁ _ ↦ M.subgroupTransition_eq_coarse (hR q₁ hq₁) ▸
  partProdPMF_congr rfl _ _ fun _ _ _ ↦ by rw [restrictGroupState_trans, restrictGroupAction_trans]
private lemma map_rGS_sTr [Finite X] [∀ i, Finite (Y i)] (M : GeneralizedLIMDP N X Y A) {V : ℝ}
    (hRV : M.R ≤ V) {p z : Finset N} (hz : z ⊆ p) {s_p : GS p} (hz_mem : z ∈ (gDP V p s_p).parts)
    (a_p) : (sTr M p s_p a_p).map (rGS hz) = sTr M z (rGS hz s_p) (rGA hz a_p) := by
  rw [M.subgroupTransition_eq_coarse (groupDistPartition_mono hRV p s_p)]
  have hm := map_restrict_partProdPMF (gDP V p s_p) (Θ := fun i ↦ X × Y i) (fun q hq ↦
    sTr M q (rGS ((gDP V p s_p).subset hq) s_p) (rGA ((gDP V p s_p).subset hq) a_p)) hz_mem
  rwa [show (fun (θ : GS p) (i : z) ↦ θ ⟨i.1, (gDP V p s_p).subset hz_mem i.2⟩) = rGS hz by
    funext θ i; simp] at hm
private def Coupled (M : GeneralizedLIMDP N X Y A) (W : ℝ) (r : ℕ) {m : Finset N} (s : GS m)
    (Q₁ Q₂ : Fp m) : Prop := Q₂ ≤ Q₁ ∧ ∀ (u : ℕ) (σ : ℕ → GS m), σ 0 = s → IGLMT m r σ → u < r →
  ∀ q₁ (hq₁ : q₁ ∈ (iGDP W Q₁ σ u).parts), gDP M.R q₁ (rGS ((iGDP W Q₁ σ u).subset hq₁) (σ u)) ≤
    (iGDP W Q₂ σ u).restrict ((iGDP W Q₁ σ u).subset hq₁)
private lemma Coupled.step {M : GeneralizedLIMDP N X Y A} {W : ℝ} {r : ℕ} {m : Finset N}
    {s s' : GS m} {Q₁ Q₂ : Fp m} (hc : Coupled M W (r + 1) s Q₁ Q₂)
    (hs' : ∀ i : m, stateDist (s i) (s' i) ≤ 1) : Coupled M W r s' (cNP W Q₁ s') (cNP W Q₂ s') := by
  refine ⟨cutoffNextPartition_mono_part W hc.1 s', fun u σ h0 hm hu q₁ hq ↦ ?_⟩
  have h1 := h0 ▸ iGDP_cons W Q₁ s σ u; have h2 := h0 ▸ iGDP_cons W Q₂ s σ u
  have h := hc.2 (u + 1) _ rfl (iglmt_cons (h0.symm ▸ hs') hm) (by omega) q₁ (h1 ▸ hq)
  simpa only [h1, h2] using h
private lemma coupled_inf {M : GeneralizedLIMDP N X Y A} {V W : ℝ} (hRV : M.R ≤ V) (hV : V ≤ W)
    {m : Finset N} {K : ℕ} {st : ℕ → GS m} (hs : IGLMT m K st) {T δ : ℕ} (hT : T ≤ K) (hδT : δ ≤ T)
    (hδ : δ ≤ vB V M.R) (P : Fp m) {P' : Fp m} (hP' : gDP V m (st (T - δ)) ≤ P') :
    Coupled M W (vB V M.R + 1 - δ) (st T) P (P ⊓ P') := by
  refine ⟨inf_le_left, fun u σ h0 hmov hu q₁ hq₁ ↦ gDP_step fun i j hi hj hd ↦ ?_⟩
  have him := (iGDP W P σ u).subset hq₁ hi; have hjm := (iGDP W P σ u).subset hq₁ hj
  obtain ⟨p, hp, hq₁p⟩ := iGDP_le_self W P σ u hq₁
  have hbuf := add_two_mul_le_of_le_visBuffer hRV (by omega : δ + u ≤ vB V M.R)
  have hd_u : stateDist (σ u ⟨i, him⟩) (σ u ⟨j, hjm⟩) ≤ M.R := (by simpa using hd)
  have hd_past : stateDist (st (T - δ) ⟨i, him⟩) (st (T - δ) ⟨j, hjm⟩) ≤ V := by
    have hb1 := sDist_bw hmov (Nat.zero_le u) (by omega) ⟨i, him⟩ ⟨j, hjm⟩
    have hb2 := sDist_bw hs (Nat.sub_le T δ) hT ⟨i, him⟩ ⟨j, hjm⟩
    rw [h0, Nat.sub_zero] at hb1; rw [Nat.sub_sub_self hδT] at hb2; push_cast at hbuf; linarith
  obtain ⟨g₀, hg₀, hi₀⟩ := (gDP V m (st (T - δ))).exists_mem him; obtain ⟨p', hp', hgp⟩ := hP' hg₀
  have hjp' := hgp (same_part_of_stateDist_le hg₀ hi₀ hjm hd_past)
  have hind : ∀ v ≤ u, ∃ r₂ ∈ (iGDP W (P ⊓ P') σ v).parts, i ∈ r₂ ∧ j ∈ r₂ :=
    fun v hvu ↦ by induction v with
    | zero => rw [iterGroupDistPartition_zero]; exact ⟨p ∩ p', mem_inf hp hp' ⟨i, mem_inter.2
        ⟨hq₁p hi, hgp hi₀⟩⟩, mem_inter.2 ⟨hq₁p hi, hgp hi₀⟩, mem_inter.2 ⟨hq₁p hj, hjp'⟩⟩
    | succ v ih =>
      obtain ⟨r₂, hr₂, hi₂, hj₂⟩ := ih (Nat.le_of_succ_le hvu)
      obtain ⟨w, hw, hiw⟩ := (gDP W r₂ (rGS ((iGDP W (P ⊓ P') σ v).subset hr₂)
        (σ (v + 1)))).exists_mem hi₂; have hbw := sDist_bw hmov hvu (by omega) ⟨i, him⟩ ⟨j, hjm⟩
      have hdv : stateDist (σ (v + 1) ⟨i, him⟩) (σ (v + 1) ⟨j, hjm⟩) ≤ W := by
        linarith [show ((u - (v + 1) : ℕ) : ℝ) ≤ ((δ + u : ℕ) : ℝ) from Nat.cast_le.2 (by omega)]
      rw [iterGroupDistPartition_succ]; exact ⟨w, Finpartition.mem_bind.2 ⟨r₂, hr₂, hw⟩, hiw,
        same_part_of_stateDist_le hw hiw hj₂ (by simpa using hdv)⟩
  obtain ⟨r₂, hr, i₂, j₂⟩ := hind u le_rfl; obtain ⟨q', hq', hrq⟩ := iGDP_mono W inf_le_left σ u hr
  obtain rfl : q' = q₁ := (iGDP W P σ u).eq_of_mem_parts hq' hq₁ (hrq i₂) hi
  refine ⟨r₂, ?_, i₂, j₂⟩; rw [Finpartition.parts_restrict, bot_eq_empty, mem_erase, mem_image]
  exact ⟨(iGDP W (P ⊓ P') σ u).ne_empty hr, r₂, hr, inter_eq_left.2 hrq⟩
private lemma coupled_step1 {M : GeneralizedLIMDP N X Y A} {V W : ℝ} (hRV : M.R ≤ V) (hV : V ≤ W)
    {m : Finset N} {s₀ s₁ : GS m} (hs₀₁ : ∀ i : m, stateDist (s₀ i) (s₁ i) ≤ 1) {P₀ : Fp m}
    (hprev : gDP V m s₀ ≤ P₀) : Coupled M W (vB V M.R) s₁ (gDP W m s₁) (cNP W P₀ s₁) := by
  have hc0 := coupled_inf (M := M) hRV hV (iglmt_const 0 s₀) le_rfl le_rfl (Nat.zero_le _) ⊤ hprev
  rw [Nat.sub_zero, top_inf_eq] at hc0; simpa only [cutoffNextPartition_top] using hc0.step hs₀₁
end CoupledDefs
namespace GeneralizedLIMDP
local notation "cSubVd" => GeneralizedLIMDP.cutoffSubValue_def
local notation "cVald" => GeneralizedLIMDP.cutoffValue_def
local notation "cGVd" => GeneralizedLIMDP.cutoffGroupValue_def
local notation "cMGVd" => GeneralizedLIMDP.cutoffMismatchGroupValue_def
local notation "cJVd" => GeneralizedLIMDP.cutoffJointValue_def
variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Fintype X]
  {Y A : N → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] (M : GeneralizedLIMDP N X Y A)
local notation "GS" => GroupState X Y
local notation "JS" => JointState X Y
local notation "ExSt" => ExtractionStrategy N X Y
/-- Finite-horizon Cutoff evaluation $V^\pi_0(s, Z_{\mathrm{comp}}(s))$ (`appendix.tex:1031`). -/
def cutoffStationaryValue (V_comp : ℝ) (π : StationaryPolicy N X Y A) (H : ℕ) (s : JS) : ℝ :=
  M.cutoffSubValue V_comp π.toCutoff le_rfl 0 H (rS univ s) (dP V_comp s) (dP V_comp s)
/-- Unfolding identity for `GeneralizedLIMDP.cutoffStationaryValue`. -/
lemma cutoffStationaryValue_def (V_comp : ℝ) (π : StationaryPolicy N X Y A) (H : ℕ) (s : JS) :
    M.cutoffStationaryValue V_comp π H s = M.cutoffSubValue V_comp π.toCutoff le_rfl 0 H
      (rS univ s) (dP V_comp s) (dP V_comp s) := by rfl
private lemma cVal_sum_coarse {W π H h m} (s : GS m) {Q R : Fp m} (hQR : Q ≤ R) :
    cVal M W π H h s Q = ∑ q ∈ R.parts.attach, cGV M W π H h (R.subset q.2) s Q := by
  simp only [cVald M, cGVd M, cSubVd M]
  split_ifs <;> simp [M.cutoffStepsVal_eq_sum_coarse W (π.toGeneral m) h _ s hQR Q]
private lemma cGV_cNP_eq {W π H h m z} (hz : z ⊆ m) {Q : Fp m} (hcl : Q ≤ splitPartition hz)
    (htop : Q.restrict hz = ⊤) (s' : GS m) :
    cGV M W π H h hz s' (cNP W Q s') = cVal M W π H h (rGS hz s') (gDP W z (rGS hz s')) := by
  rw [M.cutoffGroupValue_restrict_agents W π H h hz le_rfl hz s' ((pcl hz).2
      ((cutoffNextPartition_le_self W Q s').trans hcl)), cutoffNextPartition_restrict_of_closed W hz
      ((pcl hz).2 hcl), htop, cutoffNextPartition_top, cGVd M, cVald M]
private lemma cSubV_sum_le {V H h π m} (s : GS m) (Q R : Fp m)
    (hle : ∀ q (hq : q ∈ Q.parts), cMGV M V π H h (Q.subset hq) s Q R ≤
      cGV M V π H h (Q.subset hq) s Q) : cMGV M V π H h le_rfl s Q R ≤ cVal M V π H h s Q := by
  rw [cVal_sum_coarse M s le_rfl, cMGVd M, cSubVd M]; split_ifs with hh
  · rw [M.cutoffStepsVal_eq_sum_coarse V (π.toGeneral m) h (H + 1 - h) s le_rfl R]
    refine sum_le_sum fun q _ ↦ ?_; have hq := hle q.1 q.2; rw [cMGVd M, cSubVd M] at hq
    simpa only [hh, ↓reduceIte] using hq
  · exact sum_nonneg fun q _ ↦ by simp [cGVd M, cSubVd M, hh]
private lemma cSV_sum_filter (V : ℝ) {m g} (μ : GeneralCutoffHorizon m X Y A) (hg : g ⊆ m) (h k)
    (s : GS m) {Q R : Fp m} (hRQ : R ≤ Q) (hQ : Q ≤ splitPartition hg) (P' : Fp m) :
    cSV M V μ hg h k s R P' = ∑ q ∈ (Q.parts.filter (· ⊆ g)).attach,
      cSV M V μ (Q.subset (mem_filter.1 q.2).1) h k s R P' := by
  have hcl := (pcl hg).2 hQ; induction k generalizing h s R P' with | zero => simp | succ k ih =>
    rw [M.cutoffStepsVal_succ]; simp_rw [M.cutoffStepsVal_succ]; rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_; rw [← mul_sum]; congr 1
    let f (r : Finset N) : ℝ := if hr : r ⊆ m then M.subgroupReward r (rGS hr s) (rGA hr a) else 0
    have hf0 : f ∅ = 0 := (by simp [f, M.subgroupReward_empty])
    have hsub {u} (hu : u ⊆ m) : M.cutoffSubReward hu s R a = ∑ p ∈ R.parts, f (p ∩ u) :=
      (M.cutoffSubReward_def hu s R a).trans ((sum_congr rfl fun r _ ↦ by
        simp [f, ((R.restrict hu).subset r.2).trans hu]).trans
          ((sum_attach _ f).trans (R.sum_restrict hu f hf0)))
    have hrew : M.cutoffSubReward hg s R a = ∑ q ∈ (Q.parts.filter (· ⊆ g)).attach,
        M.cutoffSubReward (Q.subset (mem_filter.1 q.2).1) s R a := by
      rw [hsub hg]; simp_rw [hsub]; rw [sum_attach _ fun q ↦ ∑ p ∈ R.parts, f (p ∩ q), sum_comm]
      refine sum_congr rfl fun p hp ↦ ?_; obtain ⟨q₀, hq0, hp0⟩ := hRQ hp
      have hd0 {q} (hq : q ∈ Q.parts) (hn : q₀ ≠ q) : f (p ∩ q) = 0 := by rw [
        disjoint_iff_inter_eq_empty.1 ((Q.disjoint hq0 hq hn).mono_left hp0 : Disjoint p q), hf0]
      by_cases hqg : q₀ ⊆ g
      · rw [sum_eq_single q₀ (fun q hq h ↦ hd0 (mem_filter.1 hq).1 h.symm) (fun h ↦ (h (mem_filter.2
          ⟨hq0, hqg⟩)).elim), inter_eq_left.2 (hp0.trans hqg), inter_eq_left.2 hp0]
      · rw [disjoint_iff_inter_eq_empty.1 (((hcl q₀ hq0).resolve_left hqg).mono_left hp0),
          hf0, eq_comm]
        exact sum_eq_zero fun q hq ↦ hd0 (mem_filter.1 hq).1 fun e ↦ hqg (e ▸ (mem_filter.1 hq).2)
    rw [hrew, sum_add_distrib, ← mul_sum]; congr 2; rw [sum_comm]; exact sum_congr rfl fun s' _ ↦ by
      rw [← mul_sum, ih (h + 1) s' ((cutoffNextPartition_le_self V R s').trans hRQ) _]
private lemma cGV_sub_nonneg {W H π} (hcons : ICPP M W H π) {m g} (hg : g ⊆ m) (s : GS m)
    {P Q : Fp m} (hP : P ≤ gDP W m s) (hQP : Q ≤ P) (hQsplit : Q ≤ splitPartition hg) {h : ℕ}
    (hh : h ∈ ({0, 1} : Set ℕ)) : 0 ≤ cGV M W π H h hg s Q - cMGV M W π H h hg s Q P := by
  obtain ⟨_, hprops⟩ := M.isConsistentPerformancePolicy_iff.1 hcons
  rw [cGVd M, cMGVd M, cSubVd M, cSubVd M]; split_ifs with hhH; swap; · simp
  rw [cSV_sum_filter M W (π.toGeneral m) hg h (H + 1 - h) s le_rfl hQsplit Q,
    cSV_sum_filter M W (π.toGeneral m) hg h (H + 1 - h) s le_rfl hQsplit P, ← ssd]
  refine sum_nonneg fun q _ ↦ sub_nonneg.2 ?_
  have hle := (hprops m s P Q hP hQP).2.1 h hh q.1 (mem_filter.1 q.2).1
  rw [cMGVd M, cGVd M, cSubVd M, cSubVd M] at hle; simpa only [hhH, ↓reduceIte] using hle
/-- Subgroup coarsening nonnegativity (`appendix.tex:943`). -/
theorem cutoffGroupValue_sub_mismatch_nonneg {V W : ℝ} {H : ℕ} {π : PCH N X Y A}
    (hcons : ICPP M W H π) {m : Finset N} {s_T s_past : GS m} {P : Fp m} (hP : P ≤ gDP W m s_T)
    {z : Finset N} (hzm : z ∈ (gDP V m s_past).parts) {h : ℕ} (hh : h ∈ ({0, 1} : Set ℕ)) :
    let hz : z ⊆ m := (gDP V m s_past).subset hzm; 0 ≤ cGV M W π H h hz s_T
      (P ⊓ splitPartition hz) - cMGV M W π H h hz s_T (P ⊓ splitPartition hz) P :=
  cGV_sub_nonneg M hcons _ s_T hP inf_le_left inf_le_right hh
variable [Nonempty X] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (A i)]
private lemma pow_mono {C : ℝ} (hC : 0 ≤ C) {a b : ℕ} (hab : a ≤ b) :
    C * M.γ ^ b / (1 - M.γ) * M.tildeR ≤ C * M.γ ^ a / (1 - M.γ) * M.tildeR :=
  mmnr (ddnr (mmnl (pow_le_pow_of_le_one M.γ_nonneg M.γ_lt_one.le hab) hC)
    (sub_pos.2 M.γ_lt_one).le) M.tildeR_nonneg
private lemma cSubV_sub_le (W : ℝ) {m} (π : PCH N X Y A) (H h r : ℕ) (s : GS m) {Q₁ Q₂} (P' : Fp m)
    (hc : Coupled M W r s Q₁ Q₂) : |M.cutoffSubValue W (π.toGeneral m) le_rfl h H s Q₁ P' -
      M.cutoffSubValue W (π.toGeneral m) le_rfl h H s Q₂ P'| ≤
        2 * M.γ ^ r / (1 - M.γ) * M.tildeR := by
  have h1m : 0 < 1 - M.γ := sub_pos.2 M.γ_lt_one; have hγ₀ := M.γ_nonneg; let μ := π.toGeneral m
  have hr₀ := M.tildeR_nonneg; rw [cSubVd M, cSubVd M]; by_cases hh : h ≤ H
  · simp only [hh, ↓reduceIte]; clear hh; have hrm : M.tildeRSub m ≤ M.tildeR := by
      rw [M.tildeRSub_def, M.tildeR_def]; exact (sum_le_univ_sum_of_nonneg fun i ↦ sum_nonneg
        fun j _ ↦ M.pairRewardMax_nonneg i j).trans (sum_le_sum fun i _ ↦ sum_le_univ_sum_of_nonneg
          fun j ↦ M.pairRewardMax_nonneg i j)
    refine (?_ : _ ≤ 2 * M.γ ^ r / (1 - M.γ) * M.tildeRSub m).trans (mmnl hrm (by positivity))
    generalize H + 1 - h = k; induction r generalizing h k s Q₁ Q₂ P' with
    | zero => exact (abs_sub _ _).trans ((add_le_add (M.abs_cutoffStepsVal_le W μ le_rfl h k s Q₁
        P') (M.abs_cutoffStepsVal_le W μ le_rfl h k s Q₂ P')).trans_eq (by ring))
    | succ r ih => cases k with
      | zero => have := M.tildeRSub_nonneg m
                simp only [M.cutoffStepsVal_zero, sub_self, abs_zero]; positivity
      | succ k =>
        have hR0 : ∀ q₁ (hq₁ : q₁ ∈ Q₁.parts), gDP M.R q₁ (rGS (Q₁.subset hq₁) s) ≤
            Q₂.restrict (Q₁.subset hq₁) := by
          simpa [iterGroupDistPartition_zero] using hc.2 0 _ rfl (iglmt_const _ s) r.zero_lt_succ
        rw [M.cutoffStepsVal_succ, M.cutoffStepsVal_succ, ← ssd]; simp_rw [← mul_sub]
        refine pmf_le (μ h s P') fun a ↦ ?_
        have hrew : M.cutoffSubReward le_rfl s Q₁ a = M.cutoffSubReward le_rfl s Q₂ a := by
          rw [← M.cutoffReward_def, ← M.cutoffReward_def]; exact cRew_eq M s hc.1 hR0 a
        rw [hrew, cTr_eq M s hc.1 hR0 a, add_sub_add_left_eq_sub, ← mul_sub, ← ssd]
        simp_rw [← mul_sub]; rw [abs_mul, abs_of_nonneg hγ₀, show 2 * M.γ ^ (r + 1) / (1 - M.γ) *
          M.tildeRSub m = M.γ * (2 * M.γ ^ r / (1 - M.γ) * M.tildeRSub m) by rw [pow_succ']; ring]
        exact mmnl (pmf_sup_le (M.cutoffStateTransition s Q₂ a) fun u hu ↦ ih (h + 1) u (cNP W P' u)
          (hc.step (M.stateDist_le_one_of_mem_support_cutoffStateTransition hu)) k) hγ₀
  · simp only [hh, ↓reduceIte, sub_self, abs_zero]; positivity
private lemma cVal_sub_le {W H π} (hcons : ICPP M W H π) {m} (s : GS m) {Q₁ Q₂}
    (hQ₁ : Q₁ ≤ gDP W m s) (r : ℕ) {h : ℕ} (hh : h ∈ ({0, 1} : Set ℕ))
    (hc : Coupled M W r s Q₁ Q₂) :
    |cVal M W π H h s Q₂ - cVal M W π H h s Q₁| ≤ 2 * M.γ ^ r / (1 - M.γ) * M.tildeR := by
  have hBA := (abs_le.1 (cSubV_sub_le M W π H h r s Q₁ hc)).2
  have hCD := (abs_le.1 (cSubV_sub_le M W π H h r s Q₂ hc)).1
  rw [← cVald M, ← cMGVd M] at hBA; rw [← cMGVd M, ← cVald M] at hCD
  obtain ⟨_, hpr⟩ := M.isConsistentPerformancePolicy_iff.1 hcons
  exact abs_sub_le_iff.2 ⟨by linarith [cSubV_sum_le M s Q₁ Q₂ ((hpr m s Q₁ Q₂ hQ₁ hc.1).1 h hh)],
    by linarith [cSubV_sum_le M s Q₂ Q₁ ((hpr m s Q₁ Q₂ hQ₁ hc.1).2.1 h hh)]⟩
/-- Partition-intersection mismatch bound (`appendix.tex:872`). -/
theorem abs_cutoffMismatch_sub_cutoffValue_le {V W : ℝ} (hRV : M.R ≤ V) (hV : V ≤ W) (H h : ℕ)
    (π : PCH N X Y A) {m : Finset N} {K : ℕ} {st : ℕ → GS m} (hs : IGLMT m K st) {T δ : ℕ}
    (hT : T ≤ K) (hδT : δ ≤ T) (hδ : δ ≤ vB V M.R) (P : Fp m) {P' : Fp m}
    (hP' : gDP V m (st (T - δ)) ≤ P') : |cMGV M W π H h Subset.rfl (st T) (P ⊓ P') P -
      cVal M W π H h (st T) P| ≤ 2 * M.γ ^ (vB V M.R + 1 - δ - h) / (1 - M.γ) * M.tildeR := by
  rw [cMGVd M, cVald M, abs_sub_comm]; exact (cSubV_sub_le M W π H h _ (st T) P
    (coupled_inf hRV hV hs hT hδT hδ P hP')).trans (M.pow_mono zero_le_two (Nat.sub_le _ h))
/-- Partition-intersection mismatch bound (`appendix.tex:873`). -/
theorem abs_cutoffValue_inf_sub_cutoffMismatch_le {V W : ℝ} (hRV : M.R ≤ V) (hV : V ≤ W) (H h : ℕ)
    (π : PCH N X Y A) {m : Finset N} {K : ℕ} {st : ℕ → GS m} (hs : IGLMT m K st) {T δ : ℕ}
    (hT : T ≤ K) (hδT : δ ≤ T) (hδ : δ ≤ vB V M.R) (P : Fp m) {P' : Fp m}
    (hP' : gDP V m (st (T - δ)) ≤ P') : |cVal M W π H h (st T) (P ⊓ P') - cMGV M W π H h Subset.rfl
      (st T) P (P ⊓ P')| ≤ 2 * M.γ ^ (vB V M.R + 1 - δ - h) / (1 - M.γ) * M.tildeR := by
  rw [cVald M, cMGVd M, abs_sub_comm]; exact (cSubV_sub_le M W π H h _ (st T) (P ⊓ P')
    (coupled_inf hRV hV hs hT hδT hδ P hP')).trans (M.pow_mono zero_le_two (Nat.sub_le _ h))
/-- Partition-intersection value closeness (`appendix.tex:871`). -/
theorem abs_cutoffValue_inf_sub_le {V W : ℝ} (hRV : M.R ≤ V) (hV : V ≤ W) {H : ℕ} {π : PCH N X Y A}
    (hcons : ICPP M W H π) {m : Finset N} {K : ℕ} {st : ℕ → GS m} (hs : IGLMT m K st) {T δ : ℕ}
    (hT : T ≤ K) (hδT : δ ≤ T) (hδ : δ ≤ vB V M.R) {P P' : Fp m} (hP : P ≤ gDP W m (st T))
    (hP' : gDP V m (st (T - δ)) ≤ P') {h : ℕ} (hh : h ∈ ({0, 1} : Set ℕ)) :
    |cVal M W π H h (st T) (P ⊓ P') - cVal M W π H h (st T) P| ≤
      2 * M.γ ^ (vB V M.R + 1 - δ - h) / (1 - M.γ) * M.tildeR :=
  (cVal_sub_le M hcons (st T) hP _ hh (coupled_inf hRV hV hs hT hδT hδ P hP')).trans
    (M.pow_mono zero_le_two (Nat.sub_le _ h))
private lemma cGV_mism_le {W H π} (hcons : ICPP M W H π) {m z} (hz : z ⊆ m) (s : GS m) {P Q}
    (hP : P ≤ gDP W m s) (hQsplit : Q ≤ splitPartition hz) (r : ℕ) {h : ℕ}
    (hh : h ∈ ({0, 1} : Set ℕ)) (hc : Coupled M W r s P Q) :
    |cGV M W π H h hz s Q - cMGV M W π H h hz s Q P| ≤ 4 * M.γ ^ r / (1 - M.γ) * M.tildeR := by
  have hnonneg := cGV_sub_nonneg M hcons hz s hP hc.1 hQsplit hh
  have hsdiff : Q ≤ splitPartition (sdiff_subset : m \ z ⊆ m) := (pcl sdiff_subset).1 fun q hq ↦
    ((pcl hz).2 hQsplit q hq).elim (fun hqz ↦ Or.inr (disjoint_sdiff_self_right.mono_left hqz))
      fun hd ↦ Or.inl fun x hx ↦ mem_sdiff.2 ⟨Q.subset hq hx, disjoint_left.1 hd hx⟩
  have hcompl := cGV_sub_nonneg M hcons (sdiff_subset : m \ z ⊆ m) s hP hc.1 hsdiff hh
  have hsp₁ := M.cutoffSubValue_splitPartition W (π.toGeneral m) hz h H s hQsplit Q
  have hsp₂ := M.cutoffSubValue_splitPartition W (π.toGeneral m) hz h H s hQsplit P
  rw [← cVald M, ← cGVd M, ← cGVd M] at hsp₁; rw [← cMGVd M, ← cMGVd M, ← cMGVd M] at hsp₂
  have hCA := (abs_le.1 (cVal_sub_le M hcons s hP r hh hc)).2
  have hAB := (abs_le.1 (cSubV_sub_le M W π H h r s P hc)).2
  rw [← cVald M, ← cMGVd M] at hAB; rw [abs_of_nonneg hnonneg]
  linarith [show 2 * M.γ ^ r / (1 - M.γ) * M.tildeR + 2 * M.γ ^ r / (1 - M.γ) * M.tildeR =
    4 * M.γ ^ r / (1 - M.γ) * M.tildeR by ring]
/-- Subgroup coarsening error bound (`appendix.tex:921-944`). -/
theorem abs_cutoffGroupValue_sub_mismatch_le {V W : ℝ} (hRV : M.R ≤ V) (hV : V ≤ W) {H : ℕ}
    {π : PCH N X Y A} (hcons : ICPP M W H π) {m : Finset N} {K : ℕ} {st : ℕ → GS m}
    (hs : IGLMT m K st) {T δ : ℕ} (hT : T ≤ K) (hδT : δ ≤ T) (hδ : δ ≤ vB V M.R) {P : Fp m}
    (hP : P ≤ gDP W m (st T)) {z : Finset N} (hzm : z ∈ (gDP V m (st (T - δ))).parts) {h : ℕ}
    (hh : h ∈ ({0, 1} : Set ℕ)) : let hz : z ⊆ m := (gDP V m (st (T - δ))).subset hzm
    |cGV M W π H h hz (st T) (P ⊓ splitPartition hz) - cMGV M W π H h hz (st T)
      (P ⊓ splitPartition hz) P| ≤ 4 * M.γ ^ (vB V M.R + 1 - δ - h) / (1 - M.γ) * M.tildeR :=
  (cGV_mism_le M hcons _ (st T) hP inf_le_right (vB V M.R + 1 - δ) hh
    (coupled_inf hRV hV hs hT hδT hδ P (splitPartition_coarser hzm))).trans
    (M.pow_mono (by norm_num : (0 : ℝ) ≤ 4) (Nat.sub_le _ h))
private def teleU (V ξ : ℝ) (η : ℕ) (π : PCH N X Y A) (ρ : ExSt (V + ξ)) (s₀ : JS) (t : ℕ) : ℝ :=
  ∑ τ, (M.trajPrefixPMF (exP V (π 0) ρ) s₀ t τ).toReal *
    cJV M (V + ξ) π (vB V M.R + η) 0 τ.currentState (dP V τ.currentState)
private def teleW (V ξ : ℝ) (η : ℕ) (π : PCH N X Y A) (ρ : ExSt (V + ξ)) (s₀ : JS) (t : ℕ) : ℝ :=
  ∑ τ', (M.trajPrefixPMF (exP V (π 0) ρ) s₀ (t + 1) τ').toReal * cJV M (V + ξ) π (vB V M.R + η) 0
    τ'.currentState (cNP (V + ξ) (dP V (τ'.states (Fin.last t).castSucc)) (rS univ τ'.currentState))
private lemma stepTele_le {V ξ : ℝ} {η : ℕ} (hRV : M.R ≤ V) (hξ : 0 ≤ ξ) {π : PCH N X Y A}
    (hcons : ICPP M (V + ξ) (vB V M.R + η) π) {ρ : ExSt (V + ξ)} (hρ : IVE V (V + ξ) A ρ) (s₀ : JS)
    (T : ℕ) : |M.expectedStepReward (exP V (π 0) ρ) s₀ T - (M.teleU V ξ η π ρ s₀ T -
      M.γ * M.teleW V ξ η π ρ s₀ T)| ≤ 8 * (Fintype.card N : ℝ) * M.γ ^ (vB V M.R + 1) /
        (1 - M.γ) * M.tildeR + M.γ ^ (vB V M.R + η + 1) * M.tildeR := by
  let W := V + ξ; let c := vB V M.R; let H := c + η; let π_e := exP V (π 0) ρ
  have h1m := sub_pos.2 M.γ_lt_one; have hγ₀ := M.γ_nonneg; have hr₀ := M.tildeR_nonneg
  have hV : V ≤ W := (by dsimp [W]; linarith); have hsucc : M.teleW V ξ η π ρ s₀ T = ∑ τ,
      (M.trajPrefixPMF π_e s₀ T τ).toReal * ∑ a, (π_e T τ a).toReal * ∑ u,
        (M.jointTransition τ.currentState a u).toReal *
          cJV M W π H 0 u (cNP W (dP V τ.currentState) (rS univ u)) := by
    simp only [teleW, π_e, W, H, c, M.trajPrefixPMF_succ, sum_bind_toReal_mul, sum_map_toReal_mul,
      TrajectoryPrefix.states_snoc_castSucc, TrajectoryPrefix.currentState_snoc,
      ← TrajectoryPrefix.currentState_def]
  dsimp only [W, c, H, π_e] at hsucc; rw [M.expectedStepReward_def, teleU, hsucc, mul_sum, ← ssd,
    ← ssd]; simp_rw [mul_left_comm M.γ, ← mul_sub]
  refine pmf_le (M.trajPrefixPMF π_e s₀ T) fun τ ↦ ?_; let s := τ.currentState; let Ze := dP V s
  rw [M.expectedImmediateReward_extractedPolicy hRV (π 0) hρ T τ]
  have hC : (∑ a, (π_e T τ a).toReal * ∑ u, (M.jointTransition s a u).toReal * cJV M W π H 0 u
      (cNP W Ze (rS univ u))) = ∑ z ∈ Ze.parts.attach, ∑ a, (π_e T τ a).toReal * ∑ u,
        (M.jointTransition s a u).toReal * cGV M W π H 0 (Ze.subset z.2) (rS univ u)
          (cNP W Ze (rS univ u)) := by
    simp_rw [cJVd M, cVal_sum_coarse M _ (cutoffNextPartition_le_self W Ze _), mul_sum]
    exact (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
  dsimp only [W, c, H, π_e] at hC; rw [cJVd M, cVal_sum_coarse M _ le_rfl, hC, mul_sum, ← ssd,
    ← ssd]; refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ ↦ (?_ : _ ≤
      8 * M.γ ^ (c + 1) / (1 - M.γ) * M.tildeR + M.γ ^ (H + 1) * M.tildeRSub z.1)).trans ?_)
  · let hz' := Ze.subset z.2; have hρ' := isValidExtraction_iff.1 hρ; have hZr := rest_eq_top z.2
    let ν_ρ := ρ z.1 (infoHistory V τ z.1) (rS z.1 s)
    let valZ (s_z' : GS z.1) : ℝ := cVal M W π H 0 s_z' (gDP W z.1 s_z')
    have hvalZ_u (s_n : JS) : cGV M W π H 0 hz' (rS univ s_n) (cNP W Ze (rS univ s_n)) =
        valZ (rS z.1 s_n) := by dsimp only [valZ, hz']; rw [cGV_cNP_eq M hz'
          (splitPartition_coarser z.2) hZr, restrictGroupState_restrictState]
    have hmarg_u : (∑ a, (π_e T τ a).toReal * ∑ s_n, (M.jointTransition s a s_n).toReal *
        cGV M W π H 0 hz' (rS univ s_n) (cNP W Ze (rS univ s_n))) = ∑ b, (ν_ρ b).toReal *
          if hz : z.1 ⊆ b.p then ∑ a, (π 0 b.p b.state a).toReal * ∑ u,
            (sTr M b.p b.state a u).toReal * valZ (rGS hz u) else 0 := by
      simp_rw [hvalZ_u]; have htr_z (a : JointAction A) : (M.jointTransition s a).map (rS z.1) =
          sTr M z.1 (rS z.1 s) (restrictAction z.1 a) := by
        rw [M.jointTransition_eq_coarse (distPartition_mono hRV s), PMF.map_comp,
          show rS z.1 ∘ univPiEquiv _ = fun (θ : GS univ) (i : z.1) ↦ θ ⟨i.1, hz' i.2⟩ by
            funext θ i; simp]; exact map_restrict_partProdPMF Ze _ z.2
      simp_rw [← fun a ↦ sum_map_toReal_mul (M.jointTransition s a) (rS z.1) valZ, htr_z]
      rw [← sum_map_toReal_mul (π_e T τ) (restrictAction z.1) (fun a_z ↦ ∑ u,
          (sTr M z.1 (rS z.1 s) a_z u).toReal * valZ u),
        map_restrictAction_extractedPolicy V (π 0) ρ T τ z.2, extractedSubPolicy_def,
        sum_bind_toReal_mul]; refine sum_congr rfl fun b _ ↦ ?_; by_cases hb : b ∈ ν_ρ.support
      · obtain ⟨hz, hzm, hst⟩ := hρ' T τ z.2 b hb; congr 1; simp only [hz, ↓reduceDIte]
        rw [sum_map_toReal_mul]; refine sum_congr rfl fun a _ ↦ congrArg _ (by
          rw [← sum_map_toReal_mul (sTr M b.p b.state a) (rGS hz), map_rGS_sTr M hRV hz hzm, hst])
      · change (ν_ρ b).toReal * _ = _; simp [not_ne_iff.1 ((PMF.mem_support_iff _ _).not.1 hb)]
    dsimp only [W, c, H, π_e] at hmarg_u; rw [hmarg_u, show cGV M W π H 0 hz' (rS univ s) Ze =
      ∑ b, (ν_ρ b).toReal * cGV M W π H 0 hz' (rS univ s) Ze by rw [← sum_mul,
        PMF.sum_toReal_eq_one, one_mul], mul_sum, ← ssd]; dsimp only [ν_ρ, s]; rw [← ssd]
    simp_rw [mul_left_comm M.γ, ← mul_sub]; refine pmf_sup_le ν_ρ fun b hb ↦ ?_
    obtain ⟨hz, hz_mem, hstate⟩ := hρ' T τ z.2 b hb; simp only [hz, ↓reduceDIte]
    let P_z := splitPartition hz; let μ := π 0 b.p b.state; have hz0 := Ze.nonempty_of_mem_parts z.2
    let R₀ := ∑ a, (μ a).toReal * M.cutoffSubReward hz b.state ⊤ a
    let V₀ := cGV M W π H 0 hz b.state P_z; let M₀ := cMGV M W π H 0 hz b.state P_z ⊤
    let S_m := ∑ a, (μ a).toReal * ∑ u, (sTr M b.p b.state a u).toReal *
      cMGV M W π H 1 hz u (cNP W P_z u) (gDP W b.p u)
    let S_v := ∑ a, (μ a).toReal * ∑ u, (sTr M b.p b.state a u).toReal * valZ (rGS hz u)
    have hPz_r := rest_eq_top (mem_parts_splitPartition_of_nonempty hz hz0)
    have hB_eq : cGV M W π H 0 hz' (rS univ s) Ze = V₀ := by
      dsimp only [V₀, W, H]; rw [M.cutoffGroupValue_restrict_agents _ π _ 0 hz' le_rfl hz'
        (rS univ s) (part_closed_of_mem_parts z.2), M.cutoffGroupValue_restrict_agents _ π _ 0 hz
        le_rfl hz b.state ((pcl hz).2 le_rfl), hZr, hPz_r, restrictGroupState_restrictState, hstate]
    have hunroll : M₀ = R₀ + M.γ * S_m := by
      have hRPz := (groupDistPartition_mono hRV b.p b.state).trans (splitPartition_coarser hz_mem)
      dsimp only [M₀, R₀, S_m, μ]; rw [cMGVd M, cSubVd M, mul_sum, ← sum_add_distrib]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, M.cutoffStepsVal_succ,
        ProperCutoffHorizon.toGeneral_apply, pcs_act_top, cutoffNextPartition_top, Nat.zero_add]
      refine sum_congr rfl fun a _ ↦ ?_; rw [mul_left_comm M.γ, ← mul_add,
        M.cutoffSubReward_eq_subgroupReward_of_mem_exec hRV hz hz_mem hRPz,
        M.cutoffSubReward_eq_subgroupReward_of_mem_exec hRV hz hz_mem le_top,
        M.cutoffStateTransition_def, ← M.subgroupTransition_eq_coarse hRPz]; congr 3
      refine sum_congr rfl fun _ _ ↦ congrArg _ ?_; rw [cMGVd M, cSubVd M]
      generalize H = H₀; rcases H₀ with _ | H' <;> simp
    have herr0 : |V₀ - M₀| ≤ 4 * M.γ ^ (c + 1) / (1 - M.γ) * M.tildeR := by
      have hc0 := coupled_inf (M := M) hRV hV (iglmt_const 0 b.state) le_rfl le_rfl (Nat.zero_le c)
        (⊤ : Fp b.p) (splitPartition_coarser hz_mem); rw [top_inf_eq] at hc0
      exact cGV_mism_le M hcons hz b.state b.valid le_rfl (c + 1) (Or.inl rfl) hc0
    have hexp_cont : |M.γ * (S_m - S_v)| ≤
        4 * M.γ ^ (c + 1) / (1 - M.γ) * M.tildeR + M.γ ^ (H + 1) * M.tildeRSub z.1 := by
      rw [abs_mul, abs_of_nonneg hγ₀]; refine (mmnl (?_ : |S_m - S_v| ≤
        4 * M.γ ^ c / (1 - M.γ) * M.tildeR + M.γ ^ H * M.tildeRSub z.1) hγ₀).trans_eq
          (by rw [pow_succ', pow_succ']; ring)
      dsimp only [S_m, S_v]; simp_rw [← ssd, ← mul_sub, ← ssd, ← mul_sub]
      refine pmf_le μ fun a ↦ pmf_sup_le (sTr M b.p b.state a) fun u hu ↦ ?_
      have hu_le (i : b.p) : stateDist (b.state i) (u i) ≤ 1 := le_of_not_gt fun hgt ↦
        (PMF.mem_support_iff _ _).1 hu (M.subgroupTransition_eq_zero_of_lt_stateDist hgt)
      let Q_n := cNP W P_z u; let u_z := rGS hz u; let Z_z := gDP W z.1 u_z
      let V_u (k : ℕ) := cGV M W π H k hz u Q_n
      have hgv_z (k : ℕ) : V_u k = cVal M W π H k u_z Z_z := cGV_cNP_eq M hz le_rfl hPz_r u
      have hshift : |V_u 0 - V_u 1| ≤ M.γ ^ H * M.tildeRSub z.1 := by
        rw [hgv_z 0, hgv_z 1, cVal_sum_coarse M _ le_rfl, cVal_sum_coarse M _ le_rfl, ← ssd]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ ↦
          M.abs_cutoffGroupValue_zero_sub_one_le hcons u_z le_rfl w.2).trans ?_)
        rw [← mul_sum, sum_attach Z_z.parts M.tildeRSub]
        exact mmnl (M.sum_tildeRSub_parts_le Z_z) (pow_nonneg hγ₀ H)
      have hmism := cGV_mism_le M hcons hz u le_rfl (cutoffNextPartition_le_self W P_z u) c
        (Or.inr rfl) (coupled_step1 hRV hV hu_le (splitPartition_coarser hz_mem))
      have htri := abs_sub_le (cMGV M W π H 1 hz u Q_n (gDP W b.p u)) (V_u 1) (V_u 0)
      dsimp only [valZ]; rw [← hgv_z 0]; rw [abs_sub_comm (V_u 1)] at htri hmism; linarith
    rw [hB_eq]; change |R₀ - (V₀ - M.γ * S_v)| ≤ _; rw [abs_sub_comm V₀ M₀] at herr0
    rw [show R₀ - (V₀ - M.γ * S_v) = (M₀ - V₀) - M.γ * (S_m - S_v) by rw [hunroll]; ring]
    exact (abs_sub _ _).trans ((add_le_add herr0 hexp_cont).trans_eq (by ring))
  · rw [sum_add_distrib, sum_const, card_attach, nsmul_eq_mul, ← mul_sum,
      sum_attach Ze.parts M.tildeRSub]
    exact (add_le_add (mmnr (by exact_mod_cast (pcard_le Ze).trans_eq card_univ :
      (Ze.parts.card : ℝ) ≤ Fintype.card N) (by positivity)) (mmnl (M.sum_tildeRSub_parts_le_tildeR
        Ze) (pow_nonneg hγ₀ _))).trans_eq (by dsimp [c, H]; ring)
/-- One-step telescoping approximation for extracted policies (`appendix.tex:954-1026`). -/
theorem abs_expectedStepReward_extractedPolicy_sub_tele_le {V_exec ξ : ℝ} {η : ℕ}
    (hRV : M.R ≤ V_exec) (hξ : 0 ≤ ξ) {π : PCH N X Y A}
    (hcons : ICPP M (V_exec + ξ) (vB V_exec M.R + η) π) {ρ : ExSt (V_exec + ξ)}
    (hρ : IVE V_exec (V_exec + ξ) A ρ) (s₀ : JS) (T : ℕ) : |M.expectedStepReward
      (exP V_exec (π 0) ρ) s₀ T - ((∑ τ, (M.trajPrefixPMF (exP V_exec (π 0) ρ) s₀ T τ).toReal *
        cJV M (V_exec + ξ) π (vB V_exec M.R + η) 0 τ.currentState (dP V_exec τ.currentState)) -
      M.γ * ∑ τ', (M.trajPrefixPMF (exP V_exec (π 0) ρ) s₀ (T + 1) τ').toReal *
        cJV M (V_exec + ξ) π (vB V_exec M.R + η) 0 τ'.currentState (cNP (V_exec + ξ)
          (dP V_exec (τ'.states (Fin.last T).castSucc)) (rS univ τ'.currentState)))| ≤
      4 * (Fintype.card N : ℝ) * (1 + M.γ ^ 2) / (1 - M.γ) *
        M.γ ^ ((vB V_exec M.R : ℤ) - 1) * M.tildeR + M.γ ^ (vB V_exec M.R + η) * M.tildeR := by
  refine (stepTele_le M hRV hξ hcons hρ s₀ T).trans ?_; let c := vB V_exec M.R
  have h1m : 0 < 1 - M.γ := sub_pos.2 M.γ_lt_one; have hr₀ := M.tildeR_nonneg
  have hc1 := (by simpa using pow_le_zpow M.γ_nonneg c 0 :
    M.γ ^ (c + 1) ≤ M.γ ^ 2 * M.γ ^ ((c : ℤ) - 1)).trans (mmnr (by nlinarith [M.γ_nonneg,
      M.γ_lt_one] : M.γ ^ 2 ≤ (1 + M.γ ^ 2) / 2) (zpow_nonneg M.γ_nonneg _))
  exact (add_le_add (mmnr (ddnr (mmnl hc1 (by positivity : 0 ≤ 8 * (Fintype.card N : ℝ))) h1m.le)
    hr₀) (mmnr (pow_le_pow_of_le_one M.γ_nonneg M.γ_lt_one.le (by omega : c + η ≤ c + η + 1))
      hr₀)).trans_eq (by dsimp [c]; ring)
private lemma stat_sub_cSV_le (W : ℝ) (π : StationaryPolicy N X Y A) {r h k : ℕ} (hrk : r ≤ k)
    (s : JS) {Q : Fp (univ : Finset N)} (P' : Fp (univ : Finset N))
    (hc : ∀ (u : ℕ) (σ : ℕ → GS univ), σ 0 = rS univ s → IGLMT univ r σ → u < r →
      gDP M.R univ (σ u) ≤ iGDP W Q σ u) : |M.stationaryValue π s -
        cSV M W π.toCutoff le_rfl h k (rS univ s) Q P'| ≤ 2 * M.γ ^ r / (1 - M.γ) * M.tildeR := by
  have h1m : 0 < 1 - M.γ := sub_pos.2 M.γ_lt_one; induction r generalizing h k s Q P' with
  | zero => exact (abs_sub _ _).trans ((add_le_add (M.nonMarkovValue_ofStationary π ▸
      M.abs_nonMarkovValue_le (NonMarkovPolicy.ofStationary π) s) (M.tildeRSub_univ ▸
        M.abs_cutoffStepsVal_le W π.toCutoff le_rfl h k (rS univ s) Q P')).trans_eq (by ring))
  | succ r ih => cases k with | zero => omega | succ k =>
    have hR0 : gDP M.R univ (rS univ s) ≤ Q :=
      (by simpa [iterGroupDistPartition_zero] using hc 0 _ rfl (iglmt_const _ _) r.zero_lt_succ)
    have hbell := congrFun (randPolicyBellmanOp_randPolicyValue M.jointTransition
      M.jointReward M.γ_nonneg M.γ_lt_one π).symm s
    simp only [← M.stationaryValue_def, randPolicyBellmanOp_apply, bellmanActionVal_def] at hbell
    rw [hbell, M.cutoffStepsVal_succ, StationaryPolicy.toCutoff_apply,
      show univPiEquiv _ (rS univ s) = s by funext i; simp, sum_map_toReal_mul, ← ssd]
    simp_rw [← mul_sub]; have hγ₀ := M.γ_nonneg; refine pmf_le (π s) fun a ↦ ?_
    have ha : (univPiEquiv A).symm a = restrictAction univ a := (by funext i; simp)
    have hrew : M.cutoffSubReward le_rfl (rS univ s) Q ((univPiEquiv A).symm a) =
        M.jointReward s a := by rw [ha, ← M.cutoffReward_def, M.cutoffReward_eq_sum_parts,
          M.jointReward_def, M.subgroupReward_eq_sum_coarse hR0]
    have htr : (∑ u, (M.cutoffStateTransition (rS univ s) Q ((univPiEquiv A).symm a) u).toReal *
        cSV M W π.toCutoff le_rfl (h + 1) k u (cNP W Q u) (cNP W P' u)) =
        ∑ s', (M.jointTransition s a s').toReal * cSV M W π.toCutoff le_rfl (h + 1) k (rS univ s')
          (cNP W Q (rS univ s')) (cNP W P' (rS univ s')) := by
      rw [ha, M.cutoffStateTransition_def, ← M.subgroupTransition_eq_coarse hR0]
      refine Fintype.sum_equiv (univPiEquiv (fun i ↦ X × Y i)) _ _ fun u ↦ ?_
      rw [M.jointTransition_apply, show rS univ (univPiEquiv _ u) = u by funext i; simp]
    rw [hrew, htr, add_sub_add_left_eq_sub, ← mul_sub, ← ssd]; simp_rw [← mul_sub]
    rw [abs_mul, abs_of_nonneg hγ₀, show 2 * M.γ ^ (r + 1) / (1 - M.γ) * M.tildeR =
        M.γ * (2 * M.γ ^ r / (1 - M.γ) * M.tildeR) by rw [pow_succ']; ring]
    refine mmnl (pmf_sup_le (M.jointTransition s a) fun s' hs' ↦ ?_) hγ₀
    have hs'_step (i) : stateDist (rS univ s i) (rS univ s' i) ≤ 1 := le_of_not_gt fun hgt ↦
      (PMF.mem_support_iff _ _).1 hs' (M.jointTransition_eq_zero_of_lt_stateDist (i := i.1)
        (by simpa using hgt))
    refine ih (Nat.le_of_succ_le_succ hrk) s' _ fun u σ h0 hmov hu ↦ ?_
    have h1 := h0 ▸ iGDP_cons W Q (rS univ s) σ u
    simpa only [h1] using hc (u + 1) _ rfl (iglmt_cons (h0.symm ▸ hs'_step) hmov) (by omega)
/-- Unconditional infinite-horizon vs. improper Cutoff value bound (`appendix.tex:1029-1072`). -/
theorem abs_stationaryValue_sub_cutoffStationaryValue_le_min {V_comp : ℝ} (hRV : M.R ≤ V_comp)
    (π : StationaryPolicy N X Y A) (H : ℕ) (s : JS) : |M.stationaryValue π s -
      M.cutoffStationaryValue V_comp π H s| ≤
        2 * M.γ ^ min (vB V_comp M.R + 1) (H + 1) / (1 - M.γ) * M.tildeR := by
  rw [M.cutoffStationaryValue_def, cSubVd M]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  exact stat_sub_cSV_le M V_comp π (Nat.min_le_right _ _) s _ fun u σ h0 hmov hu ↦
    groupDistPartition_le_iterGroupDistPartition hRV (by rw [distPartition_def, h0]) hmov hu.le
      (Nat.lt_succ_iff.1 (lt_of_lt_of_le hu (Nat.min_le_left _ _)))
/-- Infinite-horizon vs. improper Cutoff bound under $c' \le H$
(`## Formalization Notes` Item 3). -/
theorem abs_stationaryValue_sub_cutoffStationaryValue_le {V_comp : ℝ} (hRV : M.R ≤ V_comp)
    (π : StationaryPolicy N X Y A) {H : ℕ} (hH : vB V_comp M.R ≤ H) (s : JS) :
    |M.stationaryValue π s - M.cutoffStationaryValue V_comp π H s| ≤
      2 * M.γ ^ vB V_comp M.R / (1 - M.γ) * M.tildeR := by
  refine (M.abs_stationaryValue_sub_cutoffStationaryValue_le_min hRV π H s).trans ?_
  rw [Nat.min_eq_left (Nat.succ_le_succ hH)]; exact M.pow_mono zero_le_two (Nat.le_succ _)
private lemma cJV_sub_exPol_sharp {V ξ : ℝ} {η : ℕ} (hRV : M.R ≤ V) (hξ : 0 ≤ ξ) {π : PCH N X Y A}
    (hcons : ICPP M (V + ξ) (vB V M.R + η) π) {ρ : ExSt (V + ξ)} (hρ : IVE V (V + ξ) A ρ) (s : JS) :
    |cJV M (V + ξ) π (vB V M.R + η) 0 s (dP (V + ξ) s) - M.nonMarkovValue (exP V (π 0) ρ) s| ≤
      shT2 M.γ (Fintype.card N) (vB V M.R) η * M.tildeR := by
  let W := V + ξ; let c := vB V M.R; let H := c + η; let π_e := exP V (π 0) ρ
  have h1m : 0 < 1 - M.γ := sub_pos.2 M.γ_lt_one; have hV : V ≤ W := (by dsimp [W]; linarith)
  have hdP_sub (u : JS) : |cJV M W π H 0 u (dP V u) - cJV M W π H 0 u (dP W u)| ≤
      2 * M.γ ^ (c + 1) / (1 - M.γ) * M.tildeR := by
    have h := M.abs_cutoffValue_inf_sub_le hRV hV hcons (iglmt_const 0 (rS univ u)) le_rfl le_rfl
      (Nat.zero_le c) (P := dP W u) (P' := dP V u) (by rw [← distPartition_def])
      (by rw [← distPartition_def]) (Or.inl rfl)
    rw [inf_eq_right.2 (distPartition_mono hV u)] at h; simpa [cJVd M, c] using h
  have hu0 := tsum_tele_le (B := M.tildeR / (1 - M.γ))
    (E₂ := 2 * (1 + M.γ) * M.γ ^ c / (1 - M.γ) * M.tildeR) M.γ_nonneg M.γ_lt_one
    (M.summable_discounted_stepReward π_e s) (u := M.teleU V ξ η π ρ s) (w := M.teleW V ξ η π ρ s)
    (fun t ↦ pmf_le (M.trajPrefixPMF π_e s t) fun τ ↦ by
      simp only [cJVd M, cVald M, cSubVd M, Nat.zero_le, ↓reduceIte]; simpa [M.tildeRSub_univ] using
        M.abs_cutoffStepsVal_le W (π.toGeneral univ) le_rfl 0 (H + 1) _ _ _)
    (fun t ↦ stepTele_le M hRV hξ hcons hρ s t) (fun t ↦ by
      dsimp only [teleU, teleW]; rw [← ssd]; simp_rw [← mul_sub]
      refine pmf_sup_le (M.trajPrefixPMF π_e s (t + 1)) fun τ' hτ' ↦ ?_
      let s₀ := τ'.states (Fin.last t).castSucc; let s₁ := τ'.currentState
      have hs₀₁ (i : N) : stateDist (s₀ i) (s₁ i) ≤ 1 := by
        simpa [s₀, s₁, TrajectoryPrefix.currentState_def, Fin.last] using
          M.isLocalMovementTraj_of_trajPrefixPMF_ne_zero ((PMF.mem_support_iff _ _).1 hτ') t
            (Nat.lt_succ_self t) i
      have h1 := cVal_sub_le M hcons (rS univ s₁) le_rfl c (Or.inl rfl)
        (coupled_step1 (s₀ := rS univ s₀) (s₁ := rS univ s₁) hRV hV
          (fun i ↦ by simpa using hs₀₁ i.1) (by rw [← distPartition_def]))
      rw [← distPartition_def W s₁, ← cJVd M, ← cJVd M] at h1; have h2 := hdP_sub s₁
      rw [abs_sub_comm] at h2; exact (abs_sub_le _ (cJV M W π H 0 s₁ (dP W s₁)) _).trans
        ((add_le_add h1 h2).trans_eq (by dsimp [c]; rw [pow_succ']; ring)))
  dsimp only [teleU] at hu0; rw [← M.nonMarkovValue_def, M.trajPrefixPMF_zero, Fintype.sum_eq_single
    (TrajectoryPrefix.initial s) (fun τ hτ ↦ by simp [PMF.pure_apply, hτ]), PMF.pure_apply_self,
    ENNReal.toReal_one, one_mul, TrajectoryPrefix.currentState_initial] at hu0
  refine (abs_sub_le _ (cJV M W π H 0 s (dP V s)) _).trans ?_
  rw [abs_sub_comm _ (cJV M W π H 0 s (dP V s)), abs_sub_comm _ (M.nonMarkovValue _ s)]
  exact (add_le_add (hdP_sub s) hu0).trans_eq
    (by dsimp only [shT2, c]; rw [pow_succ' M.γ (vB V M.R)]; field_simp [h1m.ne']; ring)
/-- Extraction value closeness for any Consistent Performance Policy (`main.tex:329-333`). -/
theorem abs_cutoffJointValue_sub_extractedPolicy_le {V_exec ξ : ℝ} (hRV : M.R ≤ V_exec)
    (hξ : 0 ≤ ξ) (η : ℕ) {π : PCH N X Y A} (hcons : ICPP M (V_exec + ξ) (vB V_exec M.R + η) π)
    {ρ : ExSt (V_exec + ξ)} (hρ : IVE V_exec (V_exec + ξ) A ρ) (s : JS) :
    |cJV M (V_exec + ξ) π (vB V_exec M.R + η) 0 s (dP (V_exec + ξ) s) -
      M.nonMarkovValue (exP V_exec (π 0) ρ) s| ≤ (2 * M.γ ^ 2 + M.γ ^ (η + 1) + (2 * M.γ *
        (1 + M.γ) + 4 * (Fintype.card N : ℝ) * (1 + M.γ ^ 2)) / (1 - M.γ)) *
          (M.γ ^ ((vB V_exec M.R : ℤ) - 1) / (1 - M.γ)) * M.tildeR :=
  (cJV_sub_exPol_sharp M hRV hξ hcons hρ s).trans
    (alg2 M.γ_nonneg M.γ_lt_one (Nat.cast_nonneg _) M.tildeR_nonneg _ η)
/-- Near-optimality guarantee for `optExtractedPolicy` (`main.tex:319-324`). -/
theorem optJointValue_sub_optExtractedPolicy_le {V_exec ξ : ℝ} (hRV : M.R ≤ V_exec) (hξ : 0 ≤ ξ)
    (η : ℕ) {ρ : ExSt (V_exec + ξ)} (hρ : IVE V_exec (V_exec + ξ) A ρ) (s : JS) :
    let c := vB V_exec M.R; let c' := vB (V_exec + ξ) M.R
    M.optJointValue s - M.nonMarkovValue (M.optExtractedPolicy V_exec ξ η ρ) s ≤
      (2 * M.γ ^ (c' - c + 1) + 2 * M.γ ^ 2 + M.γ ^ (η + 1) + (2 * M.γ * (1 + M.γ) +
        4 * (Fintype.card N : ℝ) * (1 + M.γ ^ 2)) / (1 - M.γ)) * (M.γ ^ ((c : ℤ) - 1) /
          (1 - M.γ)) * M.tildeR := by
  intro c c'; let W := V_exec + ξ; let H := c + η; let π_opt := M.optCutoffPolicy W H
  have hopt : M.cutoffStationaryValue W M.optJointPolicy H s ≤ cJV M W π_opt H 0 s (dP W s) := by
    let su := rS univ s; rw [M.cutoffStationaryValue_def, cJVd M, cVal_sum_coarse M _ le_rfl,
      cSubVd M]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        M.cutoffStepsVal_eq_sum_coarse W M.optJointPolicy.toCutoff 0 (H + 1) _ le_rfl _]
    exact sum_le_sum fun q _ ↦ (M.cutoffGroupValue_le_opt_of_mem_parts W _ q.2 _ 0 (H + 1)
      su).trans_eq (M.cutoffGroupValue_optCutoffPolicy_of_mem_parts W (Nat.zero_le H) su q.2).symm
  rw [← M.stationaryValue_optJointPolicy, M.optExtractedPolicy_def]
  rcases Nat.eq_zero_or_pos (Fintype.card N) with hn0 | hn_pos
  · have := Fintype.card_eq_zero_iff.1 hn0; have hr0 : M.tildeR = 0 := (by simp [M.tildeR_def])
    have hv1 := M.nonMarkovValue_ofStationary M.optJointPolicy ▸ M.abs_nonMarkovValue_le _ s
    have hv2 := M.abs_nonMarkovValue_le (exP V_exec (π_opt 0) ρ) s; dsimp [W, c, H, π_opt] at hv2
    simp only [hr0, zero_div, abs_nonpos_iff] at hv1 hv2; simp [hv1, hv2, hr0]
  · have hsame := (abs_le.1 (M.abs_stationaryValue_sub_cutoffStationaryValue_le_min
      (by linarith : M.R ≤ V_exec + ξ) M.optJointPolicy H s)).2
    have hth2 := (abs_le.1 (cJV_sub_exPol_sharp M hRV hξ
      (M.isConsistentPerformancePolicy_optCutoffPolicy W H) hρ s)).2
    have halg := alg1 M.γ_nonneg M.γ_lt_one (Nat.one_le_cast.2 hn_pos) M.tildeR_nonneg
      (visBuffer_mono (R := M.R) (by linarith : V_exec ≤ V_exec + ξ)) η
    simp only [betaGen, ← add_assoc] at halg; dsimp only [W, c, H, π_opt] at hopt hsame
    dsimp only [c, c']; linarith
/-- Membership and near-optimality guarantee in `ExtendedCutoffPolicyClass` (`main.tex:319-324`). -/
theorem optExtractedPolicy_mem_and_sub_le {V_exec ξ : ℝ} (hRV : M.R ≤ V_exec) (hξ : 0 ≤ ξ) (η : ℕ)
    {ρ : ExSt (V_exec + ξ)} (hρ : IVE V_exec (V_exec + ξ) A ρ) (s : JS) :
    M.optExtractedPolicy V_exec ξ η ρ ∈ M.ExtendedCutoffPolicyClass V_exec ∧
      let c := vB V_exec M.R; let c' := vB (V_exec + ξ) M.R
      M.optJointValue s - M.nonMarkovValue (M.optExtractedPolicy V_exec ξ η ρ) s ≤
        (2 * M.γ ^ (c' - c + 1) + 2 * M.γ ^ 2 + M.γ ^ (η + 1) + (2 * M.γ * (1 + M.γ) +
          4 * (Fintype.card N : ℝ) * (1 + M.γ ^ 2)) / (1 - M.γ)) * (M.γ ^ ((c : ℤ) - 1) /
            (1 - M.γ)) * M.tildeR :=
  ⟨M.optExtractedPolicy_mem_extendedCutoffPolicyClass hξ η hρ,
    M.optJointValue_sub_optExtractedPolicy_le hRV hξ η hρ s⟩
end GeneralizedLIMDP
local instance instNonemptyChebyshevGrid6 : Nonempty (ChebyshevGrid 6) := ⟨⟨0, 0⟩⟩
private def gridStep6 (p : ChebyshevGrid 6) : ChebyshevGrid 6 :=
  if h : p.fst.1 + 1 < 6 then ⟨⟨p.fst.1 + 1, h⟩, p.snd⟩ else p
/-- Concrete 3-agent Generalized LIMDP on `ChebyshevGrid 6` ($R = 1$, $\gamma = 1 / 2$). -/
def collisionGridLIMDP :
    GeneralizedLIMDP (Fin 3) (ChebyshevGrid 6) (fun _ ↦ Unit) (fun _ ↦ Fin 2) where
  R := 1; R_nonneg := zero_le_one; γ := 1 / 2; γ_nonneg := (by norm_num); γ_lt_one := (by norm_num)
  pairReward _ _ s_i a_i s_j a_j := if s_i.1 = s_j.1 ∧ a_i = 0 ∧ a_j = 0 then 1 else 0
  agentKernel g i s_g a_g :=
    if g.card = 1 ∧ a_g i = 1 then PMF.pure (gridStep6 (s_g i).1, ()) else PMF.pure (s_g i)
  speed_limit g i s_g a_g s'_i hd := by
    dsimp only; split_ifs with hc <;> rw [PMF.pure_apply] <;> split_ifs with heq <;> try rfl
    · subst heq; rw [stateDist_apply] at hd; refine (not_le_of_gt hd ?_).elim
      dsimp [gridStep6]; split_ifs <;> simp [dist_chebyshevGrid_eq, sub_self]
    · subst heq; linarith [stateDist_self (s_g i)]
/-- Concrete 3-agent `ChebyshevGrid 6` witness inhabiting all hypotheses of Theorems 1 & 2. -/
theorem exists_nondegenerate_generalizedLIMDP_witness :
    let M := collisionGridLIMDP; let V_exec : ℝ := 3; let ξ : ℝ := 2; let η : ℕ := 1
    let W := V_exec + ξ; let c := vB V_exec M.R; let c' := vB W M.R
    let ρ := trivialExtraction (N := Fin 3) (X := ChebyshevGrid 6) (Y := fun _ ↦ Unit) W
    let π_comp := M.optCutoffPolicy W (c + η); let E := M.γ ^ ((c : ℤ) - 1) / (1 - M.γ)
    let B₀ := 2 * M.γ ^ 2 + M.γ ^ (η + 1) +
      (2 * M.γ * (1 + M.γ) + 4 * (Fintype.card (Fin 3) : ℝ) * (1 + M.γ ^ 2)) / (1 - M.γ)
    Fintype.card (Fin 3) = 3 ∧ M.R < V_exec ∧ 0 < ξ ∧ c = 1 ∧ c' = 2 ∧ 0 < M.tildeR ∧
    M.agentKernel {0} ⟨0, by decide⟩ (fun _ ↦ (⟨0, 0⟩, ())) (fun _ ↦ 1) ≠
      M.agentKernel {0, 1} ⟨0, by decide⟩ (fun _ ↦ (⟨0, 0⟩, ())) (fun _ ↦ 1) ∧
    ICPP M W (c + η) π_comp ∧ IVE V_exec W (fun _ ↦ Fin 2) ρ ∧
    (∀ s, |cJV M W π_comp (c + η) 0 s (dP W s) - M.nonMarkovValue (exP V_exec (π_comp 0) ρ) s| ≤
      B₀ * E * M.tildeR) ∧ ∀ s, M.optJointValue s - M.nonMarkovValue
        (M.optExtractedPolicy V_exec ξ η ρ) s ≤ (2 * M.γ ^ (c' - c + 1) + B₀) * E * M.tildeR := by
  intro M V_exec ξ η W c c' ρ π_comp E B₀; have hξ : 0 ≤ ξ := (by norm_num [ξ])
  have hRV : M.R ≤ V_exec := (by norm_num [M, collisionGridLIMDP, V_exec])
  let p₀ : ChebyshevGrid 6 := ⟨0, 0⟩; have htilde : 0 < M.tildeR := by
    have h1 : (1 : ℝ) ≤ M.pairRewardMax 0 0 := by
      simpa [M, collisionGridLIMDP] using M.abs_pairReward_le 0 0 (p₀, ()) 0 (p₀, ()) 0
    rw [M.tildeR_def]; linarith [(single_le_sum (fun j _ ↦ M.pairRewardMax_nonneg 0 j)
      (mem_univ 0)).trans (single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦
        M.pairRewardMax_nonneg i j) (mem_univ 0))]
  have hcons := M.isConsistentPerformancePolicy_optCutoffPolicy W (c + η)
  have hρ := isValidExtraction_trivialExtraction (N := Fin 3) (X := ChebyshevGrid 6)
    (Y := fun _ ↦ Unit) (by linarith : V_exec ≤ W) (fun _ ↦ Fin 2)
  refine ⟨by decide, by norm_num [M, collisionGridLIMDP, V_exec], by norm_num [ξ],
    by norm_num [c, visBuffer_def, M, collisionGridLIMDP, V_exec],
    by norm_num [c', W, visBuffer_def, M, collisionGridLIMDP, V_exec, ξ], htilde,
    fun heq ↦ ?_, hcons, hρ,
    fun s ↦ M.abs_cutoffJointValue_sub_extractedPolicy_le hRV hξ η hcons hρ s, fun s ↦
      (M.optJointValue_sub_optExtractedPolicy_le hRV hξ η hρ s).trans_eq
        (by dsimp only [B₀, E, W, c, c']; ring)⟩
  have hval := congrArg (fun ν ↦ ν (p₀, ())) heq; dsimp only [M, collisionGridLIMDP] at hval
  have hne : (p₀, ()) ≠ (gridStep6 p₀, ()) := fun h ↦ by
    have hf := congrArg (fun x ↦ x.1.fst.1) h; dsimp [p₀, gridStep6] at hf; omega
  rw [ite_eq_left_iff.2 fun h ↦ (h (by decide)).elim,
    ite_eq_right_iff.2 fun h ↦ absurd h (by decide), PMF.pure_apply_of_ne _ _ hne,
    PMF.pure_apply_self] at hval; exact zero_ne_one hval
end Papers.arxiv_2506_04215
