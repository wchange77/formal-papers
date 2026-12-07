module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.TaabInitialization

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Deterministic Exact Location Recovery via Reweighted AAB and T-AAB

This module proves the deterministic exact location recovery theorem (`thm:main`) of
`arXiv:2511.02329v1` (`exact_location_recovery_taab`), the clean-graph boundary corollary
(`reweightedAabIter_good_eq_zero_of_badEmpty`), and the truncated-neighbor T-AAB corollary
(`exact_location_recovery_truncated_aab`) on `wellShapedNeighborsFinset G α γ` where the
triangle-angle condition holds by construction.
-/

public section

namespace Papers.arxiv_2511_02329

open Real

private lemma norm_groundTruthDir_of_ne' {V : Type*} {tStar : V → EuclideanSpace ℝ (Fin 3)}
    {i j : V} (hij : tStar i ≠ tStar j) :
    ‖groundTruthDir tStar i j‖ = 1 := by
  rw [groundTruthDir_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij))

private lemma mul_exp_neg_mul_le {c x : ℝ} (hc : 0 < c) :
    x * Real.exp (-c * x) ≤ 1 / (c * Real.exp 1) := by
  have hexp : (c * x - 1) + 1 ≤ Real.exp (c * x - 1) := Real.add_one_le_exp (c * x - 1)
  have hcx : c * x ≤ Real.exp (c * x - 1) := by linarith
  have hmul : (c * x) * Real.exp (-(c * x)) ≤ Real.exp (c * x - 1) * Real.exp (-(c * x)) :=
    mul_le_mul_of_nonneg_right hcx (Real.exp_pos _).le
  have hprod : Real.exp (c * x - 1) * Real.exp (-(c * x)) = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hprod] at hmul
  conv_rhs at hmul => rw [Real.exp_neg]
  have hle : c * (x * Real.exp (-c * x)) ≤ (Real.exp 1)⁻¹ := by
    simpa [mul_assoc, neg_mul] using hmul
  rw [le_div_iff₀ (mul_pos hc (Real.exp_pos 1))]
  calc x * Real.exp (-c * x) * (c * Real.exp 1)
      = (c * (x * Real.exp (-c * x))) * Real.exp 1 := by ring
    _ ≤ (Real.exp 1)⁻¹ * Real.exp 1 := mul_le_mul_of_nonneg_right hle (Real.exp_pos 1).le
    _ = 1 := inv_mul_cancel₀ (Real.exp_pos 1).ne'

/-- For any two vectors `b, c` in $\mathbb{R}^3$ with `‖c‖ = 1`, the AAB positive cone
`aabConeSet b c` is nonempty. -/
theorem aabConeSet_nonempty_of_norm_one {b c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) : (aabConeSet b c).Nonempty := by
  by_cases hbc : b + c = 0
  · refine ⟨-c, mem_aabConeSet_iff_pos_comb.mpr
      ⟨by simpa [norm_neg] using hc, 2, 1, by norm_num, by norm_num, ?_⟩⟩
    rw [eq_neg_of_add_eq_zero_left hbc, neg_neg]
    module
  · let w : EuclideanSpace ℝ (Fin 3) := -c + -b
    have hw0 : w ≠ 0 := fun h ↦ hbc (neg_eq_zero.mp (by rw [← h]; dsimp [w]; abel))
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    refine ⟨‖w‖⁻¹ • w, mem_aabConeSet_iff_pos_comb.mpr ⟨?_, ‖w‖⁻¹, ‖w‖⁻¹,
      inv_pos.mpr hw_pos, inv_pos.mpr hw_pos, ?_⟩⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    · simp only [w, smul_add]

/-- Any edge partition `(Eg, Eb)` whose observed directions agree with `groundTruthDir` on `Eg`
and disagree on `Eb` is automatically disjoint. -/
theorem disjoint_clean_corrupted_of_dir {V : Type*}
    {Eg Eb : Finset (Sym2 V)} {tStar : V → EuclideanSpace ℝ (Fin 3)}
    {γ : V → V → EuclideanSpace ℝ (Fin 3)}
    (hγ_good : ∀ u v, s(u, v) ∈ Eg → γ u v = groundTruthDir tStar u v)
    (hγ_bad : ∀ u v, s(u, v) ∈ Eb → γ u v ≠ groundTruthDir tStar u v) :
    Disjoint Eg Eb := by
  refine Finset.disjoint_left.mpr fun e he_g he_b ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact hγ_bad u v he_b (hγ_good u v he_g)

/-- Whenever `Eg` and `Eb` are disjoint, `Eb ⊆ G.edgeFinset` is nonempty, and every edge has at
least one common neighbor, `maxBadNeighborRatio G Eg` is strictly positive. -/
theorem maxBadNeighborRatio_pos_of_bad_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Eg Eb : Finset (Sym2 V)} (hdisj : Disjoint Eg Eb) (hEb_sub : Eb ⊆ G.edgeFinset)
    (hEb_ne : Eb.Nonempty)
    (hN_ne : ∀ u v, G.Adj u v → (commonNeighborsFinset G u v).Nonempty) :
    0 < maxBadNeighborRatio G Eg := by
  obtain ⟨e, he⟩ := hEb_ne
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp (hEb_sub he)
    obtain ⟨k, hk⟩ := hN_ne u v huv
    rw [mem_commonNeighborsFinset] at hk
    have hvk : G.Adj v k := hk.2
    have hu_bad : u ∈ badCommonNeighborsFinset G Eg v k := by
      rw [mem_badCommonNeighborsFinset]
      refine ⟨huv.symm, hk.1.symm, fun ⟨hvu_eg, _⟩ ↦ ?_⟩
      rw [Sym2.eq_swap] at hvu_eg
      exact Finset.disjoint_left.mp hdisj hvu_eg he
    have hB_pos : (0 : ℝ) < (badCommonNeighborsFinset G Eg v k).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, hu_bad⟩)
    have hN_pos : (0 : ℝ) < (commonNeighborsFinset G v k).card :=
      Nat.cast_pos.mpr (hN_ne v k hvk).card_pos
    exact lt_of_lt_of_le (div_pos hB_pos hN_pos)
      (card_bad_div_card_common_le_maxBadNeighborRatio G Eg hvk)

private lemma weighted_bad_term_le {C βm mu lam sSum d w : ℝ}
    (hC : 0 < C) (hβm : 0 < βm) (hmu : 0 < mu) (h1mlam : 0 < 1 - lam)
    (hsSum : 0 ≤ sSum) (hd : d ≤ C * sSum) (hw0 : 0 ≤ w)
    (hw_ub : w ≤ Real.exp (-(βm * (mu / Real.exp 1) * (1 - lam)) * sSum)) :
    w * d ≤ C / (βm * mu * (1 - lam)) := by
  set c : ℝ := βm * (mu / Real.exp 1) * (1 - lam)
  have hc_pos : 0 < c := by positivity
  have hprod : w * d ≤ C * (sSum * Real.exp (-c * sSum)) := by
    calc w * d ≤ w * (C * sSum) := mul_le_mul_of_nonneg_left hd hw0
      _ ≤ Real.exp (-c * sSum) * (C * sSum) :=
          mul_le_mul_of_nonneg_right hw_ub (mul_nonneg hC.le hsSum)
      _ = C * (sSum * Real.exp (-c * sSum)) := by ring
  have hexp := mul_exp_neg_mul_le (x := sSum) hc_pos
  have hconst : 1 / (c * Real.exp 1) = 1 / (βm * mu * (1 - lam)) := by
    dsimp [c]
    field_simp [(Real.exp_pos 1).ne']
  rw [hconst] at hexp
  calc w * d ≤ C * (1 / (βm * mu * (1 - lam))) :=
        hprod.trans (mul_le_mul_of_nonneg_left hexp hC.le)
    _ = C / (βm * mu * (1 - lam)) := by ring

private lemma ratio_div_exp_le {B G C βm mu lam r β₀ : ℝ} {m : ℕ}
    (hC : 0 < C) (hβm : 0 < βm) (hmu : 0 < mu) (h1mlam : 0 < 1 - lam)
    (hβm_eq : βm = β₀ * r ^ m)
    (hratio : B / G ≤ lam / (1 - lam))
    (hr_bd : (2 * Real.exp 1 * C * lam) / (mu * (1 - lam) ^ 2) ≤ 1 / r) :
    (B * (C / (βm * mu * (1 - lam)))) / (G * Real.exp (-1)) ≤ 1 / (2 * β₀ * r ^ (m + 1)) := by
  have halg1 : (B * (C / (βm * mu * (1 - lam)))) / (G * Real.exp (-1)) =
      (B / G) * (Real.exp 1 * C / (βm * mu * (1 - lam))) := by
    rw [Real.exp_neg]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have halg2 : (lam / (1 - lam)) * (Real.exp 1 * C / (βm * mu * (1 - lam))) =
      ((2 * Real.exp 1 * C * lam) / (mu * (1 - lam) ^ 2)) * (1 / (2 * βm)) := by
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff
        (mul_ne_zero h1mlam.ne' (mul_ne_zero (mul_ne_zero hβm.ne' hmu.ne') h1mlam.ne'))
        (mul_ne_zero (mul_ne_zero hmu.ne' (pow_ne_zero 2 h1mlam.ne'))
          (mul_ne_zero two_ne_zero hβm.ne'))]
    ring
  have halg3 : (1 / r) * (1 / (2 * βm)) = 1 / (2 * β₀ * r ^ (m + 1)) := by
    rw [div_mul_div_comm, one_mul]
    congr 1
    rw [hβm_eq, pow_succ]
    ring
  calc (B * (C / (βm * mu * (1 - lam)))) / (G * Real.exp (-1))
      = (B / G) * (Real.exp 1 * C / (βm * mu * (1 - lam))) := halg1
    _ ≤ (lam / (1 - lam)) * (Real.exp 1 * C / (βm * mu * (1 - lam))) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = ((2 * Real.exp 1 * C * lam) / (mu * (1 - lam) ^ 2)) * (1 / (2 * βm)) := halg2
    _ ≤ (1 / r) * (1 / (2 * βm)) :=
        mul_le_mul_of_nonneg_right hr_bd (by positivity)
    _ = 1 / (2 * β₀ * r ^ (m + 1)) := halg3

private lemma exact_location_recovery_of_selector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Eg Eb : Finset (Sym2 V))
    (hunion : Eg ∪ Eb = G.edgeFinset)
    (hE_ne : G.edgeFinset.Nonempty)
    (tStar : V → EuclideanSpace ℝ (Fin 3))
    (htStar : ∀ u v, G.Adj u v → tStar u ≠ tStar v)
    (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_symm : ∀ u v, γ v u = -γ u v)
    (hγ_norm : ∀ u v, G.Adj u v → ‖γ u v‖ = 1)
    (hγ_good : ∀ u v, s(u, v) ∈ Eg → γ u v = groundTruthDir tStar u v)
    (hγ_bad : ∀ u v, s(u, v) ∈ Eb → γ u v ≠ groundTruthDir tStar u v)
    (N : V → V → Finset V)
    (hN_sub : ∀ u v, N u v ⊆ commonNeighborsFinset G u v)
    (hN_ne : ∀ u v, G.Adj u v → (N u v).Nonempty)
    {α : ℝ} (hα : 0 < α)
    (hangle : ∀ u v, s(u, v) ∈ Eg → ∀ k ∈ N u v,
      α < InnerProductGeometry.angle (γ u k) (γ v k) ∧
        InnerProductGeometry.angle (γ u k) (γ v k) < Real.pi - α)
    {lam mu : ℝ}
    (hlam_pos : 0 < lam)
    (hB_le : ∀ u v, G.Adj u v →
      (((N u v \ (N u v).filter fun k ↦ s(u, k) ∈ Eg ∧ s(v, k) ∈ Eg).card : ℝ) ≤
        lam * ((N u v).card : ℝ)))
    (hmu_pos : 0 < mu)
    (hmu_le : ∀ u v, s(u, v) ∈ Eb →
      mu ≤ (∑ k ∈ (N u v).filter fun k ↦ s(u, k) ∈ Eg ∧ s(v, k) ∈ Eg,
          aabEdgeInconsistency γ u v k) /
        ((((N u v).filter fun k ↦ s(u, k) ∈ Eg ∧ s(v, k) ∈ Eg).card : ℝ) *
          angularCorruption (γ u v) (groundTruthDir tStar u v)))
    (hlam_lt : lam < recoveryThreshold (stabilityConst α) mu)
    {β₀ r : ℝ} (hβ₀_pos : 0 < β₀)
    (hβ₀_le : β₀ ≤ 1 / (2 * lam))
    (hr_gt : 1 < r)
    (hr_lt : r < mu * (1 - lam) ^ 2 / (2 * Real.exp 1 * stabilityConst α * lam)) :
    ∀ t : ℕ,
      (∀ u v, s(u, v) ∈ Eg → reweightedAabIter N γ β₀ r t u v ≤ 1 / (2 * β₀ * r ^ t)) ∧
      (∀ u v, s(u, v) ∈ Eb →
        (mu / Real.exp 1) * (1 - lam) *
            angularCorruption (γ u v) (groundTruthDir tStar u v) ≤
          reweightedAabIter N γ β₀ r t u v) := by
  let goodN : V → V → Finset V := fun u v ↦
    (N u v).filter fun k ↦ s(u, k) ∈ Eg ∧ s(v, k) ∈ Eg
  let badN : V → V → Finset V := fun u v ↦ N u v \ goodN u v
  set sIter := reweightedAabIter N γ β₀ r
  have hEg_sub : Eg ⊆ G.edgeFinset := hunion ▸ Finset.subset_union_left
  have hEb_sub : Eb ⊆ G.edgeFinset := hunion ▸ Finset.subset_union_right
  have hα_lt_pi : α < Real.pi := by
    by_cases hEg_ne : Eg.Nonempty
    · obtain ⟨e, he⟩ := hEg_ne
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨k, hk⟩ := hN_ne u v (G.mem_edgeFinset.mp (hEg_sub he))
        obtain ⟨hlo, hhi⟩ := hangle u v he k hk
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hEg_ne
      exfalso
      obtain ⟨e, he⟩ := hE_ne
      rw [← hunion, hEg_ne, Finset.empty_union] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hG0 : ((N u v).filter fun k ↦ s(u, k) ∈ Eg ∧ s(v, k) ∈ Eg) = ∅ := by
          simp [hEg_ne]
        have hle0 := hmu_le u v he
        rw [hG0, Finset.card_empty, Nat.cast_zero, zero_mul, div_zero] at hle0
        linarith
  have hC_pos : 0 < stabilityConst α := stabilityConst_pos hα hα_lt_pi
  have hlam_lt_one : lam < 1 := (recoveryThreshold_bounds hC_pos hmu_pos hlam_lt).1
  have h1mlam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt_one
  have hG_partition : ∀ u v, ((goodN u v).card : ℝ) + ((badN u v).card : ℝ) =
      ((N u v).card : ℝ) := fun u v ↦ by
    exact_mod_cast (add_comm (goodN u v).card (badN u v).card ▸
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _))
  have hG_ge_1mlam : ∀ u v, G.Adj u v →
      (1 - lam) * ((N u v).card : ℝ) ≤ ((goodN u v).card : ℝ) := fun u v huv ↦ by
    linarith [hG_partition u v, hB_le u v huv]
  have hG_ne : ∀ u v, G.Adj u v → (goodN u v).Nonempty := by
    intro u v huv
    have hN_pos : (0 : ℝ) < (N u v).card := Nat.cast_pos.mpr (hN_ne u v huv).card_pos
    exact Finset.card_pos.mp (Nat.cast_pos.mp
      (lt_of_lt_of_le (mul_pos h1mlam_pos hN_pos) (hG_ge_1mlam u v huv)))
  have hclean_d_zero : ∀ u v, s(u, v) ∈ Eg → ∀ k ∈ goodN u v,
      aabEdgeInconsistency γ u v k = 0 := by
    intro u v huv k hk
    have hk_sub := (mem_commonNeighborsFinset G u v k).mp
      (hN_sub u v (Finset.filter_subset _ _ hk))
    have hk_eg := (Finset.mem_filter.mp hk).2
    have huv_adj : G.Adj u v := G.mem_edgeFinset.mp (hEg_sub huv)
    exact aabEdgeInconsistency_cleanTriangle_eq_zero
      (htStar u v huv_adj) (htStar v k hk_sub.2) (htStar k u hk_sub.1.symm)
      (hγ_good u v huv) (hγ_good v k hk_eg.2)
      (hγ_good k u (by rw [Sym2.eq_swap]; exact hk_eg.1))
  have hbad_sum_ge : ∀ u v, s(u, v) ∈ Eb →
      mu * ((goodN u v).card : ℝ) *
          angularCorruption (γ u v) (groundTruthDir tStar u v) ≤
        ∑ k ∈ goodN u v, aabEdgeInconsistency γ u v k := by
    intro u v huv
    have huv_adj : G.Adj u v := G.mem_edgeFinset.mp (hEb_sub huv)
    have hG_pos : (0 : ℝ) < (goodN u v).card := Nat.cast_pos.mpr (hG_ne u v huv_adj).card_pos
    have hcorr_pos : 0 < angularCorruption (γ u v) (groundTruthDir tStar u v) := by
      have hne0 : angularCorruption (γ u v) (groundTruthDir tStar u v) ≠ 0 := by
        intro h0
        rw [angularCorruption_eq_zero_iff (hγ_norm u v huv_adj)
          (norm_groundTruthDir_of_ne' (htStar u v huv_adj))] at h0
        exact hγ_bad u v huv h0
      exact lt_of_le_of_ne (angularCorruption_nonneg _ _) hne0.symm
    simpa [mul_assoc] using (le_div_iff₀ (mul_pos hG_pos hcorr_pos)).mp (hmu_le u v huv)
  have hd_le_one : ∀ u v k, G.Adj u k → G.Adj v k → aabEdgeInconsistency γ u v k ≤ 1 := by
    intro u v k huk _
    rw [aabEdgeInconsistency_def]
    exact aabInconsistency_le_one (aabConeSet_nonempty_of_norm_one (hγ_norm k u huk.symm))
  have hEdge_split : ∀ u v, G.Adj u v → s(u, v) ∈ Eg ∨ s(u, v) ∈ Eb := fun u v huv ↦ by
    have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    rwa [← hunion, Finset.mem_union] at he
  have hsum_split : ∀ (u v : V) (w : V → ℝ),
      ∑ k ∈ N u v, w k = (∑ k ∈ goodN u v, w k) + ∑ k ∈ badN u v, w k := fun u v w ↦ by
    dsimp [badN]
    exact (Finset.sum_sdiff (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
  intro t
  induction t with
  | zero =>
    constructor
    · intro u v huv
      have huv_adj : G.Adj u v := G.mem_edgeFinset.mp (hEg_sub huv)
      have hN_pos : (0 : ℝ) < (N u v).card := Nat.cast_pos.mpr (hN_ne u v huv_adj).card_pos
      dsimp [sIter]
      rw [reweightedAabIter_zero, hsum_split u v (aabEdgeInconsistency γ u v)]
      have hsum_good0 : (∑ k ∈ goodN u v, aabEdgeInconsistency γ u v k) = 0 :=
        Finset.sum_eq_zero (hclean_d_zero u v huv)
      have hsum_bad_le : ∑ k ∈ badN u v, aabEdgeInconsistency γ u v k ≤ ((badN u v).card : ℝ) := by
        calc ∑ k ∈ badN u v, aabEdgeInconsistency γ u v k
            ≤ ∑ _k ∈ badN u v, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hmem := (mem_commonNeighborsFinset G u v k).mp
                (hN_sub u v (Finset.sdiff_subset hk))
              exact hd_le_one u v k hmem.1 hmem.2
          _ = ((badN u v).card : ℝ) := by simp
      have hdiv_le_lam : (∑ k ∈ badN u v, aabEdgeInconsistency γ u v k) /
          ((N u v).card : ℝ) ≤ lam :=
        div_le_of_le_mul₀ hN_pos.le hlam_pos.le (hsum_bad_le.trans (hB_le u v huv_adj))
      have hlam_le_beta : lam ≤ 1 / (2 * β₀ * r ^ 0) := by
        rw [pow_zero, mul_one]
        exact (le_div_iff₀ (by positivity : 0 < 2 * β₀)).mpr
          (by nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * lam)).mp hβ₀_le])
      rw [hsum_good0, zero_add]
      exact hdiv_le_lam.trans hlam_le_beta
    · intro u v huv
      have huv_adj : G.Adj u v := G.mem_edgeFinset.mp (hEb_sub huv)
      have hN_pos : (0 : ℝ) < (N u v).card := Nat.cast_pos.mpr (hN_ne u v huv_adj).card_pos
      dsimp [sIter]
      rw [reweightedAabIter_zero, hsum_split u v (aabEdgeInconsistency γ u v)]
      have hbad_nn : 0 ≤ ∑ k ∈ badN u v, aabEdgeInconsistency γ u v k :=
        Finset.sum_nonneg fun k _ ↦ aabEdgeInconsistency_nonneg γ u v k
      have hcorr_nn := angularCorruption_nonneg (γ u v) (groundTruthDir tStar u v)
      have h1 := mul_le_mul_of_nonneg_right (hG_ge_1mlam u v huv_adj)
        (mul_nonneg hmu_pos.le hcorr_nn)
      have hdiv_ge : mu * (1 - lam) * angularCorruption (γ u v) (groundTruthDir tStar u v) ≤
          ((∑ k ∈ goodN u v, aabEdgeInconsistency γ u v k) +
            ∑ k ∈ badN u v, aabEdgeInconsistency γ u v k) / ((N u v).card : ℝ) := by
        rw [le_div_iff₀ hN_pos]; linarith [hbad_sum_ge u v huv]
      have hmu_div_le : mu / Real.exp 1 ≤ mu :=
        div_le_self hmu_pos.le (Real.one_le_exp zero_le_one)
      have hcmp := mul_le_mul_of_nonneg_right hmu_div_le (mul_nonneg h1mlam_pos.le hcorr_nn)
      linarith [hcmp, hdiv_ge]
  | succ m ihm =>
    obtain ⟨ih_good, ih_bad⟩ := ihm
    set βm : ℝ := β₀ * r ^ m
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt
    have hβm_pos : 0 < βm := mul_pos hβ₀_pos (pow_pos hr_pos m)
    have hEdge_lb_all : ∀ x y, G.Adj x y →
        (mu / Real.exp 1) * (1 - lam) *
            angularCorruption (γ x y) (groundTruthDir tStar x y) ≤ sIter m x y := by
      intro x y hxy
      rcases hEdge_split x y hxy with hxg | hxb
      · have hcorr0 : angularCorruption (γ x y) (groundTruthDir tStar x y) = 0 := by
          rw [hγ_good x y hxg,
            angularCorruption_self (norm_groundTruthDir_of_ne' (htStar x y hxy))]
        rw [hcorr0, mul_zero]
        exact reweightedAabIter_nonneg _ _ _ _ m x y
      · exact ih_bad x y hxb
    let w : V → V → V → ℝ := fun u v k ↦ Real.exp (-βm * (sIter m u k + sIter m v k))
    have hw_pos : ∀ u v k, 0 < w u v k := fun _ _ _ ↦ Real.exp_pos _
    have hw_le_one : ∀ u v k, w u v k ≤ 1 := fun u v k ↦ by
      dsimp [w]
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβm_pos.le)
        (add_nonneg (reweightedAabIter_nonneg _ _ _ _ m u k)
          (reweightedAabIter_nonneg _ _ _ _ m v k))
    have hw_good_ge : ∀ u v k, k ∈ goodN u v → Real.exp (-1) ≤ w u v k := by
      intro u v k hk
      have hk_eg := (Finset.mem_filter.mp hk).2
      have hsum_le : sIter m u k + sIter m v k ≤ 1 / βm := by
        have h1 := ih_good u k hk_eg.1
        have h2 := ih_good v k hk_eg.2
        have heq : 1 / (2 * β₀ * r ^ m) + 1 / (2 * β₀ * r ^ m) = 1 / βm := by
          dsimp [βm]; field_simp [hβ₀_pos.ne', (pow_pos hr_pos m).ne']; ring
        linarith
      dsimp [w]
      rw [Real.exp_le_exp]
      have hmul := (mul_le_mul_of_nonneg_left hsum_le hβm_pos.le).trans_eq
        (mul_one_div_cancel hβm_pos.ne')
      linarith
    have hden_ge : ∀ u v, ((goodN u v).card : ℝ) * Real.exp (-1) ≤ ∑ k ∈ N u v, w u v k := by
      intro u v
      calc ((goodN u v).card : ℝ) * Real.exp (-1)
          = ∑ _k ∈ goodN u v, Real.exp (-1) := by simp
        _ ≤ ∑ k ∈ goodN u v, w u v k := Finset.sum_le_sum fun k hk ↦ hw_good_ge u v k hk
        _ ≤ ∑ k ∈ N u v, w u v k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun k _ _ ↦ (hw_pos u v k).le
    have hden_pos : ∀ u v, G.Adj u v → 0 < ∑ k ∈ N u v, w u v k := fun u v huv ↦
      Finset.sum_pos (fun k _ ↦ hw_pos u v k) (hN_ne u v huv)
    constructor
    · intro u v huv
      have huv_adj : G.Adj u v := G.mem_edgeFinset.mp (hEg_sub huv)
      dsimp [sIter]
      rw [reweightedAabIter_succ]
      change (∑ k ∈ N u v, w u v k * aabEdgeInconsistency γ u v k) /
          (∑ k ∈ N u v, w u v k) ≤ 1 / (2 * β₀ * r ^ (m + 1))
      rw [hsum_split u v (fun k ↦ w u v k * aabEdgeInconsistency γ u v k)]
      have hgood0 : (∑ k ∈ goodN u v, w u v k * aabEdgeInconsistency γ u v k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hclean_d_zero u v huv k hk, mul_zero]
      have hbad_le : ∑ k ∈ badN u v, w u v k * aabEdgeInconsistency γ u v k ≤
          ((badN u v).card : ℝ) * (stabilityConst α / (βm * mu * (1 - lam))) := by
        calc ∑ k ∈ badN u v, w u v k * aabEdgeInconsistency γ u v k
            ≤ ∑ _k ∈ badN u v, stabilityConst α / (βm * mu * (1 - lam)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hN_k : k ∈ N u v := Finset.sdiff_subset hk
              have hcomm_k : k ∈ commonNeighborsFinset G u v := hN_sub u v hN_k
              have hcomm_k' := (mem_commonNeighborsFinset G u v k).mp hcomm_k
              obtain ⟨hlo, hhi⟩ := hangle u v huv k hN_k
              have hd := thm_dijk_cleanEdge G hγ_symm hγ_norm htStar hα huv_adj hcomm_k
                (hγ_good u v huv) hlo hhi
              set sSum : ℝ := angularCorruption (γ u k) (groundTruthDir tStar u k) +
                angularCorruption (γ v k) (groundTruthDir tStar v k)
              have hsSum_nn : 0 ≤ sSum :=
                add_nonneg (angularCorruption_nonneg _ _) (angularCorruption_nonneg _ _)
              have hlb_sum : (mu / Real.exp 1) * (1 - lam) * sSum ≤
                  sIter m u k + sIter m v k := by
                linarith [hEdge_lb_all u k hcomm_k'.1, hEdge_lb_all v k hcomm_k'.2]
              have hw_ub : w u v k ≤
                  Real.exp (-(βm * (mu / Real.exp 1) * (1 - lam)) * sSum) := by
                dsimp [w]; rw [Real.exp_le_exp]
                linarith [mul_le_mul_of_nonneg_left hlb_sum hβm_pos.le]
              exact weighted_bad_term_le hC_pos hβm_pos hmu_pos h1mlam_pos hsSum_nn hd
                (hw_pos u v k).le hw_ub
          _ = ((badN u v).card : ℝ) * (stabilityConst α / (βm * mu * (1 - lam))) := by simp
      have hG_pos : (0 : ℝ) < (goodN u v).card := Nat.cast_pos.mpr (hG_ne u v huv_adj).card_pos
      have hratio_le : ((badN u v).card : ℝ) / ((goodN u v).card : ℝ) ≤ lam / (1 - lam) := by
        rw [div_le_div_iff₀ hG_pos h1mlam_pos]
        nlinarith [mul_le_mul_of_nonneg_right (hB_le u v huv_adj) h1mlam_pos.le,
          mul_le_mul_of_nonneg_left (hG_ge_1mlam u v huv_adj) hlam_pos.le]
      have hr_bound : (2 * Real.exp 1 * stabilityConst α * lam) / (mu * (1 - lam) ^ 2) ≤
          1 / r := by
        have hinv := (lt_div_iff₀ (by positivity : 0 < 2 * Real.exp 1 * stabilityConst α * lam)).mp
          hr_lt
        rw [div_le_div_iff₀ (by positivity) hr_pos]
        linarith
      have hbad_nn : 0 ≤ ((badN u v).card : ℝ) *
          (stabilityConst α / (βm * mu * (1 - lam))) :=
        mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg hC_pos.le (mul_nonneg (mul_nonneg hβm_pos.le hmu_pos.le) h1mlam_pos.le))
      have hdiv_step : (∑ k ∈ badN u v, w u v k * aabEdgeInconsistency γ u v k) /
            (∑ k ∈ N u v, w u v k) ≤
          (((badN u v).card : ℝ) * (stabilityConst α / (βm * mu * (1 - lam)))) /
            (((goodN u v).card : ℝ) * Real.exp (-1)) :=
        div_le_div₀ hbad_nn hbad_le (mul_pos hG_pos (Real.exp_pos _)) (hden_ge u v)
      rw [hgood0, zero_add]
      exact hdiv_step.trans
        (ratio_div_exp_le hC_pos hβm_pos hmu_pos h1mlam_pos rfl hratio_le hr_bound)
    · intro u v huv
      have huv_adj : G.Adj u v := G.mem_edgeFinset.mp (hEb_sub huv)
      dsimp [sIter]
      rw [reweightedAabIter_succ]
      change (mu / Real.exp 1) * (1 - lam) *
          angularCorruption (γ u v) (groundTruthDir tStar u v) ≤
        (∑ k ∈ N u v, w u v k * aabEdgeInconsistency γ u v k) / (∑ k ∈ N u v, w u v k)
      have hden_le_card : ∑ k ∈ N u v, w u v k ≤ ((N u v).card : ℝ) := by
        calc ∑ k ∈ N u v, w u v k
            ≤ ∑ _k ∈ N u v, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hw_le_one u v k
          _ = ((N u v).card : ℝ) := by simp
      have hnum_ge : Real.exp (-1) *
            (mu * ((goodN u v).card : ℝ) *
              angularCorruption (γ u v) (groundTruthDir tStar u v)) ≤
          ∑ k ∈ N u v, w u v k * aabEdgeInconsistency γ u v k := by
        rw [hsum_split u v (fun k ↦ w u v k * aabEdgeInconsistency γ u v k)]
        have hbad_nn : 0 ≤ ∑ k ∈ badN u v, w u v k * aabEdgeInconsistency γ u v k :=
          Finset.sum_nonneg fun k _ ↦
            mul_nonneg (hw_pos u v k).le (aabEdgeInconsistency_nonneg γ u v k)
        have hgood_ge : Real.exp (-1) *
            ∑ k ∈ goodN u v, aabEdgeInconsistency γ u v k ≤
            ∑ k ∈ goodN u v, w u v k * aabEdgeInconsistency γ u v k := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_right (hw_good_ge u v k hk) (aabEdgeInconsistency_nonneg γ u v k)
        linarith [mul_le_mul_of_nonneg_left (hbad_sum_ge u v huv) (Real.exp_pos (-1)).le]
      have hN_pos : (0 : ℝ) < (N u v).card := Nat.cast_pos.mpr (hN_ne u v huv_adj).card_pos
      have hcorr_nn := angularCorruption_nonneg (γ u v) (groundTruthDir tStar u v)
      have hnum_ub_nn : 0 ≤ ∑ k ∈ N u v, w u v k * aabEdgeInconsistency γ u v k :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hw_pos u v k).le (aabEdgeInconsistency_nonneg γ u v k)
      have hdiv_ge := div_le_div₀ hnum_ub_nn hnum_ge (hden_pos u v huv_adj) hden_le_card
      have htarget : (mu / Real.exp 1) * (1 - lam) *
          angularCorruption (γ u v) (groundTruthDir tStar u v) ≤
          (Real.exp (-1) * (mu * ((goodN u v).card : ℝ) *
            angularCorruption (γ u v) (groundTruthDir tStar u v))) / ((N u v).card : ℝ) := by
        rw [le_div_iff₀ hN_pos, Real.exp_neg, div_eq_mul_inv]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hG_ge_1mlam u v huv_adj)
            (mul_nonneg hmu_pos.le (inv_nonneg.mpr (Real.exp_pos 1).le))) hcorr_nn
        linarith
      exact htarget.trans hdiv_ge

/-- **Theorem 2.1 (`thm:main`): Deterministic Exact Location Recovery via Reweighted AAB**.
Under viewing graph cover `Eg ∪ Eb = G.edgeFinset`, well-shaped clean triangles
($\alpha < \angle(\gamma_{ik}, \gamma_{jk}) < \pi - \alpha$), threshold condition
$\lambda < 1 + \frac{eC_\alpha}{\mu} - \sqrt{eC_\alpha(2\mu + eC_\alpha)}/\mu$, and step
parameters $0 < \beta_0 \le \frac{1}{2\lambda}$, $1 < r < \frac{\mu(1 -
\lambda)^2}{2eC_\alpha\lambda}$,
clean edges decay geometrically $\tilde s_{ij,t} \le \frac{1}{2\beta_0 r^t}$ while corrupted
edges remain separated $\tilde s_{ij,t} \ge \frac{\mu}{e}(1 - \lambda)\tilde s_{ij}^*$. -/
theorem exact_location_recovery_taab {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Eg Eb : Finset (Sym2 V))
    (hunion : Eg ∪ Eb = G.edgeFinset)
    (tStar : V → EuclideanSpace ℝ (Fin 3))
    (htStar : ∀ u v, G.Adj u v → tStar u ≠ tStar v)
    (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_symm : ∀ u v, γ v u = -γ u v)
    (hγ_norm : ∀ u v, G.Adj u v → ‖γ u v‖ = 1)
    (hγ_good : ∀ u v, s(u, v) ∈ Eg → γ u v = groundTruthDir tStar u v)
    (hγ_bad : ∀ u v, s(u, v) ∈ Eb → γ u v ≠ groundTruthDir tStar u v)
    (hN_ne : ∀ u v, G.Adj u v → (commonNeighborsFinset G u v).Nonempty)
    {α : ℝ} (hα : 0 < α)
    (hangle : ∀ u v, s(u, v) ∈ Eg → ∀ k ∈ commonNeighborsFinset G u v,
      α < InnerProductGeometry.angle (γ u k) (γ v k) ∧
        InnerProductGeometry.angle (γ u k) (γ v k) < Real.pi - α)
    (hlam_pos : 0 < maxBadNeighborRatio G Eg)
    (hmu_pos : 0 < minCleanWedgeRatio G Eg Eb tStar γ hγ_symm)
    (hlam_lt : maxBadNeighborRatio G Eg <
      recoveryThreshold (stabilityConst α) (minCleanWedgeRatio G Eg Eb tStar γ hγ_symm))
    {β₀ r : ℝ} (hβ₀_pos : 0 < β₀)
    (hβ₀_le : β₀ ≤ 1 / (2 * maxBadNeighborRatio G Eg))
    (hr_gt : 1 < r)
    (hr_lt : r < minCleanWedgeRatio G Eg Eb tStar γ hγ_symm *
        (1 - maxBadNeighborRatio G Eg) ^ 2 /
      (2 * Real.exp 1 * stabilityConst α * maxBadNeighborRatio G Eg)) :
    ∀ t : ℕ,
      (∀ u v, s(u, v) ∈ Eg →
        reweightedAabIter (commonNeighborsFinset G) γ β₀ r t u v ≤
          1 / (2 * β₀ * r ^ t)) ∧
      (∀ u v, s(u, v) ∈ Eb →
        (minCleanWedgeRatio G Eg Eb tStar γ hγ_symm / Real.exp 1) *
            (1 - maxBadNeighborRatio G Eg) *
            angularCorruption (γ u v) (groundTruthDir tStar u v) ≤
          reweightedAabIter (commonNeighborsFinset G) γ β₀ r t u v) := by
  have hE_ne := edgeFinset_nonempty_of_maxBadNeighborRatio_pos G Eg hlam_pos
  have hgood_eq : ∀ u v, (commonNeighborsFinset G u v).filter
      (fun k ↦ s(u, k) ∈ Eg ∧ s(v, k) ∈ Eg) = goodCommonNeighborsFinset G Eg u v := by
    intro u v; ext k
    simp only [Finset.mem_filter, mem_commonNeighborsFinset, mem_goodCommonNeighborsFinset]; tauto
  have hB_le : ∀ u v, G.Adj u v →
      (((commonNeighborsFinset G u v \
          (commonNeighborsFinset G u v).filter fun k ↦ s(u, k) ∈ Eg ∧ s(v, k) ∈ Eg).card : ℝ) ≤
        maxBadNeighborRatio G Eg * ((commonNeighborsFinset G u v).card : ℝ)) := by
    intro u v huv
    have hset : commonNeighborsFinset G u v \
        (commonNeighborsFinset G u v).filter (fun k ↦ s(u, k) ∈ Eg ∧ s(v, k) ∈ Eg) =
        badCommonNeighborsFinset G Eg u v := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_commonNeighborsFinset,
        mem_badCommonNeighborsFinset]; tauto
    rw [hset]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hN_ne u v huv).card_pos)).mp
      (card_bad_div_card_common_le_maxBadNeighborRatio G Eg huv)
  exact exact_location_recovery_of_selector G Eg Eb hunion hE_ne tStar htStar γ hγ_symm hγ_norm
    hγ_good hγ_bad (commonNeighborsFinset G) (fun _ _ ↦ Finset.Subset.refl _) hN_ne hα hangle
    hlam_pos hB_le hmu_pos
    (fun u v huv ↦ by
      simpa only [hgood_eq u v] using minCleanWedgeRatio_le G Eg Eb tStar γ hγ_symm huv)
    hlam_lt hβ₀_pos hβ₀_le hr_gt hr_lt

private lemma reweightedAabIter_eq_zero_of_clean {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → Finset V) (hN_sub : ∀ u v, N u v ⊆ commonNeighborsFinset G u v)
    (tStar : V → EuclideanSpace ℝ (Fin 3))
    (htStar : ∀ u v, G.Adj u v → tStar u ≠ tStar v)
    (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_clean : ∀ u v, G.Adj u v → γ u v = groundTruthDir tStar u v)
    (β₀ r : ℝ) (t : ℕ) {u v : V} (huv : G.Adj u v) :
    reweightedAabIter N γ β₀ r t u v = 0 := by
  have hd0 : ∀ k ∈ N u v, aabEdgeInconsistency γ u v k = 0 := by
    intro k hk
    have hcomm := (mem_commonNeighborsFinset G u v k).mp (hN_sub u v hk)
    exact aabEdgeInconsistency_cleanTriangle_eq_zero
      (htStar u v huv) (htStar v k hcomm.2) (htStar k u hcomm.1.symm)
      (hγ_clean u v huv) (hγ_clean v k hcomm.2) (hγ_clean k u hcomm.1.symm)
  cases t with
  | zero => rw [reweightedAabIter_zero, Finset.sum_eq_zero hd0, zero_div]
  | succ m =>
    rw [reweightedAabIter_succ]
    have hnum : (∑ k ∈ N u v,
        Real.exp (-(β₀ * r ^ m) *
          (reweightedAabIter N γ β₀ r m u k + reweightedAabIter N γ β₀ r m v k)) *
          aabEdgeInconsistency γ u v k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hd0 k hk, mul_zero]
    rw [hnum, zero_div]

/-- Clean-graph boundary case ($\lambda = 0$, $E_b = \emptyset$): when all edges of `G` are
clean, `reweightedAabIter` vanishes identically on every edge at every step `t : ℕ`. -/
theorem reweightedAabIter_good_eq_zero_of_badEmpty {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (tStar : V → EuclideanSpace ℝ (Fin 3))
    (htStar : ∀ u v, G.Adj u v → tStar u ≠ tStar v)
    (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_clean : ∀ u v, G.Adj u v → γ u v = groundTruthDir tStar u v)
    (β₀ r : ℝ) (t : ℕ) {u v : V} (huv : G.Adj u v) :
    reweightedAabIter (commonNeighborsFinset G) γ β₀ r t u v = 0 :=
  reweightedAabIter_eq_zero_of_clean G (commonNeighborsFinset G) (fun _ _ ↦ Finset.Subset.refl _)
    tStar htStar γ hγ_clean β₀ r t huv

/-! ### Truncated-Neighbor T-AAB Exact Location Recovery -/

section TruncatedAabRecovery

/-- Clean well-shaped common neighbors $G_{ij}(\alpha) = \{k \in C_{ij}(\alpha) \mid ik, jk \in
E_g\}$ of vertices `i, j`. -/
noncomputable def truncatedGoodNeighborsFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) : Finset V :=
  (wellShapedNeighborsFinset G α γ i j).filter fun k ↦ s(i, k) ∈ Eg ∧ s(j, k) ∈ Eg

/-- Membership characterization for `truncatedGoodNeighborsFinset`. -/
@[simp, grind =]
theorem mem_truncatedGoodNeighborsFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    k ∈ truncatedGoodNeighborsFinset G Eg α γ i j ↔
      k ∈ wellShapedNeighborsFinset G α γ i j ∧ s(i, k) ∈ Eg ∧ s(j, k) ∈ Eg := by
  simp [truncatedGoodNeighborsFinset, and_assoc]

/-- Symmetry of `truncatedGoodNeighborsFinset` in `i` and `j`. -/
theorem truncatedGoodNeighborsFinset_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    truncatedGoodNeighborsFinset G Eg α γ j i = truncatedGoodNeighborsFinset G Eg α γ i j := by
  ext k; simp only [mem_truncatedGoodNeighborsFinset, wellShapedNeighborsFinset_symm]; tauto

/-- Corrupted well-shaped common neighbors $B_{ij}(\alpha) = C_{ij}(\alpha) \setminus
G_{ij}(\alpha)$ of vertices `i, j`. -/
noncomputable def truncatedBadNeighborsFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) : Finset V :=
  wellShapedNeighborsFinset G α γ i j \ truncatedGoodNeighborsFinset G Eg α γ i j

/-- Membership characterization for `truncatedBadNeighborsFinset`. -/
@[simp, grind =]
theorem mem_truncatedBadNeighborsFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    k ∈ truncatedBadNeighborsFinset G Eg α γ i j ↔
      k ∈ wellShapedNeighborsFinset G α γ i j ∧ ¬ (s(i, k) ∈ Eg ∧ s(j, k) ∈ Eg) := by
  simp only [truncatedBadNeighborsFinset, Finset.mem_sdiff, mem_truncatedGoodNeighborsFinset]; tauto

/-- Symmetry of `truncatedBadNeighborsFinset` in `i` and `j`. -/
theorem truncatedBadNeighborsFinset_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    truncatedBadNeighborsFinset G Eg α γ j i = truncatedBadNeighborsFinset G Eg α γ i j := by
  rw [truncatedBadNeighborsFinset, truncatedBadNeighborsFinset, wellShapedNeighborsFinset_symm,
    truncatedGoodNeighborsFinset_symm]

/-- Maximum truncated corrupted-triangle ratio
$\lambda_\alpha = \max_{ij \in E} |B_{ij}(\alpha)| / |C_{ij}(\alpha)|$. -/
noncomputable def truncatedMaxBadNeighborRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if hE : G.edgeFinset.Nonempty then
    G.edgeFinset.sup' hE (Sym2.lift ⟨fun u v ↦
      ((truncatedBadNeighborsFinset G Eg α γ u v).card : ℝ) /
        ((wellShapedNeighborsFinset G α γ u v).card : ℝ),
      fun u v ↦ by
        dsimp only; rw [truncatedBadNeighborsFinset_symm, wellShapedNeighborsFinset_symm]⟩)
  else 0

/-- Edgewise upper bound $|B_{uv}(\alpha)| / |C_{uv}(\alpha)| \le \lambda_\alpha$. -/
theorem card_truncatedBad_div_le_truncatedMaxBadNeighborRatio {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V))
    (α : ℝ) (γ : V → V → EuclideanSpace ℝ (Fin 3)) {u v : V} (huv : G.Adj u v) :
    ((truncatedBadNeighborsFinset G Eg α γ u v).card : ℝ) /
        ((wellShapedNeighborsFinset G α γ u v).card : ℝ) ≤
      truncatedMaxBadNeighborRatio G Eg α γ := by
  have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  have hE : G.edgeFinset.Nonempty := ⟨s(u, v), he⟩
  simp only [truncatedMaxBadNeighborRatio, hE, ↓reduceDIte]
  exact Finset.le_sup' (Sym2.lift ⟨fun x y ↦
    ((truncatedBadNeighborsFinset G Eg α γ x y).card : ℝ) /
      ((wellShapedNeighborsFinset G α γ x y).card : ℝ),
    fun x y ↦ by
      dsimp only; rw [truncatedBadNeighborsFinset_symm, wellShapedNeighborsFinset_symm]⟩) he

/-- Global upper bound on `truncatedMaxBadNeighborRatio` from a uniform edgewise bound. -/
theorem truncatedMaxBadNeighborRatio_le_of_forall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V))
    (α : ℝ) (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hE : G.edgeFinset.Nonempty) {c : ℝ}
    (hbd : ∀ u v, G.Adj u v →
      ((truncatedBadNeighborsFinset G Eg α γ u v).card : ℝ) /
        ((wellShapedNeighborsFinset G α γ u v).card : ℝ) ≤ c) :
    truncatedMaxBadNeighborRatio G Eg α γ ≤ c := by
  simp only [truncatedMaxBadNeighborRatio, hE, ↓reduceDIte]
  refine Finset.sup'_le hE _ fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact hbd u v (G.mem_edgeFinset.mp he)

/-- Minimum truncated clean-wedge inconsistency ratio
$\mu_\alpha = \min_{ij \in E_b} \sum_{k \in G_{ij}(\alpha)} \tilde d_{ij,k} /
(|G_{ij}(\alpha)| \tilde s_{ij}^*)$. -/
noncomputable def truncatedMinCleanWedgeRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg Eb : Finset (Sym2 V)) (α : ℝ)
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_symm : ∀ u v, γ v u = -γ u v) : ℝ :=
  if hEb : Eb.Nonempty then
    Eb.inf' hEb (Sym2.lift ⟨fun u v ↦
      (∑ k ∈ truncatedGoodNeighborsFinset G Eg α γ u v, aabEdgeInconsistency γ u v k) /
        (((truncatedGoodNeighborsFinset G Eg α γ u v).card : ℝ) *
          angularCorruption (γ u v) (groundTruthDir tStar u v)),
      fun u v ↦ by
        dsimp only
        rw [truncatedGoodNeighborsFinset_symm,
          Finset.sum_congr rfl (fun k _ ↦ (aabEdgeInconsistency_symm hγ_symm u v k).symm),
          hγ_symm u v, groundTruthDir_symm tStar u v, angularCorruption_neg_neg]⟩)
  else 0

/-- Edgewise lower bound on `truncatedMinCleanWedgeRatio` for `s(u, v) ∈ Eb`. -/
theorem truncatedMinCleanWedgeRatio_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg Eb : Finset (Sym2 V)) (α : ℝ)
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_symm : ∀ u v, γ v u = -γ u v) {u v : V} (huv : s(u, v) ∈ Eb) :
    truncatedMinCleanWedgeRatio G Eg Eb α tStar γ hγ_symm ≤
      (∑ k ∈ truncatedGoodNeighborsFinset G Eg α γ u v, aabEdgeInconsistency γ u v k) /
        (((truncatedGoodNeighborsFinset G Eg α γ u v).card : ℝ) *
          angularCorruption (γ u v) (groundTruthDir tStar u v)) := by
  have hEb : Eb.Nonempty := ⟨s(u, v), huv⟩
  simp only [truncatedMinCleanWedgeRatio, hEb, ↓reduceDIte]
  exact Finset.inf'_le _ huv

/-- Global lower bound on `truncatedMinCleanWedgeRatio` from a uniform edgewise lower bound on
`Eb`. -/
theorem le_truncatedMinCleanWedgeRatio_of_forall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg Eb : Finset (Sym2 V)) (α : ℝ)
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_symm : ∀ u v, γ v u = -γ u v) (hEb : Eb.Nonempty) {c : ℝ}
    (hbd : ∀ u v, s(u, v) ∈ Eb →
      c ≤ (∑ k ∈ truncatedGoodNeighborsFinset G Eg α γ u v, aabEdgeInconsistency γ u v k) /
        (((truncatedGoodNeighborsFinset G Eg α γ u v).card : ℝ) *
          angularCorruption (γ u v) (groundTruthDir tStar u v))) :
    c ≤ truncatedMinCleanWedgeRatio G Eg Eb α tStar γ hγ_symm := by
  simp only [truncatedMinCleanWedgeRatio, hEb, ↓reduceDIte]
  refine Finset.le_inf' hEb _ fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact hbd u v he

/-- **Truncated AAB (T-AAB) Exact Location Recovery Corollary**: on `wellShapedNeighborsFinset
G α γ` ($C_{ij}(\alpha)$), the angle condition $\alpha < \angle(\gamma_{ik}, \gamma_{jk}) <
\pi - \alpha$ holds automatically by construction on every selected triangle, yielding geometric
decay on clean edges and uniform separation on corrupted edges. -/
theorem exact_location_recovery_truncated_aab {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Eg Eb : Finset (Sym2 V))
    (hunion : Eg ∪ Eb = G.edgeFinset)
    (tStar : V → EuclideanSpace ℝ (Fin 3))
    (htStar : ∀ u v, G.Adj u v → tStar u ≠ tStar v)
    (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_symm : ∀ u v, γ v u = -γ u v)
    (hγ_norm : ∀ u v, G.Adj u v → ‖γ u v‖ = 1)
    (hγ_good : ∀ u v, s(u, v) ∈ Eg → γ u v = groundTruthDir tStar u v)
    (hγ_bad : ∀ u v, s(u, v) ∈ Eb → γ u v ≠ groundTruthDir tStar u v)
    {α : ℝ} (hα : 0 < α)
    (hC_ne : ∀ u v, G.Adj u v → (wellShapedNeighborsFinset G α γ u v).Nonempty)
    (hlam_pos : 0 < truncatedMaxBadNeighborRatio G Eg α γ)
    (hmu_pos : 0 < truncatedMinCleanWedgeRatio G Eg Eb α tStar γ hγ_symm)
    (hlam_lt : truncatedMaxBadNeighborRatio G Eg α γ <
      recoveryThreshold (stabilityConst α)
        (truncatedMinCleanWedgeRatio G Eg Eb α tStar γ hγ_symm))
    {β₀ r : ℝ} (hβ₀_pos : 0 < β₀)
    (hβ₀_le : β₀ ≤ 1 / (2 * truncatedMaxBadNeighborRatio G Eg α γ))
    (hr_gt : 1 < r)
    (hr_lt : r < truncatedMinCleanWedgeRatio G Eg Eb α tStar γ hγ_symm *
        (1 - truncatedMaxBadNeighborRatio G Eg α γ) ^ 2 /
      (2 * Real.exp 1 * stabilityConst α * truncatedMaxBadNeighborRatio G Eg α γ)) :
    ∀ t : ℕ,
      (∀ u v, s(u, v) ∈ Eg →
        reweightedAabIter (wellShapedNeighborsFinset G α γ) γ β₀ r t u v ≤
          1 / (2 * β₀ * r ^ t)) ∧
      (∀ u v, s(u, v) ∈ Eb →
        (truncatedMinCleanWedgeRatio G Eg Eb α tStar γ hγ_symm / Real.exp 1) *
            (1 - truncatedMaxBadNeighborRatio G Eg α γ) *
            angularCorruption (γ u v) (groundTruthDir tStar u v) ≤
          reweightedAabIter (wellShapedNeighborsFinset G α γ) γ β₀ r t u v) := by
  have hE_ne : G.edgeFinset.Nonempty := by
    by_contra hE; simp [truncatedMaxBadNeighborRatio, hE] at hlam_pos
  have hN_sub : ∀ u v, wellShapedNeighborsFinset G α γ u v ⊆ commonNeighborsFinset G u v :=
    fun u v k hk ↦ (mem_commonNeighborsFinset G u v k).mpr
      ⟨((mem_wellShapedNeighborsFinset G α γ u v k).mp hk).1,
       ((mem_wellShapedNeighborsFinset G α γ u v k).mp hk).2.1⟩
  have hangle : ∀ u v, s(u, v) ∈ Eg → ∀ k ∈ wellShapedNeighborsFinset G α γ u v,
      α < InnerProductGeometry.angle (γ u k) (γ v k) ∧
        InnerProductGeometry.angle (γ u k) (γ v k) < Real.pi - α :=
    fun u v _ k hk ↦ ⟨((mem_wellShapedNeighborsFinset G α γ u v k).mp hk).2.2.1,
      ((mem_wellShapedNeighborsFinset G α γ u v k).mp hk).2.2.2⟩
  have hB_le : ∀ u v, G.Adj u v →
      (((wellShapedNeighborsFinset G α γ u v \
          (wellShapedNeighborsFinset G α γ u v).filter
            fun k ↦ s(u, k) ∈ Eg ∧ s(v, k) ∈ Eg).card : ℝ) ≤
        truncatedMaxBadNeighborRatio G Eg α γ *
          ((wellShapedNeighborsFinset G α γ u v).card : ℝ)) := fun u v huv ↦
    (div_le_iff₀ (Nat.cast_pos.mpr (hC_ne u v huv).card_pos)).mp
      (card_truncatedBad_div_le_truncatedMaxBadNeighborRatio G Eg α γ huv)
  exact exact_location_recovery_of_selector G Eg Eb hunion hE_ne tStar htStar γ hγ_symm hγ_norm
    hγ_good hγ_bad (wellShapedNeighborsFinset G α γ) hN_sub hC_ne hα hangle hlam_pos hB_le
    hmu_pos (fun u v huv ↦ truncatedMinCleanWedgeRatio_le G Eg Eb α tStar γ hγ_symm huv)
    hlam_lt hβ₀_pos hβ₀_le hr_gt hr_lt

end TruncatedAabRecovery

end Papers.arxiv_2511_02329
