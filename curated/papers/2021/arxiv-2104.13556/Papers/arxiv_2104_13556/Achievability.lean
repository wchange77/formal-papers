module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, "Topological Content
   Delivery with Feedback and Random Receiver Cache", arXiv:2104.13556 (v1),
   https://arxiv.org/abs/2104.13556, DOI: https://doi.org/10.1109/JSAIT.2021.3126209. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13556.SumRateAchievability
public import Papers.arxiv_2104_13556.RegionAchievability

/-!
# Operational Achievability Assembly for Theorem 2 (`THM:Achievability-EIC`)

Assembles the full operational achievability results of Theorem 2 (``,
Sections III.B and V) of Alireza Vahid, *"Topological Content Delivery with Feedback and Random
Receiver Cache"* (`arXiv:2104.13556v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2104_13556.theorem2_sumCapacity_achievable`: Theorem 2, Part 1 — for every
  $0 \le \delta \le 1$ and $0 \le \epsilon \le 1$ satisfying $\epsilon \ge
  \mathrm{sumCapacityThreshold}\,\delta$ (Eq. (18) / ``), there
  exists a rate pair $R$ in the operational `capacityRegion` of `fourTopologyPMF` attaining the
  maximum sum-rate over both `outerBoundRegion` and `capacityRegion`.
- `Papers.arxiv_2104_13556.theorem2_capacityRegion_achievable`: Theorem 2, Part 2 — for every
  $0 \le \delta < 1$ and $0 \le \epsilon \le 1$ satisfying $\epsilon \ge
  \mathrm{capacityRegionThreshold}\,\delta$ (Eq. (19) / ``), the
  operational `capacityRegion` of `fourTopologyPMF` equals `outerBoundRegion` (and
  `symmOuterBoundRegion δ ε`).
- Non-vacuity witnesses on concrete intended-domain parameters (`nonvacuity_figure3_capacityRegion`,
  `nonvacuity_motivatingExample_capacityRegion`, `nonvacuity_theorem3_blockCode`).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2104_13556

section Theorem2Operational

/-- **Theorem 2, Part 1 (``, Sections III.B & V — Sum-Capacity)**:
For the four-topology erasure interference channel with delayed CSIT and random receiver cache
with $0 \le \delta \le 1$, $0 \le \epsilon \le 1$, and
$$\epsilon \ge \frac{1}{1 + \frac{(1 - 2\delta)^+}{1 + \delta}} =
  \mathrm{sumCapacityThreshold}\,\delta,$$
there exists a rate pair $R$ in the operational capacity region $\mathcal{C}$ attaining the
maximum sum-rate over both $\mathcal{C}^{\mathrm{out}}$ and $\mathcal{C}$. -/
theorem theorem2_sumCapacity_achievable (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcond : sumCapacityThreshold δ ≤ ε) :
    ∃ R ∈ capacityRegion (fourTopologyPMF δ hδ0 hδ1) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1),
      IsGreatest ((fun R : ℝ × ℝ ↦ R.1 + R.2) ''
        outerBoundRegion (fourTopologyPMF δ hδ0 hδ1) (fun _ ↦ ε)) (R.1 + R.2) ∧
      IsGreatest ((fun R : ℝ × ℝ ↦ R.1 + R.2) ''
        capacityRegion (fourTopologyPMF δ hδ0 hδ1) (fun _ ↦ ε)
          (fun _ ↦ hε0) (fun _ ↦ hε1)) (R.1 + R.2) := by
  rcases eq_or_lt_of_le hδ1 with rfl | hδlt
  · refine ⟨(0, 0), zero_mem_capacityRegion _ _ (fun _ ↦ hε0) (fun _ ↦ hε1), ?_, ?_⟩
    · rw [outerBoundRegion_fourTopologyPMF_one ε, Set.image_singleton]
      exact isGreatest_singleton
    · rw [capacityRegion_fourTopologyPMF_one_eq_singleton ε hε0 hε1, Set.image_singleton]
      exact isGreatest_singleton
  · obtain ⟨R, hRmem, hRmax, _, _⟩ :=
      sumCapacity_achievable_operational δ ε hδ0 hδlt hε0 hε1 hcond
    refine ⟨R, hRmem, hRmax, ⟨⟨R, hRmem, rfl⟩, ?_⟩⟩
    rintro _ ⟨R', hR', rfl⟩
    exact hRmax.2 ⟨R', theorem1_capacityRegion_subset_outerBoundRegion _ _
      (fun _ ↦ hε0) (fun _ ↦ hε1) hR', rfl⟩

/-- **Theorem 2, Part 2 (``, Sections III.B & V — Capacity Region)**:
For the four-topology erasure interference channel with delayed CSIT and random receiver cache
with $0 \le \delta < 1$, $0 \le \epsilon \le 1$, and
$$\epsilon \ge \max\left\{\frac{1}{1 + \frac{(1 - 2\delta)^+}{1 + \delta}},\,
  \frac{\delta(1 + \delta)}{1 - \delta}\right\} = \mathrm{capacityRegionThreshold}\,\delta,$$
the operational capacity region $\mathcal{C}$ coincides with the outer-bound region
$\mathcal{C}^{\mathrm{out}}$ of Theorem 1 (``). -/
theorem theorem2_capacityRegion_achievable (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcond : capacityRegionThreshold δ ≤ ε) :
    capacityRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) =
      outerBoundRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε) := by
  have hsub := theorem1_capacityRegion_subset_outerBoundRegion
    (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1)
  refine Set.Subset.antisymm hsub ?_
  rw [outerBoundRegion_fourTopologyPMF δ ε hδ0 hδ1]
  have hhalf : δ ≤ 1 / 2 :=
    (lt_half_of_capacityRegionThreshold_le δ ε hδ0 hδ1 hε1 hcond).le
  have hsum : sumCapacityThreshold δ ≤ ε :=
    (sumCapacityThreshold_le_capacityRegionThreshold δ).trans hcond
  have hεpos : 0 < ε :=
    lt_of_le_of_lt (mul_nonneg hδ0 (by linarith))
      ((mul_one_add_lt_sumCapacityThreshold δ hδ0 hhalf).trans_le hsum)
  exact symmOuterBoundRegion_subset_of_convex_downwardClosed δ ε hδ0 hεpos
    (convex_capacityRegion _ _ (fun _ ↦ hε0) (fun _ ↦ hε1))
    (capacityRegion_downward_closed _ _ (fun _ ↦ hε0) (fun _ ↦ hε1))
    (maxSumRatePoint_mem_capacityRegion δ ε hδ0 hhalf hε0 hε1 hsum)
    (cornerPoint1_mem_capacityRegion δ ε hδ0 hδ1 hε0 hε1 hcond)
    (cornerPoint2_mem_capacityRegion δ ε hδ0 hδ1 hε0 hε1 hcond)

end Theorem2Operational

/-! ### Non-vacuity witnesses on intended-domain parameters -/

section NonVacuity

/-- **Non-vacuity witness (Figure 3, $\delta = 1/4, \epsilon = 5/7$)**: the joint hypotheses of
Theorem 2 (Parts 1 and 2) are satisfied at $(\delta, \epsilon) = (1/4, 5/7)$, the operational
capacity region equals `symmOuterBoundRegion (1 / 4) (5 / 7)`, and the strictly positive symmetric
rate pair $(105/176, 105/176)$ belongs to $\mathcal{C}$. -/
theorem nonvacuity_figure3_capacityRegion :
    capacityRegion (fourTopologyPMF (1 / 4) (by norm_num) (by norm_num))
        (fun _ ↦ (5 / 7 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) =
      symmOuterBoundRegion (1 / 4) (5 / 7) ∧
    ((105 / 176 : ℝ), (105 / 176 : ℝ)) ∈
      capacityRegion (fourTopologyPMF (1 / 4) (by norm_num) (by norm_num))
        (fun _ ↦ (5 / 7 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) := by
  have hcond : capacityRegionThreshold (1 / 4) ≤ (5 / 7 : ℝ) := by
    rw [figure3_capacityRegionThreshold_quarter]
  have heq := theorem2_capacityRegion_achievable (1 / 4) (5 / 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hcond
  rw [outerBoundRegion_fourTopologyPMF (1 / 4) (5 / 7) (by norm_num) (by norm_num)] at heq
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpt := maxSumRatePoint_mem_symmOuterBoundRegion (1 / 4) (5 / 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hval : maxSumRatePoint (1 / 4) (5 / 7) = ((105 / 176 : ℝ), (105 / 176 : ℝ)) := by
    rw [maxSumRatePoint_def, maxSumRateCoord_def]; ext <;> norm_num
  rwa [hval] at hpt

/-- **Non-vacuity witness (Section V.A motivating example, $\delta = 1/5, \epsilon = 2/3$)**:
both Theorem 2 Part 1 and Part 2 apply at $(\delta, \epsilon) = (1/5, 2/3)$, achieving the
strictly positive maximum sum-rate pair $(108/175, 108/175) \in \mathcal{C}$. -/
theorem nonvacuity_motivatingExample_capacityRegion :
    capacityRegion (fourTopologyPMF (1 / 5) (by norm_num) (by norm_num))
        (fun _ ↦ (2 / 3 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) =
      symmOuterBoundRegion (1 / 5) (2 / 3) ∧
    ((108 / 175 : ℝ), (108 / 175 : ℝ)) ∈
      capacityRegion (fourTopologyPMF (1 / 5) (by norm_num) (by norm_num))
        (fun _ ↦ (2 / 3 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) := by
  have hcond : capacityRegionThreshold (1 / 5) ≤ (2 / 3 : ℝ) := by
    rw [capacityRegionThreshold_def, motivatingExample_sumCapacityThreshold]
    exact max_le le_rfl (by norm_num)
  have heq := theorem2_capacityRegion_achievable (1 / 5) (2 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hcond
  rw [outerBoundRegion_fourTopologyPMF (1 / 5) (2 / 3) (by norm_num) (by norm_num)] at heq
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpt := maxSumRatePoint_mem_symmOuterBoundRegion (1 / 5) (2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hval : maxSumRatePoint (1 / 5) (2 / 3) = ((108 / 175 : ℝ), (108 / 175 : ℝ)) := by
    rw [maxSumRatePoint_def, motivatingExample_maxSumRateCoord.1]
  rwa [hval] at hpt

/-- **Non-vacuity witness for Theorem 3 (`DelayedCSITBlockCode.theorem3_leakage_bound`)**:
exhibits a concrete nontrivial delayed-CSIT block code with $n = 2$ channel uses and $m = (1, 1)$
message bits on `fourTopologyPMF (1 / 4)` with $\epsilon = (5/7, 5/7)$, with strictly positive
leakage coefficient $\beta_1 = 4 / 7$. -/
theorem nonvacuity_theorem3_blockCode :
    ∃ (code : DelayedCSITBlockCode 2 (fun _ ↦ 1)),
      leakageCoeff (fourTopologyPMF (1 / 4) (by norm_num) (by norm_num))
          (fun _ ↦ (5 / 7 : ℝ)) 0 = 4 / 7 ∧
      leakageCoeff (fourTopologyPMF (1 / 4) (by norm_num) (by norm_num))
          (fun _ ↦ (5 / 7 : ℝ)) 0 *
        rvCondEntropy2
          (codeJointPMF (fourTopologyPMF (1 / 4) (by norm_num) (by norm_num))
            (fun _ ↦ (5 / 7 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 2 (fun _ ↦ 1))
          (fun ω ↦ code.rxTrajectory ω 0)
          (fun ω ↦ (ω.1 (otherUser 0), ω.2.1 0, ω.2.1 1, ω.2.2)) ≤
        rvCondEntropy2
          (codeJointPMF (fourTopologyPMF (1 / 4) (by norm_num) (by norm_num))
            (fun _ ↦ (5 / 7 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 2 (fun _ ↦ 1))
          (fun ω ↦ code.rxTrajectory ω (otherUser 0))
          (fun ω ↦ (cacheSideInfo ω 0, ω.1 (otherUser 0), ω.2.1 (otherUser 0), ω.2.2)) +
        (1 + code.decodingErrorProb
          (fourTopologyPMF (1 / 4) (by norm_num) (by norm_num))
          (fun _ ↦ (5 / 7 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 0 * (1 : ℝ)) := by
  let code : DelayedCSITBlockCode 2 (fun _ ↦ 1) :=
    { encode := fun _ _ w _ _ ↦ w 0
      decode := fun _ y _ _ _ _ ↦ y 0 }
  refine ⟨code, ?_, ?_⟩
  · rw [leakageCoeff_fourTopologyPMF (1 / 4) (5 / 7) (by norm_num) (by norm_num) 0]
    norm_num
  · simpa using code.theorem3_leakage_bound
      (fourTopologyPMF (1 / 4) (by norm_num) (by norm_num))
      (fun _ ↦ (5 / 7 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 0

end NonVacuity

end Papers.arxiv_2104_13556

end
