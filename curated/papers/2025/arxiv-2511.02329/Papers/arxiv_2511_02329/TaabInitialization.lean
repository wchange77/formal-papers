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

public import Papers.arxiv_2511_02329.CleanEdgeStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# T-AAB Weight Initialization, Camera-Network Stability, and Recovery Ratios

This module formalizes the Truncated All-About-that-Base (T-AAB) initialization (`sec:optimize`
and `alg:main`), the camera-network clean-edge cycle-inconsistency stability bound (`thm:dijk`),
and the graph-theoretic partition ratios ($\lambda$, $\mu$, and the recovery threshold of
`thm:main`) from `arXiv:2511.02329v1`:

1. **Well-shaped triangle truncation & reweighted AAB**: `defaultTaabAngle` ($\arcsin(0.6)$),
   `wellShapedNeighborsFinset` $C_{ij}(\alpha)$, `aabEdgeInconsistency` $\tilde d_{ij,k}$,
   `reweightedAabIter` $\tilde s_{ij,t}$, and `cycleSyncInit` ($w_{ij}^{(0)} = \exp(-20\,\tilde
   s_{ij})$).
2. **Camera-network clean-edge stability (`thm:dijk`)**: `groundTruthDir_mem_aabConeSet`,
   `aabEdgeInconsistency_cleanTriangle_eq_zero`, and `thm_dijk_cleanEdge`.
3. **Clean/corrupted neighbor partitions and threshold bounds**: `goodCommonNeighborsFinset`,
   `badCommonNeighborsFinset`, `maxBadNeighborRatio` ($\lambda$), `minCleanWedgeRatio` ($\mu$),
   `recoveryThreshold_bounds`, and `recoveryThreshold_eq_inv`.
-/

public section

namespace Papers.arxiv_2511_02329

open Real

private lemma norm_groundTruthDir_of_ne' {V : Type*} {tStar : V → EuclideanSpace ℝ (Fin 3)}
    {i j : V} (hij : tStar i ≠ tStar j) :
    ‖groundTruthDir tStar i j‖ = 1 := by
  rw [groundTruthDir_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij))

private lemma commonNeighborsFinset_symm' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    commonNeighborsFinset G j i = commonNeighborsFinset G i j := by
  ext k
  simp [and_comm]

/-! ### 1. T-AAB Truncation, Reweighted AAB Iteration, and Cycle-Sync Initialization -/

section TaabInitialization

/-- Default T-AAB angle truncation threshold $\arcsin(0.6)$ used to filter ill-shaped
triangles in weight initialization. -/
noncomputable def defaultTaabAngle : ℝ :=
  Real.arcsin (3 / 5 : ℝ)

/-- Definitional unfolding of `defaultTaabAngle`. -/
theorem defaultTaabAngle_def : defaultTaabAngle = Real.arcsin (3 / 5 : ℝ) := by rfl

/-- Positivity and upper bound `defaultTaabAngle ∈ (0, π / 2)`. -/
theorem defaultTaabAngle_mem_Ioo : defaultTaabAngle ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  rw [defaultTaabAngle_def]
  exact ⟨Real.arcsin_pos.mpr (by norm_num),
    Real.arcsin_lt_pi_div_two.mpr (by norm_num)⟩

/-- Well-shaped common neighbors $C_{ij}(\alpha) = \{k \in N_{ij} \mid \alpha < \angle(\gamma_{ik},
\gamma_{jk}) < \pi - \alpha\}$ used by Truncated AAB (T-AAB). -/
noncomputable def wellShapedNeighborsFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) : Finset V := by
  classical
  exact (commonNeighborsFinset G i j).filter fun k ↦
    α < InnerProductGeometry.angle (γ i k) (γ j k) ∧
      InnerProductGeometry.angle (γ i k) (γ j k) < Real.pi - α

/-- Membership characterization for `wellShapedNeighborsFinset`. -/
@[simp, grind =]
theorem mem_wellShapedNeighborsFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    k ∈ wellShapedNeighborsFinset G α γ i j ↔
      G.Adj i k ∧ G.Adj j k ∧
        α < InnerProductGeometry.angle (γ i k) (γ j k) ∧
        InnerProductGeometry.angle (γ i k) (γ j k) < Real.pi - α := by
  classical
  simp [wellShapedNeighborsFinset, and_assoc]

/-- Symmetry of `wellShapedNeighborsFinset` in `i` and `j`. -/
theorem wellShapedNeighborsFinset_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    wellShapedNeighborsFinset G α γ j i = wellShapedNeighborsFinset G α γ i j := by
  ext k
  simp only [mem_wellShapedNeighborsFinset, InnerProductGeometry.angle_comm (γ j k) (γ i k)]
  tauto

/-- Triangle AAB inconsistency $\tilde d_{ij,k}$ on a directed triple `(i, j, k)`. -/
noncomputable def aabEdgeInconsistency {V : Type*}
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) : ℝ :=
  aabInconsistency (γ i j) (γ j k) (γ k i)

/-- Definitional unfolding of `aabEdgeInconsistency`. -/
theorem aabEdgeInconsistency_def {V : Type*}
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    aabEdgeInconsistency γ i j k = aabInconsistency (γ i j) (γ j k) (γ k i) := by rfl

/-- Negating all three direction arguments and swapping the second and third leaves
`aabInconsistency` unchanged. -/
theorem aabInconsistency_neg_swap (a b c : EuclideanSpace ℝ (Fin 3)) :
    aabInconsistency (-a) (-c) (-b) = aabInconsistency a b c := by
  have hcone : aabConeSet (-c) (-b) = Neg.neg '' aabConeSet b c := by
    ext ω
    simp only [Set.mem_image, mem_aabConeSet_iff]
    constructor
    · rintro ⟨hω, x, y, z, hx, hy, hz, hsum⟩
      refine ⟨-ω, ⟨by simpa [norm_neg] using hω, x, z, y, hx, hz, hy, ?_⟩, neg_neg ω⟩
      have hneg : -(x • ω + y • (-c) + z • (-b)) = 0 := by rw [hsum, neg_zero]
      simpa only [neg_add, smul_neg, neg_neg] using by
        rw [← hneg]; module
    · rintro ⟨η, ⟨hη, x, y, z, hx, hy, hz, hsum⟩, rfl⟩
      refine ⟨by simpa [norm_neg] using hη, x, z, y, hx, hz, hy, ?_⟩
      have hneg : -(x • η + y • b + z • c) = 0 := by rw [hsum, neg_zero]
      simpa only [neg_add, smul_neg, neg_neg] using by
        rw [← hneg]; module
  rw [aabInconsistency_def, aabInconsistency_def, hcone, Set.image_image]
  congr 1
  ext r
  simp [InnerProductGeometry.angle_neg_neg]

/-- Symmetry of `aabEdgeInconsistency` in `(i, j)` when `γ` is antisymmetric. -/
theorem aabEdgeInconsistency_symm {V : Type*}
    {γ : V → V → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ v u = -γ u v) (i j k : V) :
    aabEdgeInconsistency γ j i k = aabEdgeInconsistency γ i j k := by
  rw [aabEdgeInconsistency_def, aabEdgeInconsistency_def, hγ i j, hγ k i, hγ j k]
  exact aabInconsistency_neg_swap (γ i j) (γ j k) (γ k i)

/-- Nonnegativity of `aabEdgeInconsistency`. -/
theorem aabEdgeInconsistency_nonneg {V : Type*}
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    0 ≤ aabEdgeInconsistency γ i j k :=
  aabInconsistency_nonneg _ _ _

/-- Iteratively reweighted AAB corruption estimator $\tilde s_{ij,t}$ using common-neighbor
selector `N`, initial uniform average at `t = 0`, and exponential reweighting with inverse
temperature schedule `β₀ * r ^ t` at step `t + 1`. -/
noncomputable def reweightedAabIter {V : Type*}
    (N : V → V → Finset V) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (β₀ r : ℝ) : ℕ → V → V → ℝ
  | 0, i, j =>
      (∑ k ∈ N i j, aabEdgeInconsistency γ i j k) / ((N i j).card : ℝ)
  | t + 1, i, j =>
      (∑ k ∈ N i j,
          Real.exp (-(β₀ * r ^ t) *
            (reweightedAabIter N γ β₀ r t i k + reweightedAabIter N γ β₀ r t j k)) *
            aabEdgeInconsistency γ i j k) /
        (∑ k ∈ N i j,
          Real.exp (-(β₀ * r ^ t) *
            (reweightedAabIter N γ β₀ r t i k + reweightedAabIter N γ β₀ r t j k)))

/-- Unfolding of `reweightedAabIter` at `t = 0`. -/
theorem reweightedAabIter_zero {V : Type*}
    (N : V → V → Finset V) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (β₀ r : ℝ) (i j : V) :
    reweightedAabIter N γ β₀ r 0 i j =
      (∑ k ∈ N i j, aabEdgeInconsistency γ i j k) / ((N i j).card : ℝ) := by rfl

/-- Unfolding of `reweightedAabIter` at `t + 1`. -/
theorem reweightedAabIter_succ {V : Type*}
    (N : V → V → Finset V) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (β₀ r : ℝ) (t : ℕ) (i j : V) :
    reweightedAabIter N γ β₀ r (t + 1) i j =
      (∑ k ∈ N i j,
          Real.exp (-(β₀ * r ^ t) *
            (reweightedAabIter N γ β₀ r t i k + reweightedAabIter N γ β₀ r t j k)) *
            aabEdgeInconsistency γ i j k) /
        (∑ k ∈ N i j,
          Real.exp (-(β₀ * r ^ t) *
            (reweightedAabIter N γ β₀ r t i k + reweightedAabIter N γ β₀ r t j k))) := by rfl

/-- Nonnegativity of `reweightedAabIter` for every step `t : ℕ`. -/
theorem reweightedAabIter_nonneg {V : Type*}
    (N : V → V → Finset V) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (β₀ r : ℝ) (t : ℕ) (i j : V) :
    0 ≤ reweightedAabIter N γ β₀ r t i j := by
  cases t with
  | zero =>
    rw [reweightedAabIter_zero]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ aabEdgeInconsistency_nonneg γ i j k)
      (Nat.cast_nonneg _)
  | succ k =>
    rw [reweightedAabIter_succ]
    refine div_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun m _ ↦
        mul_nonneg (Real.exp_pos _).le (aabEdgeInconsistency_nonneg γ i j m)
    · exact Finset.sum_nonneg fun m _ ↦ (Real.exp_pos _).le

/-- Symmetry of `reweightedAabIter` in `(i, j)` whenever `N` is symmetric and `γ` is
antisymmetric. -/
theorem reweightedAabIter_symm {V : Type*}
    {N : V → V → Finset V} (hN : ∀ u v, N v u = N u v)
    {γ : V → V → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ v u = -γ u v)
    (β₀ r : ℝ) (t : ℕ) (i j : V) :
    reweightedAabIter N γ β₀ r t j i = reweightedAabIter N γ β₀ r t i j := by
  cases t with
  | zero =>
    rw [reweightedAabIter_zero, reweightedAabIter_zero, hN j i]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ aabEdgeInconsistency_symm hγ i j k
  | succ m =>
    rw [reweightedAabIter_succ, reweightedAabIter_succ, hN j i]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm (reweightedAabIter N γ β₀ r m j k) (reweightedAabIter N γ β₀ r m i k),
        aabEdgeInconsistency_symm hγ i j k]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm (reweightedAabIter N γ β₀ r m j k) (reweightedAabIter N γ β₀ r m i k)]

/-- Initial `CycleSyncState` built from T-AAB scores $\tilde s_{ij}$ via the paper's initial
edge weights $w_{ij}^{(0)} = \exp(-20\,\tilde s_{ij})$. -/
noncomputable def cycleSyncInit {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β₀ r : ℝ) (tTaab : ℕ)
    (initLoc : V → EuclideanSpace ℝ (Fin 3)) (initScales : Sym2 V → ℝ) : CycleSyncState V :=
  let sInit := reweightedAabIter (wellShapedNeighborsFinset G α γ) γ β₀ r tTaab
  { step := 0
    weights := Sym2.lift ⟨fun u v ↦ Real.exp (-20 * sInit u v), fun u v ↦ by
      dsimp only [sInit]
      rw [reweightedAabIter_symm (wellShapedNeighborsFinset_symm G α γ) hγ]⟩
    locations := initLoc
    scales := initScales }

/-- Step index of `cycleSyncInit` is `0`. -/
@[simp]
theorem cycleSyncInit_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β₀ r : ℝ) (tTaab : ℕ)
    (initLoc : V → EuclideanSpace ℝ (Fin 3)) (initScales : Sym2 V → ℝ) :
    (cycleSyncInit G α γ hγ β₀ r tTaab initLoc initScales).step = 0 := by rfl

/-- Evaluation of the T-AAB initial edge weight `(cycleSyncInit ...).weights s(u, v)`. -/
@[simp]
theorem cycleSyncInit_weights_mk {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β₀ r : ℝ) (tTaab : ℕ)
    (initLoc : V → EuclideanSpace ℝ (Fin 3)) (initScales : Sym2 V → ℝ) (u v : V) :
    (cycleSyncInit G α γ hγ β₀ r tTaab initLoc initScales).weights s(u, v) =
      Real.exp (-20 *
        reweightedAabIter (wellShapedNeighborsFinset G α γ) γ β₀ r tTaab u v) := by rfl

/-- Locations field of `cycleSyncInit` equals `initLoc`. -/
@[simp]
theorem cycleSyncInit_locations {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β₀ r : ℝ) (tTaab : ℕ)
    (initLoc : V → EuclideanSpace ℝ (Fin 3)) (initScales : Sym2 V → ℝ) :
    (cycleSyncInit G α γ hγ β₀ r tTaab initLoc initScales).locations = initLoc := by rfl

/-- Scales field of `cycleSyncInit` equals `initScales`. -/
@[simp]
theorem cycleSyncInit_scales {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β₀ r : ℝ) (tTaab : ℕ)
    (initLoc : V → EuclideanSpace ℝ (Fin 3)) (initScales : Sym2 V → ℝ) :
    (cycleSyncInit G α γ hγ β₀ r tTaab initLoc initScales).scales = initScales := by rfl

/-- Strict positivity of every initial edge weight in `cycleSyncInit`. -/
theorem cycleSyncInit_weights_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β₀ r : ℝ) (tTaab : ℕ)
    (initLoc : V → EuclideanSpace ℝ (Fin 3)) (initScales : Sym2 V → ℝ) (e : Sym2 V) :
    0 < (cycleSyncInit G α γ hγ β₀ r tTaab initLoc initScales).weights e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [cycleSyncInit_weights_mk]
    exact Real.exp_pos _

end TaabInitialization

/-! ### 2. Camera-Network Clean-Edge Stability (Theorem A.1) -/

section CameraCleanEdgeStability

/-- Any three distinct camera centers `(tStar i, tStar j, tStar k)` satisfy the positive
spherical cone relation `groundTruthDir tStar i j ∈ aabConeSet (groundTruthDir tStar j k)
(groundTruthDir tStar k i)`. -/
theorem groundTruthDir_mem_aabConeSet {V : Type*}
    {tStar : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (hij : tStar i ≠ tStar j) (hjk : tStar j ≠ tStar k) (hki : tStar k ≠ tStar i) :
    groundTruthDir tStar i j ∈
      aabConeSet (groundTruthDir tStar j k) (groundTruthDir tStar k i) := by
  rw [mem_aabConeSet_iff]
  refine ⟨norm_groundTruthDir_of_ne' hij,
    ‖tStar i - tStar j‖, ‖tStar j - tStar k‖, ‖tStar k - tStar i‖,
    norm_pos_iff.mpr (sub_ne_zero.mpr hij),
    norm_pos_iff.mpr (sub_ne_zero.mpr hjk),
    norm_pos_iff.mpr (sub_ne_zero.mpr hki), ?_⟩
  have hterm : ∀ a b : V, ‖tStar a - tStar b‖ • groundTruthDir tStar a b = tStar a - tStar b :=
    fun a b ↦ by
      rw [groundTruthDir_def, smul_smul]
      by_cases h : ‖tStar a - tStar b‖ = 0
      · rw [h, zero_mul, zero_smul]
        exact (norm_eq_zero.mp h).symm
      · rw [mul_inv_cancel₀ h, one_smul]
  rw [hterm i j, hterm j k, hterm k i]
  abel

/-- On any clean triangle `(i, j, k)` with pairwise distinct ground-truth camera centers,
`aabEdgeInconsistency γ i j k = 0`. -/
theorem aabEdgeInconsistency_cleanTriangle_eq_zero {V : Type*}
    {tStar : V → EuclideanSpace ℝ (Fin 3)} {γ : V → V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (htij : tStar i ≠ tStar j) (htjk : tStar j ≠ tStar k) (htki : tStar k ≠ tStar i)
    (hij : γ i j = groundTruthDir tStar i j)
    (hjk : γ j k = groundTruthDir tStar j k)
    (hki : γ k i = groundTruthDir tStar k i) :
    aabEdgeInconsistency γ i j k = 0 := by
  rw [aabEdgeInconsistency_def, hij, hjk, hki]
  exact aabInconsistency_eq_zero_of_mem (groundTruthDir_mem_aabConeSet htij htjk htki)

/-- **Theorem A.1 (`thm:dijk`) in camera-network form**: if edge `(i, j)` is clean, `k` is a
common neighbor with $\alpha < \angle(\gamma_{ik}, \gamma_{jk}) < \pi - \alpha$ ($\alpha > 0$),
and ground-truth camera centers on triangle `(i, j, k)` are pairwise distinct, then
$\tilde d_{ij,k} \le C_\alpha (\tilde s_{ik}^* + \tilde s_{jk}^*)$. -/
theorem thm_dijk_cleanEdge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {tStar : V → EuclideanSpace ℝ (Fin 3)} {γ : V → V → EuclideanSpace ℝ (Fin 3)}
    (hγ_symm : ∀ u v, γ v u = -γ u v)
    (hγ_norm : ∀ u v, G.Adj u v → ‖γ u v‖ = 1)
    (htStar : ∀ u v, G.Adj u v → tStar u ≠ tStar v)
    {α : ℝ} (hα : 0 < α) {i j k : V}
    (hij_adj : G.Adj i j) (hk : k ∈ commonNeighborsFinset G i j)
    (hij_clean : γ i j = groundTruthDir tStar i j)
    (hθ_lo : α < InnerProductGeometry.angle (γ i k) (γ j k))
    (hθ_hi : InnerProductGeometry.angle (γ i k) (γ j k) < Real.pi - α) :
    aabEdgeInconsistency γ i j k ≤
      stabilityConst α *
        (angularCorruption (γ i k) (groundTruthDir tStar i k) +
          angularCorruption (γ j k) (groundTruthDir tStar j k)) := by
  rw [mem_commonNeighborsFinset] at hk
  rcases hk with ⟨hik_adj, hjk_adj⟩
  have htij : tStar i ≠ tStar j := htStar i j hij_adj
  have htik : tStar i ≠ tStar k := htStar i k hik_adj
  have htjk : tStar j ≠ tStar k := htStar j k hjk_adj
  have hcone : groundTruthDir tStar i j ∈
      aabConeSet (-groundTruthDir tStar k j) (-groundTruthDir tStar i k) := by
    rw [← groundTruthDir_symm tStar k j, ← groundTruthDir_symm tStar i k]
    exact groundTruthDir_mem_aabConeSet htij htjk htik.symm
  have hθ_lo' : α < InnerProductGeometry.angle (γ i k) (-γ k j) := by
    rwa [← hγ_symm k j]
  have hθ_hi' : InnerProductGeometry.angle (γ i k) (-γ k j) < Real.pi - α := by
    rwa [← hγ_symm k j]
  have hbound := aabInconsistency_le_stabilityConst_mul_add hα
    (hγ_norm i k hik_adj) (hγ_norm k j hjk_adj.symm)
    (norm_groundTruthDir_of_ne' htik) (norm_groundTruthDir_of_ne' htjk.symm)
    hcone hθ_lo' hθ_hi'
  have heq_lhs : aabInconsistency (groundTruthDir tStar i j) (-γ k j) (-γ i k) =
      aabEdgeInconsistency γ i j k := by
    rw [aabEdgeInconsistency_def, hij_clean, ← hγ_symm k j, ← hγ_symm i k]
  have heq_rhs : angularCorruption (-γ k j) (-groundTruthDir tStar k j) =
      angularCorruption (γ j k) (groundTruthDir tStar j k) := by
    rw [← hγ_symm k j, ← groundTruthDir_symm tStar k j]
  rwa [heq_lhs, heq_rhs] at hbound

end CameraCleanEdgeStability

/-! ### 3. Neighbor Partitions and Exact-Recovery Threshold Bounds -/

section RecoveryRatios

/-- Clean common neighbors $G_{ij} = \{k \in N_{ij} \mid ik, jk \in E_g\}$ of vertices `i, j`. -/
def goodCommonNeighborsFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (i j : V) : Finset V :=
  (commonNeighborsFinset G i j).filter fun k ↦ s(i, k) ∈ Eg ∧ s(j, k) ∈ Eg

/-- Membership characterization for `goodCommonNeighborsFinset`. -/
@[simp, grind =]
theorem mem_goodCommonNeighborsFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (i j k : V) :
    k ∈ goodCommonNeighborsFinset G Eg i j ↔
      G.Adj i k ∧ G.Adj j k ∧ s(i, k) ∈ Eg ∧ s(j, k) ∈ Eg := by
  simp [goodCommonNeighborsFinset, and_assoc]

/-- Symmetry of `goodCommonNeighborsFinset` in `i` and `j`. -/
theorem goodCommonNeighborsFinset_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (i j : V) :
    goodCommonNeighborsFinset G Eg j i = goodCommonNeighborsFinset G Eg i j := by
  ext k
  simp only [mem_goodCommonNeighborsFinset]
  tauto

/-- Corrupted common neighbors $B_{ij} = N_{ij} \setminus G_{ij}$ of vertices `i, j`. -/
def badCommonNeighborsFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (i j : V) : Finset V :=
  commonNeighborsFinset G i j \ goodCommonNeighborsFinset G Eg i j

/-- Membership characterization for `badCommonNeighborsFinset`. -/
@[simp, grind =]
theorem mem_badCommonNeighborsFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (i j k : V) :
    k ∈ badCommonNeighborsFinset G Eg i j ↔
      G.Adj i k ∧ G.Adj j k ∧ ¬ (s(i, k) ∈ Eg ∧ s(j, k) ∈ Eg) := by
  simp only [badCommonNeighborsFinset, Finset.mem_sdiff, mem_commonNeighborsFinset,
    mem_goodCommonNeighborsFinset]
  tauto

/-- Symmetry of `badCommonNeighborsFinset` in `i` and `j`. -/
theorem badCommonNeighborsFinset_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (i j : V) :
    badCommonNeighborsFinset G Eg j i = badCommonNeighborsFinset G Eg i j := by
  rw [badCommonNeighborsFinset, badCommonNeighborsFinset, commonNeighborsFinset_symm',
    goodCommonNeighborsFinset_symm]

/-- Partition cardinality identity `|G_{ij}| + |B_{ij}| = |N_{ij}|`. -/
theorem card_good_add_card_bad {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) (i j : V) :
    (goodCommonNeighborsFinset G Eg i j).card + (badCommonNeighborsFinset G Eg i j).card =
      (commonNeighborsFinset G i j).card := by
  rw [badCommonNeighborsFinset, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

/-- Maximum corrupted-triangle ratio $\lambda = \max_{ij \in E} |B_{ij}| / |N_{ij}|$. -/
noncomputable def maxBadNeighborRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) : ℝ :=
  if hE : G.edgeFinset.Nonempty then
    G.edgeFinset.sup' hE (Sym2.lift ⟨fun u v ↦
      ((badCommonNeighborsFinset G Eg u v).card : ℝ) /
        ((commonNeighborsFinset G u v).card : ℝ),
      fun u v ↦ by dsimp only; rw [badCommonNeighborsFinset_symm, commonNeighborsFinset_symm']⟩)
  else 0

/-- Edgewise upper bound $|B_{uv}| / |N_{uv}| \le \lambda$ for every adjacent pair `u, v`. -/
theorem card_bad_div_card_common_le_maxBadNeighborRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) {u v : V}
    (huv : G.Adj u v) :
    ((badCommonNeighborsFinset G Eg u v).card : ℝ) /
        ((commonNeighborsFinset G u v).card : ℝ) ≤
      maxBadNeighborRatio G Eg := by
  have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  have hE : G.edgeFinset.Nonempty := ⟨s(u, v), he⟩
  simp only [maxBadNeighborRatio, hE, ↓reduceDIte]
  exact Finset.le_sup' (Sym2.lift ⟨fun x y ↦
    ((badCommonNeighborsFinset G Eg x y).card : ℝ) /
      ((commonNeighborsFinset G x y).card : ℝ),
    fun x y ↦ by dsimp only; rw [badCommonNeighborsFinset_symm, commonNeighborsFinset_symm']⟩) he

/-- Global upper bound on `maxBadNeighborRatio` from a uniform edgewise bound. -/
theorem maxBadNeighborRatio_le_of_forall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V))
    (hE : G.edgeFinset.Nonempty) {c : ℝ}
    (hbd : ∀ u v, G.Adj u v →
      ((badCommonNeighborsFinset G Eg u v).card : ℝ) /
        ((commonNeighborsFinset G u v).card : ℝ) ≤ c) :
    maxBadNeighborRatio G Eg ≤ c := by
  simp only [maxBadNeighborRatio, hE, ↓reduceDIte]
  refine Finset.sup'_le hE _ fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact hbd u v (G.mem_edgeFinset.mp he)

/-- Nonnegativity of `maxBadNeighborRatio`. -/
theorem maxBadNeighborRatio_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V)) :
    0 ≤ maxBadNeighborRatio G Eg := by
  by_cases hE : G.edgeFinset.Nonempty
  · obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u v =>
      exact le_trans (by positivity)
        (card_bad_div_card_common_le_maxBadNeighborRatio G Eg (G.mem_edgeFinset.mp he))
  · simp [maxBadNeighborRatio, hE]

/-- Positivity of `maxBadNeighborRatio` implies `G.edgeFinset` is nonempty. -/
theorem edgeFinset_nonempty_of_maxBadNeighborRatio_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg : Finset (Sym2 V))
    (hpos : 0 < maxBadNeighborRatio G Eg) :
    G.edgeFinset.Nonempty := by
  by_contra hE
  simp [maxBadNeighborRatio, hE] at hpos

/-- Minimum clean-wedge inconsistency ratio
$\mu = \min_{ij \in E_b} \sum_{k \in G_{ij}} \tilde d_{ij,k} / (|G_{ij}| \tilde s_{ij}^*)$. -/
noncomputable def minCleanWedgeRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg Eb : Finset (Sym2 V))
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_symm : ∀ u v, γ v u = -γ u v) : ℝ :=
  if hEb : Eb.Nonempty then
    Eb.inf' hEb (Sym2.lift ⟨fun u v ↦
      (∑ k ∈ goodCommonNeighborsFinset G Eg u v, aabEdgeInconsistency γ u v k) /
        (((goodCommonNeighborsFinset G Eg u v).card : ℝ) *
          angularCorruption (γ u v) (groundTruthDir tStar u v)),
      fun u v ↦ by
        dsimp only
        rw [goodCommonNeighborsFinset_symm]
        have hsum : (∑ k ∈ goodCommonNeighborsFinset G Eg v u,
            aabEdgeInconsistency γ u v k) =
            ∑ k ∈ goodCommonNeighborsFinset G Eg v u, aabEdgeInconsistency γ v u k :=
          Finset.sum_congr rfl fun k _ ↦ (aabEdgeInconsistency_symm hγ_symm u v k).symm
        have hang : angularCorruption (γ u v) (groundTruthDir tStar u v) =
            angularCorruption (γ v u) (groundTruthDir tStar v u) := by
          rw [hγ_symm u v, groundTruthDir_symm tStar u v, angularCorruption_neg_neg]
        rw [hsum, hang]⟩)
  else 0

/-- Edgewise lower bound on `minCleanWedgeRatio` for every edge `s(u, v) ∈ Eb`. -/
theorem minCleanWedgeRatio_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg Eb : Finset (Sym2 V))
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_symm : ∀ u v, γ v u = -γ u v) {u v : V} (huv : s(u, v) ∈ Eb) :
    minCleanWedgeRatio G Eg Eb tStar γ hγ_symm ≤
      (∑ k ∈ goodCommonNeighborsFinset G Eg u v, aabEdgeInconsistency γ u v k) /
        (((goodCommonNeighborsFinset G Eg u v).card : ℝ) *
          angularCorruption (γ u v) (groundTruthDir tStar u v)) := by
  have hEb : Eb.Nonempty := ⟨s(u, v), huv⟩
  simp only [minCleanWedgeRatio, hEb, ↓reduceDIte]
  exact Finset.inf'_le _ huv

/-- Global lower bound on `minCleanWedgeRatio` from a uniform edgewise lower bound on `Eb`. -/
theorem le_minCleanWedgeRatio_of_forall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Eg Eb : Finset (Sym2 V))
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ_symm : ∀ u v, γ v u = -γ u v) (hEb : Eb.Nonempty) {c : ℝ}
    (hbd : ∀ u v, s(u, v) ∈ Eb →
      c ≤ (∑ k ∈ goodCommonNeighborsFinset G Eg u v, aabEdgeInconsistency γ u v k) /
        (((goodCommonNeighborsFinset G Eg u v).card : ℝ) *
          angularCorruption (γ u v) (groundTruthDir tStar u v))) :
    c ≤ minCleanWedgeRatio G Eg Eb tStar γ hγ_symm := by
  simp only [minCleanWedgeRatio, hEb, ↓reduceDIte]
  refine Finset.le_inf' hEb _ fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact hbd u v he

/-- Algebraic bound from the threshold condition of Theorem 2.1: whenever `0 < C`, `0 < μ`,
and `lam < recoveryThreshold C μ`, we have `lam < 1` and
`2 * e * C * lam < μ * (1 - lam) ^ 2` (so `1 < μ * (1 - lam) ^ 2 / (2 * e * C * lam)` when
`0 < lam`). -/
theorem recoveryThreshold_bounds {C μ lam : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    (hlam : lam < recoveryThreshold C μ) :
    lam < 1 ∧ 2 * Real.exp 1 * C * lam ≤ μ * (1 - lam) ^ 2 ∧
      (0 < lam → 2 * Real.exp 1 * C * lam < μ * (1 - lam) ^ 2) := by
  set K : ℝ := Real.exp 1 * C / μ
  have hK : 0 < K := div_pos (mul_pos (Real.exp_pos 1) hC) hμ
  have hsqrt_eq : Real.sqrt (Real.exp 1 * C * (2 * μ + Real.exp 1 * C)) / μ =
      Real.sqrt (K * (2 + K)) := by
    have hmul : Real.exp 1 * C * (2 * μ + Real.exp 1 * C) =
        μ ^ 2 * (K * (2 + K)) := by
      dsimp [K]
      field_simp [hμ.ne']
    rw [hmul, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le, mul_div_cancel_left₀ _ hμ.ne']
  have hthr_eq : recoveryThreshold C μ = 1 + K - Real.sqrt (K * (2 + K)) := by
    rw [recoveryThreshold_def, hsqrt_eq]
  have hlam_K : lam < 1 + K - Real.sqrt (K * (2 + K)) := hthr_eq ▸ hlam
  have hlt1 : lam < 1 := by
    have hsq : K ^ 2 < K * (2 + K) := by nlinarith only [hK]
    have hK_lt : K < Real.sqrt (K * (2 + K)) := Real.lt_sqrt_of_sq_lt hsq
    linarith only [hlam_K, hK_lt]
  have hrad_nonneg : 0 ≤ K * (2 + K) := by positivity
  have hgap : Real.sqrt (K * (2 + K)) < 1 + K - lam := by linarith only [hlam_K]
  have hquad_K : 2 * K * lam < (1 - lam) ^ 2 := by
    have hsq_lt : K * (2 + K) < (1 + K - lam) ^ 2 := by
      nlinarith only [hgap, Real.sqrt_nonneg (K * (2 + K)), Real.mul_self_sqrt hrad_nonneg]
    linarith only [hsq_lt]
  have hquad_strict : 2 * Real.exp 1 * C * lam < μ * (1 - lam) ^ 2 := by
    have h := mul_lt_mul_of_pos_left hquad_K hμ
    have hK_mul : μ * (2 * K * lam) = 2 * Real.exp 1 * C * lam := by
      dsimp [K]
      field_simp [hμ.ne']
    rwa [hK_mul] at h
  exact ⟨hlt1, hquad_strict.le, fun _ ↦ hquad_strict⟩

/-- Reciprocal form of the Theorem 2.1 exact-recovery threshold for `0 < C` and `0 < μ`:
`recoveryThreshold C μ = 1 / (1 + e * C / μ + √((e * C / μ) * (2 + e * C / μ)))`. -/
theorem recoveryThreshold_eq_inv {C μ : ℝ} (hC : 0 < C) (hμ : 0 < μ) :
    recoveryThreshold C μ =
      1 / (1 + Real.exp 1 * C / μ +
        Real.sqrt ((Real.exp 1 * C / μ) * (2 + Real.exp 1 * C / μ))) := by
  set K : ℝ := Real.exp 1 * C / μ
  have hK_pos : 0 < K := div_pos (mul_pos (Real.exp_pos 1) hC) hμ
  have hsqrt_eq : Real.sqrt (Real.exp 1 * C * (2 * μ + Real.exp 1 * C)) / μ =
      Real.sqrt (K * (2 + K)) := by
    have hmul : Real.exp 1 * C * (2 * μ + Real.exp 1 * C) = μ ^ 2 * (K * (2 + K)) := by
      dsimp [K]
      field_simp [hμ.ne']
    rw [hmul, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le, mul_div_cancel_left₀ _ hμ.ne']
  rw [recoveryThreshold_def]
  change 1 + K - Real.sqrt (Real.exp 1 * C * (2 * μ + Real.exp 1 * C)) / μ =
    1 / (1 + K + Real.sqrt (K * (2 + K)))
  rw [hsqrt_eq]
  have hden_pos : 0 < 1 + K + Real.sqrt (K * (2 + K)) := by positivity
  rw [eq_div_iff hden_pos.ne']
  have hsq : Real.sqrt (K * (2 + K)) ^ 2 = K * (2 + K) := Real.sq_sqrt (by positivity)
  nlinarith only [hsq]

end RecoveryRatios

end Papers.arxiv_2511_02329
