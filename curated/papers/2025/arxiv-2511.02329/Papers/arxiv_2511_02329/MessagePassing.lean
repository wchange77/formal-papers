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

public import Papers.arxiv_2511_02329.PoseAndObjective

/-!
# IRLS Reweighting, Cycle Inconsistency, and Cycle-Edge Message Passing

This module formalizes the iteratively reweighted least squares (IRLS) reweighting function,
ground-truth edge corruption levels, 3-cycle inconsistencies, and cycle-edge message-passing
corruption estimator of the Cycle-Sync framework:

1. **IRLS Reweighting and Ground-Truth Edge Corruption**: positivity and normalization of
   `irlsWeightFn` ($f(x) = a e^{-ax}/(x + \delta)$), and nonnegativity, zero characterization on
   clean edges, and symmetry of `groundTruthCorruption` ($s_{ij}^* = \|\mathbf{t}_i^* -
   \mathbf{t}_j^*\| \|\boldsymbol{\gamma}_{ij} - \boldsymbol{\gamma}_{ij}^*\|$).
2. **3-Cycle Inconsistency and Cycle-Edge Message Passing**: nonnegativity, symmetry, vanishing on
   clean 3-cycles (`cycleInconsistency_groundTruth_eq_zero`), clean-wedge reduction
   (`cycleInconsistency_cleanWedge_eq_groundTruthCorruption`), convex-combination bounds on
   `messagePassingScore` ($s_{ij,t}$), and its asymptotic clean-wedge convergence
   (`messagePassingScore_tendsto_groundTruthCorruption`) as $\beta \to \infty$ and
   $(\mathbf{t}, r) \to (\mathbf{t}^*, r^*)$.

## Main declarations

- `Papers.arxiv_2511_02329.irlsWeightFn_pos`,
  `Papers.arxiv_2511_02329.irlsWeightFn_nonneg`,
  `Papers.arxiv_2511_02329.quarter_irlsWeightFn_four`
- `Papers.arxiv_2511_02329.groundTruthCorruption_nonneg`,
  `Papers.arxiv_2511_02329.groundTruthCorruption_eq_zero_of_eq`,
  `Papers.arxiv_2511_02329.groundTruthCorruption_symm`
- `Papers.arxiv_2511_02329.cycleInconsistency_nonneg`,
  `Papers.arxiv_2511_02329.cycleInconsistency_symm_left`,
  `Papers.arxiv_2511_02329.cycleInconsistency_groundTruth_eq_zero`,
  `Papers.arxiv_2511_02329.cycleInconsistency_cleanWedge_eq_groundTruthCorruption`
- `Papers.arxiv_2511_02329.commonNeighborsFinset_def`,
  `Papers.arxiv_2511_02329.commonNeighborsFinset_symm`,
  `Papers.arxiv_2511_02329.messagePassingScore_nonneg`,
  `Papers.arxiv_2511_02329.messagePassingScore_le_of_forall_le`,
  `Papers.arxiv_2511_02329.messagePassingScore_symm`,
  `Papers.arxiv_2511_02329.messagePassingScore_tendsto_groundTruthCorruption`

## Source correspondence

Formalized from `main.tex` (`arXiv:2511.02329v1`), Section 2.2
(Solution of the proposed optimization with emphasis on cycles, Eqs. `eq:f`–`eq:dijk`).
-/

public section

namespace Papers.arxiv_2511_02329

open Real WithLp
open scoped InnerProductSpace Topology

private lemma norm_sub_smul_groundTruthDir {V : Type*}
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (u v : V) :
    ‖tStar u - tStar v‖ • groundTruthDir tStar u v = tStar u - tStar v := by
  rw [groundTruthDir_def, smul_smul]
  by_cases h : ‖tStar u - tStar v‖ = 0
  · rw [h, zero_mul, zero_smul]
    exact (norm_eq_zero.mp h).symm
  · rw [mul_inv_cancel₀ h, one_smul]

/-! ### 1. IRLS Reweighting and Ground-Truth Edge Corruption -/

section IrlsAndCorruption

/-- Strict positivity of `irlsWeightFn a δ x` when `0 < a`, `0 < δ`, and `0 ≤ x`. -/
theorem irlsWeightFn_pos {a δ x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hx : 0 ≤ x) :
    0 < irlsWeightFn a δ x := by
  rw [irlsWeightFn_def]
  positivity

/-- Nonnegativity of `irlsWeightFn a δ x` when `0 ≤ a`, `0 < δ`, and `0 ≤ x`. -/
theorem irlsWeightFn_nonneg {a δ x : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hx : 0 ≤ x) :
    0 ≤ irlsWeightFn a δ x := by
  rw [irlsWeightFn_def]
  positivity

/-- Normalized Cycle-Sync IRLS weight formula at `a = 4`:
`irlsWeightFn 4 δ x / 4 = Real.exp (-4 * x) / (x + δ)`. -/
theorem quarter_irlsWeightFn_four (δ x : ℝ) :
    irlsWeightFn 4 δ x / 4 = Real.exp (-4 * x) / (x + δ) := by
  rw [irlsWeightFn_def]
  ring

/-- Nonnegativity of `groundTruthCorruption`. -/
theorem groundTruthCorruption_nonneg {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3))
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    0 ≤ groundTruthCorruption tStar γ i j := by
  rw [groundTruthCorruption_def]
  positivity

/-- Ground-truth corruption vanishes on any edge whose observed direction equals the ground-truth
direction. -/
theorem groundTruthCorruption_eq_zero_of_eq {V : Type*}
    {tStar : V → EuclideanSpace ℝ (Fin 3)} {γ : V → V → EuclideanSpace ℝ (Fin 3)} {i j : V}
    (h : γ i j = groundTruthDir tStar i j) :
    groundTruthCorruption tStar γ i j = 0 := by
  rw [groundTruthCorruption_def, h, sub_self, norm_zero, mul_zero]

/-- Symmetry of `groundTruthCorruption` when `γ j i = -γ i j`. -/
theorem groundTruthCorruption_symm {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3))
    {γ : V → V → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ v u = -γ u v) (i j : V) :
    groundTruthCorruption tStar γ j i = groundTruthCorruption tStar γ i j := by
  rw [groundTruthCorruption_def, groundTruthCorruption_def, norm_sub_rev (tStar j) (tStar i),
    hγ i j, groundTruthDir_symm, ← neg_add', norm_neg]
  rfl

end IrlsAndCorruption

/-! ### 2. 3-Cycle Inconsistency and Cycle-Edge Message Passing -/

section MessagePassing

/-- Nonnegativity of `cycleInconsistency`. -/
theorem cycleInconsistency_nonneg {V : Type*} (t : V → EuclideanSpace ℝ (Fin 3))
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    0 ≤ cycleInconsistency t γ i j k := by
  rw [cycleInconsistency_def]
  exact norm_nonneg _

/-- Symmetry of `cycleInconsistency` in its first two vertices when `γ` is antisymmetric. -/
theorem cycleInconsistency_symm_left {V : Type*} (t : V → EuclideanSpace ℝ (Fin 3))
    {γ : V → V → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ v u = -γ u v) (i j k : V) :
    cycleInconsistency t γ j i k = cycleInconsistency t γ i j k := by
  rw [cycleInconsistency_def, cycleInconsistency_def,
    norm_sub_rev (t j) (t i), norm_sub_rev (t i) (t k), norm_sub_rev (t k) (t j),
    hγ i j, hγ k i, hγ j k]
  have h : ‖t i - t j‖ • (-γ i j) + ‖t k - t i‖ • (-γ k i) + ‖t j - t k‖ • (-γ j k) =
      -(‖t i - t j‖ • γ i j + ‖t j - t k‖ • γ j k + ‖t k - t i‖ • γ k i) := by
    simp only [smul_neg]
    abel
  rw [h, norm_neg]

/-- On a clean 3-cycle evaluated at the ground-truth camera locations `tStar`, the 3-cycle
inconsistency `cycleInconsistency tStar γ i j k` vanishes identically. -/
theorem cycleInconsistency_groundTruth_eq_zero {V : Type*}
    (tStar : V → EuclideanSpace ℝ (Fin 3)) {γ : V → V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (hij : γ i j = groundTruthDir tStar i j)
    (hjk : γ j k = groundTruthDir tStar j k)
    (hki : γ k i = groundTruthDir tStar k i) :
    cycleInconsistency tStar γ i j k = 0 := by
  rw [cycleInconsistency_def, hij, hjk, hki, norm_sub_smul_groundTruthDir,
    norm_sub_smul_groundTruthDir, norm_sub_smul_groundTruthDir]
  have hsum : (tStar i - tStar j) + (tStar j - tStar k) + (tStar k - tStar i) = 0 := by abel
  rw [hsum, norm_zero]

/-- Clean-wedge identity: when camera locations equal `tStar` and both wedge edges `(j, k)` and
`(k, i)` carry exact ground-truth directions, `cycleInconsistency tStar γ i j k` equals the
exact ground-truth corruption `groundTruthCorruption tStar γ i j` of edge `(i, j)`. -/
theorem cycleInconsistency_cleanWedge_eq_groundTruthCorruption {V : Type*}
    (tStar : V → EuclideanSpace ℝ (Fin 3)) {γ : V → V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (hjk : γ j k = groundTruthDir tStar j k)
    (hki : γ k i = groundTruthDir tStar k i) :
    cycleInconsistency tStar γ i j k = groundTruthCorruption tStar γ i j := by
  rw [cycleInconsistency_def, groundTruthCorruption_def, hjk, hki,
    norm_sub_smul_groundTruthDir, norm_sub_smul_groundTruthDir]
  have hvec : ‖tStar i - tStar j‖ • γ i j + (tStar j - tStar k) + (tStar k - tStar i) =
      ‖tStar i - tStar j‖ • (γ i j - groundTruthDir tStar i j) := by
    rw [smul_sub, norm_sub_smul_groundTruthDir]
    abel
  rw [hvec, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]

/-- Definitional unfolding of `commonNeighborsFinset`. -/
theorem commonNeighborsFinset_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    commonNeighborsFinset G i j = Finset.univ.filter (fun k ↦ G.Adj i k ∧ G.Adj j k) := by
  ext k
  simp

/-- Symmetry of `commonNeighborsFinset` in `i` and `j`. -/
theorem commonNeighborsFinset_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    commonNeighborsFinset G j i = commonNeighborsFinset G i j := by
  ext k
  simp [and_comm]

/-- Nonnegativity of `messagePassingScore`. -/
theorem messagePassingScore_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (r : V → V → ℝ)
    (t : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (i j : V) :
    0 ≤ messagePassingScore G β r t γ i j := by
  rw [messagePassingScore_def]
  refine div_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.exp_pos _).le (cycleInconsistency_nonneg t γ i j k)
  · exact Finset.sum_nonneg fun k _ ↦ (Real.exp_pos _).le

/-- Convex-combination upper bound: when `commonNeighborsFinset G i j` is nonempty and every
common neighbor `k` has `cycleInconsistency t γ i j k ≤ M`, `messagePassingScore ≤ M`. -/
theorem messagePassingScore_le_of_forall_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (r : V → V → ℝ)
    (t : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    {i j : V} (hne : (commonNeighborsFinset G i j).Nonempty) {M : ℝ}
    (hM : ∀ k ∈ commonNeighborsFinset G i j, cycleInconsistency t γ i j k ≤ M) :
    messagePassingScore G β r t γ i j ≤ M := by
  rw [messagePassingScore_def]
  have hden_pos : 0 < ∑ k ∈ commonNeighborsFinset G i j, Real.exp (-β * (r i k + r j k)) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) hne
  rw [div_le_iff₀ hden_pos, mul_comm M, Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_left (hM k hk) (Real.exp_pos _).le

/-- Symmetry of `messagePassingScore` in `(i, j)` when `γ` is antisymmetric. -/
theorem messagePassingScore_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (r : V → V → ℝ)
    (t : V → EuclideanSpace ℝ (Fin 3))
    {γ : V → V → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ v u = -γ u v) (i j : V) :
    messagePassingScore G β r t γ j i = messagePassingScore G β r t γ i j := by
  rw [messagePassingScore_def, messagePassingScore_def, commonNeighborsFinset_symm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm (r j k) (r i k), cycleInconsistency_symm_left t hγ i j k]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm (r j k) (r i k)]

private lemma continuous_cycleInconsistency {V : Type*}
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    Continuous (fun t : V → EuclideanSpace ℝ (Fin 3) ↦ cycleInconsistency t γ i j k) := by
  simp only [cycleInconsistency_def]
  fun_prop

private lemma tendsto_finset_sum_zero {α ι : Type*} {F : Filter α}
    (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ k ∈ s, Filter.Tendsto (f k) F (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ k ∈ s, f k x) F (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 : Filter.Tendsto (f a) F (nhds 0) := hf a (Finset.mem_insert_self a s)
    have h2 : Filter.Tendsto (fun x ↦ ∑ k ∈ s, f k x) F (nhds 0) :=
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_cleanWedge_term
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (tStar : V → EuclideanSpace ℝ (Fin 3))
    (rStar : V → V → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3))
    {i j k₀ k : V}
    (hk₀_mem : k₀ ∈ commonNeighborsFinset G i j)
    (hk_mem : k ∈ commonNeighborsFinset G i j)
    (hjk : γ j k = groundTruthDir tStar j k)
    (hki : γ k i = groundTruthDir tStar k i) :
    Filter.Tendsto
      (fun p : ℝ × (V → EuclideanSpace ℝ (Fin 3)) × (V → V → ℝ) ↦
        (Real.exp (-p.1 * (p.2.2 i k + p.2.2 j k)) /
          ∑ m ∈ commonNeighborsFinset G i j,
            Real.exp (-p.1 * (p.2.2 i m + p.2.2 j m))) *
          (cycleInconsistency p.2.1 γ i j k - groundTruthCorruption tStar γ i j))
      (Filter.atTop ×ˢ nhds tStar ×ˢ nhds rStar) (nhds 0) := by
  let P := ℝ × (V → EuclideanSpace ℝ (Fin 3)) × (V → V → ℝ)
  let F : Filter P := Filter.atTop ×ˢ nhds tStar ×ˢ nhds rStar
  let N : Finset V := commonNeighborsFinset G i j
  let SStar : ℝ := groundTruthCorruption tStar γ i j
  let w : V → P → ℝ := fun m p ↦ Real.exp (-p.1 * (p.2.2 i m + p.2.2 j m))
  let D : P → ℝ := fun p ↦ ∑ m ∈ N, w m p
  have hD_pos : ∀ p : P, 0 < D p := fun p ↦
    Finset.sum_pos (fun m _ ↦ Real.exp_pos _) ⟨k₀, hk₀_mem⟩
  have ht_lim : Filter.Tendsto (fun p : P ↦ p.2.1) F (nhds tStar) :=
    Filter.tendsto_fst.comp Filter.tendsto_snd
  have hd_lim : Filter.Tendsto (fun p : P ↦ cycleInconsistency p.2.1 γ i j k) F
      (nhds (cycleInconsistency tStar γ i j k)) :=
    ((continuous_cycleInconsistency γ i j k).tendsto tStar).comp ht_lim
  have hwedge : cycleInconsistency tStar γ i j k = SStar :=
    cycleInconsistency_cleanWedge_eq_groundTruthCorruption tStar hjk hki
  have hdiff_lim : Filter.Tendsto
      (fun p : P ↦ cycleInconsistency p.2.1 γ i j k - SStar) F (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (hwedge ▸ hd_lim)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun p ↦ abs_nonneg _) (fun p ↦ ?_)
    (by simpa using hdiff_lim.abs)
  have hα_nn : 0 ≤ w k p / D p := div_nonneg (Real.exp_pos _).le (hD_pos p).le
  have hα_le : w k p / D p ≤ 1 :=
    div_le_one_of_le₀
      (Finset.single_le_sum (f := fun m ↦ w m p) (fun m _ ↦ (Real.exp_pos _).le) hk_mem)
      (hD_pos p).le
  rw [abs_mul, abs_of_nonneg hα_nn]
  exact mul_le_of_le_one_left (abs_nonneg _) hα_le

/-- Asymptotic clean-wedge limit of `messagePassingScore`: as `(β, t, r) → atTop ×ˢ 𝓝 tStar ×ˢ
𝓝 rStar`, if at least one common neighbor `k₀` closes a clean wedge with zero residual sum and
every common neighbor `k` either closes a clean wedge with zero residual sum or has strictly
positive residual sum `rStar i k + rStar j k > 0`, then `messagePassingScore` converges to
`groundTruthCorruption tStar γ i j`. -/
theorem messagePassingScore_tendsto_groundTruthCorruption
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (tStar : V → EuclideanSpace ℝ (Fin 3))
    (rStar : V → V → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3))
    {i j k₀ : V}
    (hk₀_mem : k₀ ∈ commonNeighborsFinset G i j)
    (hk₀_jk : γ j k₀ = groundTruthDir tStar j k₀)
    (hk₀_ki : γ k₀ i = groundTruthDir tStar k₀ i)
    (hk₀_r : rStar i k₀ + rStar j k₀ = 0)
    (hk_all : ∀ k ∈ commonNeighborsFinset G i j,
      (γ j k = groundTruthDir tStar j k ∧ γ k i = groundTruthDir tStar k i ∧
        rStar i k + rStar j k = 0) ∨
      0 < rStar i k + rStar j k) :
    Filter.Tendsto
      (fun p : ℝ × (V → EuclideanSpace ℝ (Fin 3)) × (V → V → ℝ) ↦
        messagePassingScore G p.1 p.2.2 p.2.1 γ i j)
      (Filter.atTop ×ˢ nhds tStar ×ˢ nhds rStar)
      (nhds (groundTruthCorruption tStar γ i j)) := by
  classical
  let P := ℝ × (V → EuclideanSpace ℝ (Fin 3)) × (V → V → ℝ)
  let F : Filter P := Filter.atTop ×ˢ nhds tStar ×ˢ nhds rStar
  let N : Finset V := commonNeighborsFinset G i j
  let SStar : ℝ := groundTruthCorruption tStar γ i j
  let w : V → P → ℝ := fun k p ↦ Real.exp (-p.1 * (p.2.2 i k + p.2.2 j k))
  let D : P → ℝ := fun p ↦ ∑ k ∈ N, w k p
  let term : V → P → ℝ := fun k p ↦ (w k p / D p) * (cycleInconsistency p.2.1 γ i j k - SStar)
  have hD_pos : ∀ p : P, 0 < D p := fun p ↦
    Finset.sum_pos (fun m _ ↦ Real.exp_pos _) ⟨k₀, hk₀_mem⟩
  have hdecomp : ∀ p : P,
      messagePassingScore G p.1 p.2.2 p.2.1 γ i j - SStar = ∑ k ∈ N, term k p := by
    intro p
    have hne : D p ≠ 0 := (hD_pos p).ne'
    rw [messagePassingScore_def]
    calc (∑ k ∈ N, w k p * cycleInconsistency p.2.1 γ i j k) / D p - SStar
        = (∑ k ∈ N, w k p * cycleInconsistency p.2.1 γ i j k) / D p -
            (∑ k ∈ N, w k p * SStar) / D p := by
          rw [← Finset.sum_mul]
          change _ = _ - (D p * SStar) / D p
          rw [mul_div_cancel_left₀ _ hne]
      _ = (∑ k ∈ N, (w k p * cycleInconsistency p.2.1 γ i j k - w k p * SStar)) / D p := by
          rw [← sub_div, ← Finset.sum_sub_distrib]
      _ = ∑ k ∈ N, term k p := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [term]
          ring
  rw [← tendsto_sub_nhds_zero_iff, funext hdecomp]
  have hterm0 : Filter.Tendsto (term k₀) F (nhds 0) :=
    tendsto_cleanWedge_term G tStar rStar γ hk₀_mem hk₀_mem hk₀_jk hk₀_ki
  have ht_lim : Filter.Tendsto (fun p : P ↦ p.2.1) F (nhds tStar) :=
    Filter.tendsto_fst.comp Filter.tendsto_snd
  have hr_lim : Filter.Tendsto (fun p : P ↦ p.2.2) F (nhds rStar) :=
    Filter.tendsto_snd.comp Filter.tendsto_snd
  have hsum_erase : Filter.Tendsto (fun p : P ↦ ∑ k ∈ N.erase k₀, term k p) F (nhds 0) := by
    refine tendsto_finset_sum_zero (N.erase k₀) term fun k hk_erase ↦ ?_
    have hk : k ∈ N := Finset.mem_of_mem_erase hk_erase
    rcases hk_all k hk with ⟨hjk, hki, _⟩ | hrk_pos
    · exact tendsto_cleanWedge_term G tStar rStar γ hk₀_mem hk hjk hki
    · have hd_lim : Filter.Tendsto (fun p : P ↦ cycleInconsistency p.2.1 γ i j k) F
          (nhds (cycleInconsistency tStar γ i j k)) :=
        ((continuous_cycleInconsistency γ i j k).tendsto tStar).comp ht_lim
      have hdiff_lim : Filter.Tendsto
          (fun p : P ↦ cycleInconsistency p.2.1 γ i j k - SStar) F
          (nhds (cycleInconsistency tStar γ i j k - SStar)) :=
        hd_lim.sub_const SStar
      have hα_lim : Filter.Tendsto (fun p : P ↦ w k p / D p) F (nhds 0) := by
        set δ : ℝ := rStar i k + rStar j k
        have hδ_pos : 0 < δ := hrk_pos
        let g : (V → V → ℝ) → ℝ := fun r ↦ (r i k + r j k) - (r i k₀ + r j k₀)
        have hg_cont : Continuous g := by fun_prop
        have hg_val : g rStar = δ := by
          dsimp [g, δ]
          rw [hk₀_r, sub_zero]
        have hg_ev : ∀ᶠ p : P in F, δ / 2 ≤ g p.2.2 := by
          have hmem : Set.Ici (δ / 2) ∈ nhds (g rStar) :=
            Ici_mem_nhds (by rw [hg_val]; linarith)
          exact (hg_cont.tendsto rStar).comp hr_lim hmem
        have hβ_ev : ∀ᶠ p : P in F, 0 ≤ p.1 :=
          Filter.tendsto_atTop.mp Filter.tendsto_fst 0
        have hexp_lim : Filter.Tendsto
            (fun p : P ↦ Real.exp (-(δ / 2) * p.1)) F (nhds 0) := by
          have h1 : Filter.Tendsto (fun β : ℝ ↦ (δ / 2) * β) Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop (half_pos hδ_pos) Filter.tendsto_id
          have h2 : Filter.Tendsto (fun β : ℝ ↦ Real.exp (-((δ / 2) * β)))
              Filter.atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h1)
          convert h2.comp Filter.tendsto_fst using 1
          ext p
          simp only [Function.comp_apply, neg_mul]
        refine squeeze_zero'
          (Filter.Eventually.of_forall fun p ↦ div_nonneg (Real.exp_pos _).le (hD_pos p).le)
          ?_ hexp_lim
        filter_upwards [hg_ev, hβ_ev] with p hgp hβp
        have hk₀_le : w k₀ p ≤ D p :=
          Finset.single_le_sum (f := fun m ↦ w m p) (fun m _ ↦ (Real.exp_pos _).le) hk₀_mem
        have hdiv_le : w k p / D p ≤ w k p / w k₀ p :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hk₀_le
        have hratio : w k p / w k₀ p = Real.exp (-p.1 * g p.2.2) := by
          dsimp [w, g]
          rw [← Real.exp_sub]
          congr 1
          ring
        have hexp_le : Real.exp (-p.1 * g p.2.2) ≤ Real.exp (-(δ / 2) * p.1) := by
          rw [Real.exp_le_exp]
          nlinarith
        exact hdiv_le.trans (hratio.le.trans hexp_le)
      simpa [term] using hα_lim.mul hdiff_lim
  have htotal : Filter.Tendsto
      (fun p : P ↦ term k₀ p + ∑ k ∈ N.erase k₀, term k p) F (nhds 0) := by
    simpa only [add_zero] using hterm0.add hsum_erase
  exact htotal.congr fun p ↦ Finset.add_sum_erase N (fun k ↦ term k p) hk₀_mem

end MessagePassing

end Papers.arxiv_2511_02329

end
