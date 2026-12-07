module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Oslandsbotn, Zeljko Kereta,
   Valeriya Naumova, Yoav Freund, Alexander Cloninger, "StreaMRAK a Streaming Multi-Resolution
   Adaptive Kernel Algorithm", arXiv:2108.10411 (v1), https://arxiv.org/abs/2108.10411. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10411.DoublingDimension
public import Papers.arxiv_2108_10411.DampedCoverTree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Time and Memory Complexity and Experimental Benchmarks of StreaMRAK

This module formalizes Section 5.2 (time and memory complexity of the Damped Cover Tree and FALKON
linear solver, Propositions 5.1–5.3) and Section 6 (experimental error normalization, synthetic
multi-resolution and dumbbell targets, and the planar double-pendulum Lagrangian dynamical system)
of Andreas Oslandsbotn, Željko Kereta, Valeriya Naumova, Yoav Freund, and Alexander Cloninger,
*StreaMRAK a Streaming Multi-Resolution Adaptive Kernel Algorithm* (`arXiv:2108.10411v1`), under
standard Lean axioms:

1. **Time and memory complexity (Section 5.2)**: We define `dctNodeMemory` and `falkonLevelMemory`,
   prove the $\mathcal{O}(\sum_{l=0}^L c_d^l)$ combined memory bounds `streamrak_memory_bound` and
   `dct_streamrak_memory_bound` (Proposition 5.1), the $\mathcal{O}(c_d L)$ DCT insertion search
   bound `dct_insertion_ops_bound` (Proposition 5.2) together with its ambient $5^D L$
   specialization `dct_insertion_ops_le_five_pow_mul` on well-formed trees, the
   $\mathcal{O}(t \delta_3 m + m^3)$ FALKON solver operation bound `falkon_solver_ops_bound`
   (Proposition 5.3), and the multi-region inhomogeneous doubling-dimension bounds
   `multiRegion_memory_bound` and `multiRegion_insertion_ops_bound`.
2. **Experimental benchmarks and the double-pendulum Lagrangian system (Section 6)**: We formalize
   the normalized mean squared error `normalizedMse` and target range `targetRange`, the 1D
   variable-frequency sinusoid `varSinusTarget`, the 5D dumbbell target `dumbbellTarget`, and the
   planar equal-mass, equal-length double-pendulum kinematics (`doublePendulumPos1`,
   `doublePendulumPos2`), kinetic and potential energies, Euler–Lagrange identity
   `doublePendulumKinetic_sub_potential_eq_lagrangian`, horizontal center of mass
   `doublePendulumCenterOfMassX`, and low- and high-energy initial states.

## Main declarations

- **Time and memory complexity**:
  - `Papers.arxiv_2108_10411.dctNodeMemory`, `Papers.arxiv_2108_10411.falkonLevelMemory`,
    `Papers.arxiv_2108_10411.streamrak_memory_bound`,
    `Papers.arxiv_2108_10411.dct_streamrak_memory_bound`,
    `Papers.arxiv_2108_10411.dct_insertion_ops_bound`,
    `Papers.arxiv_2108_10411.dct_children_card_le_five_pow`,
    `Papers.arxiv_2108_10411.dct_insertion_ops_le_five_pow_mul`,
    `Papers.arxiv_2108_10411.falkonSolverOps`,
    `Papers.arxiv_2108_10411.falkon_solver_ops_bound`,
    `Papers.arxiv_2108_10411.multiRegion_memory_bound`,
    `Papers.arxiv_2108_10411.multiRegion_insertion_ops_bound`
- **Benchmarks and double-pendulum system**:
  - `Papers.arxiv_2108_10411.normalizedMse`, `Papers.arxiv_2108_10411.normalizedMse_nonneg`,
    `Papers.arxiv_2108_10411.targetRange`, `Papers.arxiv_2108_10411.varSinusTarget`,
    `Papers.arxiv_2108_10411.varSinusTarget_abs_le_one`,
    `Papers.arxiv_2108_10411.dumbbellTarget`,
    `Papers.arxiv_2108_10411.dumbbellTarget_eq_one_outside`
  - `Papers.arxiv_2108_10411.doublePendulumPos1`, `Papers.arxiv_2108_10411.doublePendulumPos2`,
    `Papers.arxiv_2108_10411.doublePendulumKinetic`,
    `Papers.arxiv_2108_10411.doublePendulumPotential`,
    `Papers.arxiv_2108_10411.doublePendulumLagrangian`,
    `Papers.arxiv_2108_10411.doublePendulumKinetic_sub_potential_eq_lagrangian`,
    `Papers.arxiv_2108_10411.doublePendulumCenterOfMassX`,
    `Papers.arxiv_2108_10411.doublePendulumCenterOfMassX_eq`,
    `Papers.arxiv_2108_10411.doublePendulumLowEnergyInit`,
    `Papers.arxiv_2108_10411.doublePendulumHighEnergyInit`,
    `Papers.arxiv_2108_10411.doublePendulumEnergy_low_lt_high`

## Source correspondence

`arXiv:2108.10411` (`manuscript.tex` and `Figures/`, `arXiv:2108.10411v1`):
- Section 5.2 (`\label{subsect:memory_usage_analysis}`, `manuscript.tex:513-570`), Proposition
  5.1, Proposition 5.2, Proposition 5.3, and
  multi-region complexity (`manuscript.tex:569`): `dctNodeMemory`, `falkonLevelMemory`,
  `streamrak_memory_bound`, `dct_streamrak_memory_bound`, `dct_insertion_ops_bound`,
  `dct_children_card_le_five_pow`, `dct_insertion_ops_le_five_pow_mul`, `falkonSolverOps`,
  `falkon_solver_ops_bound`, `multiRegion_memory_bound`, `multiRegion_insertion_ops_bound`.
- Section 6 (`\label{section:ExperimentsMain}`, `manuscript.tex:635-783`), Equation (6.1),
  Equation (6.2),
  Equation (6.3), Figure 2(a)
  (`\label{fig:DoublePendIllustration}`,
  `Figures/1-Introduction/Fig2/DoublePendulumIllustration.pdf`), and Equation (6.4):
  `normalizedMse`, `targetRange`, `varSinusTarget`, `dumbbellTarget`,
  `doublePendulumPos1`, `doublePendulumPos2`, `doublePendulumKinetic`, `doublePendulumPotential`,
  `doublePendulumLagrangian`, `doublePendulumKinetic_sub_potential_eq_lagrangian`,
  `doublePendulumCenterOfMassX`, `doublePendulumCenterOfMassX_eq`, `doublePendulumLowEnergyInit`,
  `doublePendulumHighEnergyInit`, `doublePendulumEnergy_low_lt_high`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2108_10411

/-! ### 1. Time and Memory Complexity -/

section ComplexityAnalysis

/-- Total node count $\sum_{l=0}^L c_d^l$ of a uniform $c_d$-ary Damped Cover Tree up to
level `L`. -/
def dctNodeMemory (c_d L : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (L + 1), c_d ^ l

/-- Definitional unfolding of `dctNodeMemory`. -/
theorem dctNodeMemory_def (c_d L : ℕ) :
    dctNodeMemory c_d L = ∑ l ∈ Finset.range (L + 1), c_d ^ l := by
  rfl

/-- At `L = 0`, `dctNodeMemory c_d 0 = 1`. -/
@[simp, grind =]
theorem dctNodeMemory_zero (c_d : ℕ) : dctNodeMemory c_d 0 = 1 := by
  simp [dctNodeMemory]

/-- Recurrence step for `dctNodeMemory` at `L + 1`. -/
@[simp, grind =]
theorem dctNodeMemory_succ (c_d L : ℕ) :
    dctNodeMemory c_d (L + 1) = dctNodeMemory c_d L + c_d ^ (L + 1) := by
  simp [dctNodeMemory, Finset.sum_range_succ]

/-- Per-level FALKON linear-system storage $2 m^2 + m$ for the two $m \times m$ matrices
$(\mathbf{K}_{nm})^\top \mathbf{K}_{nm}$, $\mathbf{K}_{mm}$ and the $m$-vector $\mathbf{z}$. -/
def falkonLevelMemory (m : ℕ) : ℕ :=
  2 * m ^ 2 + m

/-- Definitional unfolding of `falkonLevelMemory`. -/
theorem falkonLevelMemory_def (m : ℕ) :
    falkonLevelMemory m = 2 * m ^ 2 + m := by
  rfl

/-- Quadratic upper bound $2 m^2 + m \le 3 m^2$ for all $m \in \mathbb{N}$. -/
theorem falkonLevelMemory_le_three_sq (m : ℕ) :
    falkonLevelMemory m ≤ 3 * m ^ 2 := by
  unfold falkonLevelMemory
  cases m with
  | zero => norm_num
  | succ k => nlinarith

/-- Total StreaMRAK memory bound across levels $0, \dots, L$: when $0 \le \delta_0$ and
$m(l) \le \delta_0 \sqrt{c_d^l}$ for all $l \le L$, the combined DCT node and FALKON linear-system
memory is bounded by $(1 + 3 \delta_0^2) \sum_{l=0}^L c_d^l$. -/
theorem streamrak_memory_bound (c_d L : ℕ) (m : ℕ → ℕ) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hm : ∀ l ≤ L, (m l : ℝ) ≤ δ₀ * Real.sqrt ((c_d ^ l : ℕ) : ℝ)) :
    ∑ l ∈ Finset.range (L + 1), ((c_d ^ l : ℝ) + (falkonLevelMemory (m l) : ℝ)) ≤
      (1 + 3 * δ₀ ^ 2) * (dctNodeMemory c_d L : ℝ) := by
  have hcast_mem : (dctNodeMemory c_d L : ℝ) = ∑ l ∈ Finset.range (L + 1), (c_d : ℝ) ^ l := by
    simp [dctNodeMemory]
  rw [hcast_mem, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl_le : l ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hm_sq : (m l : ℝ) ^ 2 ≤ δ₀ ^ 2 * (c_d : ℝ) ^ l := by
    have h1 := mul_le_mul (hm l hl_le) (hm l hl_le) (Nat.cast_nonneg (m l))
      (mul_nonneg hδ₀ (Real.sqrt_nonneg _))
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (c_d ^ l)), Nat.cast_pow] at h1
    exact h1
  have hfl : (falkonLevelMemory (m l) : ℝ) ≤ 3 * (m l : ℝ) ^ 2 := by
    exact_mod_cast falkonLevelMemory_le_three_sq (m l)
  linarith

private lemma dct_coverSet_card_le_pow {D : ℕ} {T : DampedCoverTree D}
    (hcov : T.HasCoveringInvariant) {L c_d : ℕ}
    (hbranch : ∀ l < L, ∀ p ∈ T.coverSet l, (T.children l p).card ≤ c_d) :
    ∀ l ≤ L, (T.coverSet l).card ≤ c_d ^ l := by
  intro l hl
  induction l with
  | zero => simp [T.coverSet_root_card]
  | succ l ih =>
    have hsub : T.coverSet (l + 1) ⊆ (T.coverSet l).biUnion (T.children l) := fun q hq ↦
      Finset.mem_biUnion.mpr ⟨T.parent l q, (hcov l q hq).1, T.mem_children_parent hq⟩
    calc (T.coverSet (l + 1)).card
      _ ≤ ((T.coverSet l).biUnion (T.children l)).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ T.coverSet l, (T.children l p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ T.coverSet l, c_d :=
        Finset.sum_le_sum fun p hp ↦ hbranch l (Nat.lt_of_succ_le hl) p hp
      _ = (T.coverSet l).card * c_d := by simp
      _ ≤ c_d ^ l * c_d := Nat.mul_le_mul_right c_d (ih (Nat.le_of_succ_le hl))
      _ = c_d ^ (l + 1) := (pow_succ c_d l).symm

/-- Tree-level StreaMRAK memory bound: for any `T : DampedCoverTree D` satisfying the covering
invariant whose nodes at levels `l < L` have at most `c_d` children and whose landmark counts
satisfy $m(l) \le \delta_0 \sqrt{|Q_l|}$ (`δ₀ ≥ 0`), total DCT node plus FALKON storage up to
level `L` is at most $(1 + 3 \delta_0^2) \sum_{l=0}^L c_d^l$. -/
theorem dct_streamrak_memory_bound {D : ℕ} {T : DampedCoverTree D} (hcov : T.HasCoveringInvariant)
    {c_d L : ℕ} (hbranch : ∀ l < L, ∀ p ∈ T.coverSet l, (T.children l p).card ≤ c_d)
    (m : ℕ → ℕ) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hm : ∀ l ≤ L, (m l : ℝ) ≤ δ₀ * Real.sqrt ((T.coverSet l).card : ℝ)) :
    ∑ l ∈ Finset.range (L + 1), (((T.coverSet l).card : ℝ) + (falkonLevelMemory (m l) : ℝ)) ≤
      (1 + 3 * δ₀ ^ 2) * (dctNodeMemory c_d L : ℝ) := by
  have hcard := dct_coverSet_card_le_pow hcov hbranch
  refine (Finset.sum_le_sum fun l hl ↦ ?_).trans (streamrak_memory_bound c_d L m hδ₀ fun l hl ↦ ?_)
  · have hle : ((T.coverSet l).card : ℝ) ≤ (c_d ^ l : ℝ) := by
      exact_mod_cast hcard l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    linarith
  · exact (hm l hl).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hcard l hl)) hδ₀)

/-- Single-point DCT insertion separation-check bound over $L$ levels: if at every level $l < L$
the potential parent `path l` has at most `c_d` children, then at most `c_d * L` children are
inspected. -/
theorem dct_insertion_ops_bound {D : ℕ} (T : DampedCoverTree D)
    (path : ℕ → EuclideanSpace ℝ (Fin D)) {L c_d : ℕ}
    (hbranch : ∀ l < L, (T.children l (path l)).card ≤ c_d) :
    ∑ l ∈ Finset.range L, (T.children l (path l)).card ≤ c_d * L := by
  calc ∑ l ∈ Finset.range L, (T.children l (path l)).card
    _ ≤ ∑ _l ∈ Finset.range L, c_d :=
      Finset.sum_le_sum fun l hl ↦ hbranch l (Finset.mem_range.mp hl)
    _ = c_d * L := by simp [Nat.mul_comm]

/-- In any well-formed `DampedCoverTree D`, every node `p` at level `l` has at most `5 ^ D`
children. -/
theorem dct_children_card_le_five_pow {D : ℕ} {T : DampedCoverTree D} (hT : T.IsWellFormed)
    (l : ℕ) (p : EuclideanSpace ℝ (Fin D)) :
    (T.children l p).card ≤ 5 ^ D := by
  have hr : 0 < levelRadius T.rootRadius l := levelRadius_pos T.rootRadius_pos l
  refine card_le_five_pow_dim_of_half_separated_in_ball D p hr (fun q hq ↦ ?_)
    (fun q₁ hq₁ q₂ hq₂ hne ↦ ?_)
  · have hq' := T.mem_children_iff.mp hq
    have hcov := (hT.1 l q hq'.1).2
    rw [hq'.2] at hcov
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hcov
  · have hq₁' := (T.mem_children_iff.mp hq₁).1
    have hq₂' := (T.mem_children_iff.mp hq₂).1
    have hsep := hT.2.1 (l + 1) q₁ hq₁' q₂ hq₂' hne
    rw [levelRadius_succ] at hsep
    exact hsep.le

/-- Ambient-dimension specialization of `dct_insertion_ops_bound`: in any well-formed
`DampedCoverTree D`, searching along any path of length `L` inspects at most `5 ^ D * L`
children. -/
theorem dct_insertion_ops_le_five_pow_mul {D : ℕ} {T : DampedCoverTree D} (hT : T.IsWellFormed)
    (path : ℕ → EuclideanSpace ℝ (Fin D)) (L : ℕ) :
    ∑ l ∈ Finset.range L, (T.children l (path l)).card ≤ 5 ^ D * L :=
  dct_insertion_ops_bound T path fun l _ ↦ dct_children_card_le_five_pow hT l (path l)

/-- FALKON solver operation count $n m t + m^3$ for $n$ training samples, $m$ landmarks, and $t$
conjugate-gradient iterations. -/
def falkonSolverOps (n m t : ℕ) : ℕ :=
  n * m * t + m ^ 3

/-- Definitional unfolding of `falkonSolverOps`. -/
theorem falkonSolverOps_def (n m t : ℕ) :
    falkonSolverOps n m t = n * m * t + m ^ 3 := by
  rfl

/-- Per-level FALKON solver time bound under the sample cap $(n : \mathbb{R}) \le \delta_3$:
`falkonSolverOps n m t ≤ t * δ₃ * m + m ^ 3`. -/
theorem falkon_solver_ops_bound (n m t : ℕ) {δ₃ : ℝ} (hn : (n : ℝ) ≤ δ₃) :
    (falkonSolverOps n m t : ℝ) ≤ (t : ℝ) * δ₃ * (m : ℝ) + (m : ℝ) ^ 3 := by
  simp only [falkonSolverOps, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have hmul : (n : ℝ) * (m : ℝ) * (t : ℝ) ≤ (t : ℝ) * δ₃ * (m : ℝ) := by
    calc (n : ℝ) * (m : ℝ) * (t : ℝ)
      _ = (t : ℝ) * (n : ℝ) * (m : ℝ) := by ring
      _ ≤ (t : ℝ) * δ₃ * (m : ℝ) := by gcongr
  linarith

/-- Multi-region total memory bound across `t` domain regions with region-specific stopping levels
`L i` and per-region, per-level branching factors `c i l`. -/
theorem multiRegion_memory_bound (t : ℕ) (L : Fin t → ℕ) (c m : Fin t → ℕ → ℕ)
    {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hm : ∀ i : Fin t, ∀ l ≤ L i, (m i l : ℝ) ≤ δ₀ * Real.sqrt ((c i l ^ l : ℕ) : ℝ)) :
    ∑ i : Fin t, ∑ l ∈ Finset.range (L i + 1),
        ((c i l ^ l : ℝ) + (falkonLevelMemory (m i l) : ℝ)) ≤
      (1 + 3 * δ₀ ^ 2) * ∑ i : Fin t, ∑ l ∈ Finset.range (L i + 1), (c i l : ℝ) ^ l := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl_le : l ≤ L i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hm_sq : (m i l : ℝ) ^ 2 ≤ δ₀ ^ 2 * (c i l : ℝ) ^ l := by
    have h1 := mul_le_mul (hm i l hl_le) (hm i l hl_le) (Nat.cast_nonneg (m i l))
      (mul_nonneg hδ₀ (Real.sqrt_nonneg _))
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (c i l ^ l)), Nat.cast_pow] at h1
    exact h1
  have hfl : (falkonLevelMemory (m i l) : ℝ) ≤ 3 * (m i l : ℝ) ^ 2 := by
    exact_mod_cast falkonLevelMemory_le_three_sq (m i l)
  linarith

/-- Multi-region DCT point-insertion separation-check bound across `t` domain regions with
stopping levels `L i` and per-region, per-level branching bounds `c i l`. -/
theorem multiRegion_insertion_ops_bound {D : ℕ} (T : DampedCoverTree D) (t : ℕ)
    (L : Fin t → ℕ) (c : Fin t → ℕ → ℕ)
    (path : Fin t → ℕ → EuclideanSpace ℝ (Fin D))
    (hbranch : ∀ i : Fin t, ∀ l ≤ L i, (T.children l (path i l)).card ≤ c i l) :
    ∑ i : Fin t, ∑ l ∈ Finset.range (L i + 1), (T.children l (path i l)).card ≤
      ∑ i : Fin t, ∑ l ∈ Finset.range (L i + 1), c i l := by
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l hl ↦ ?_
  exact hbranch i l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))

end ComplexityAnalysis

/-! ### 2. Experimental Benchmarks and the Double-Pendulum System -/

section ExperimentalBenchmarks

/-- Normalized mean squared error across $\Upsilon$ test runs:
$$\mathrm{MSE}(y, y_{\mathrm{pred}}) = \frac{1}{\Upsilon \Lambda} \sum_{k=1}^{\Upsilon}
\frac{1}{n_k} \|\mathbf{y}_k - \mathbf{y}_k^{\mathrm{pred}}\|^2.$$ -/
noncomputable def normalizedMse {Υ : ℕ} (n : Fin Υ → ℕ) (Λ : ℝ)
    (y y_pred : (k : Fin Υ) → Fin (n k) → ℝ) : ℝ :=
  (1 / ((Υ : ℝ) * Λ)) *
    ∑ k : Fin Υ, (1 / (n k : ℝ)) * ∑ i : Fin (n k), (y k i - y_pred k i) ^ 2

/-- Definitional unfolding of `normalizedMse`. -/
theorem normalizedMse_def {Υ : ℕ} (n : Fin Υ → ℕ) (Λ : ℝ)
    (y y_pred : (k : Fin Υ) → Fin (n k) → ℝ) :
    normalizedMse n Λ y y_pred =
      (1 / ((Υ : ℝ) * Λ)) *
        ∑ k : Fin Υ, (1 / (n k : ℝ)) * ∑ i : Fin (n k), (y k i - y_pred k i) ^ 2 := by
  rfl

/-- Nonnegativity of `normalizedMse` whenever the normalization factor $\Lambda \ge 0$. -/
theorem normalizedMse_nonneg {Υ : ℕ} (n : Fin Υ → ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (y y_pred : (k : Fin Υ) → Fin (n k) → ℝ) :
    0 ≤ normalizedMse n Λ y y_pred := by
  unfold normalizedMse
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Exact predictions achieve zero `normalizedMse`. -/
@[simp]
theorem normalizedMse_self {Υ : ℕ} (n : Fin Υ → ℕ) (Λ : ℝ)
    (y : (k : Fin Υ) → Fin (n k) → ℝ) :
    normalizedMse n Λ y y = 0 := by
  simp [normalizedMse]

/-- Symmetry of `normalizedMse` in `y` and `y_pred`. -/
theorem normalizedMse_symm {Υ : ℕ} (n : Fin Υ → ℕ) (Λ : ℝ)
    (y y_pred : (k : Fin Υ) → Fin (n k) → ℝ) :
    normalizedMse n Λ y y_pred = normalizedMse n Λ y_pred y := by
  unfold normalizedMse
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Target range normalization factor $\Lambda = \max_{k, i} y_{k, i} - \min_{k, i} y_{k, i}$
(defaulting to `0` when the index set is empty). -/
noncomputable def targetRange {Υ : ℕ} (n : Fin Υ → ℕ)
    (y : (k : Fin Υ) → Fin (n k) → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ((k : Fin Υ) × Fin (n k))).Nonempty then
    Finset.univ.sup' h (fun p ↦ y p.1 p.2) - Finset.univ.inf' h (fun p ↦ y p.1 p.2)
  else
    0

/-- Nonnegativity of the target range normalization factor `targetRange`. -/
theorem targetRange_nonneg {Υ : ℕ} (n : Fin Υ → ℕ)
    (y : (k : Fin Υ) → Fin (n k) → ℝ) :
    0 ≤ targetRange n y := by
  unfold targetRange
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    have h1 := Finset.inf'_le (f := fun q : (k : Fin Υ) × Fin (n k) ↦ y q.1 q.2) hp
    have h2 := Finset.le_sup' (f := fun q : (k : Fin Υ) × Fin (n k) ↦ y q.1 q.2) hp
    linarith
  · exact le_rfl

/-- Variable-frequency 1D multi-resolution benchmark target
$f(x) = \sin\bigl(\frac{1}{x + 0.01}\bigr)$. -/
noncomputable def varSinusTarget (x : ℝ) : ℝ :=
  Real.sin (1 / (x + 1 / 100))

/-- Definitional unfolding of `varSinusTarget`. -/
theorem varSinusTarget_def (x : ℝ) :
    varSinusTarget x = Real.sin (1 / (x + 1 / 100)) := by
  rfl

/-- Uniform magnitude bound $|f(x)| \le 1$ for `varSinusTarget`. -/
theorem varSinusTarget_abs_le_one (x : ℝ) :
    |varSinusTarget x| ≤ 1 :=
  Real.abs_sin_le_one _

/-- Five-dimensional dumbbell-domain target function taking the sinusoidal form
$A \sin(B x_0 + \phi) + (x_0 + 2)$ on the 2D neck $1 < x_0 < 3$ and the constant value $1$ on
the two 5D spherical regions outside $(1, 3)$. -/
noncomputable def dumbbellTarget (A B φ : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  if 1 < x 0 ∧ x 0 < 3 then A * Real.sin (B * x 0 + φ) + (x 0 + 2) else 1

/-- Definitional unfolding of `dumbbellTarget`. -/
theorem dumbbellTarget_def (A B φ : ℝ) (x : Fin 5 → ℝ) :
    dumbbellTarget A B φ x =
      if 1 < x 0 ∧ x 0 < 3 then A * Real.sin (B * x 0 + φ) + (x 0 + 2) else 1 := by
  rfl

/-- Outside the open neck $1 < x_0 < 3$, `dumbbellTarget` equals the constant `1`. -/
theorem dumbbellTarget_eq_one_outside (A B φ : ℝ) {x : Fin 5 → ℝ}
    (hx : x 0 ≤ 1 ∨ 3 ≤ x 0) :
    dumbbellTarget A B φ x = 1 := by
  unfold dumbbellTarget
  split_ifs with h
  · exfalso
    rcases hx with h₁ | h₃ <;> linarith [h.1, h.2]
  · rfl

/-- Inside the open neck $1 < x_0 < 3$, `dumbbellTarget` evaluates to
$A \sin(B x_0 + \phi) + (x_0 + 2)$. -/
theorem dumbbellTarget_eq_inside (A B φ : ℝ) {x : Fin 5 → ℝ}
    (hx : 1 < x 0 ∧ x 0 < 3) :
    dumbbellTarget A B φ x = A * Real.sin (B * x 0 + φ) + (x 0 + 2) := by
  unfold dumbbellTarget
  split_ifs with h
  · rfl
  · exact False.elim (h hx)

/-! #### Planar Double-Pendulum System -/

/-- Cartesian position $(x_1, y_1) = (l \sin \theta_1, -l \cos \theta_1)$ of the first pendulum
point mass measured from the pivot, with angles measured counterclockwise from the downward
vertical. -/
noncomputable def doublePendulumPos1 (l θ₁ : ℝ) : ℝ × ℝ :=
  (l * Real.sin θ₁, -l * Real.cos θ₁)

/-- Definitional unfolding of `doublePendulumPos1`. -/
theorem doublePendulumPos1_def (l θ₁ : ℝ) :
    doublePendulumPos1 l θ₁ = (l * Real.sin θ₁, -l * Real.cos θ₁) := by
  rfl

/-- Rod-length constraint $x_1^2 + y_1^2 = l^2$ for the first pendulum mass. -/
theorem doublePendulumPos1_norm_sq (l θ₁ : ℝ) :
    (doublePendulumPos1 l θ₁).1 ^ 2 + (doublePendulumPos1 l θ₁).2 ^ 2 = l ^ 2 := by
  unfold doublePendulumPos1
  linear_combination l ^ 2 * Real.sin_sq_add_cos_sq θ₁

/-- Cartesian position $(x_2, y_2) = (l(\sin \theta_1 + \sin \theta_2),
-l(\cos \theta_1 + \cos \theta_2))$ of the second pendulum point mass. -/
noncomputable def doublePendulumPos2 (l θ₁ θ₂ : ℝ) : ℝ × ℝ :=
  (l * (Real.sin θ₁ + Real.sin θ₂), -l * (Real.cos θ₁ + Real.cos θ₂))

/-- Definitional unfolding of `doublePendulumPos2`. -/
theorem doublePendulumPos2_def (l θ₁ θ₂ : ℝ) :
    doublePendulumPos2 l θ₁ θ₂ =
      (l * (Real.sin θ₁ + Real.sin θ₂), -l * (Real.cos θ₁ + Real.cos θ₂)) := by
  rfl

/-- Second-rod length constraint $(x_2 - x_1)^2 + (y_2 - y_1)^2 = l^2$. -/
theorem doublePendulumPos2_rel_norm_sq (l θ₁ θ₂ : ℝ) :
    ((doublePendulumPos2 l θ₁ θ₂).1 - (doublePendulumPos1 l θ₁).1) ^ 2 +
      ((doublePendulumPos2 l θ₁ θ₂).2 - (doublePendulumPos1 l θ₁).2) ^ 2 = l ^ 2 := by
  unfold doublePendulumPos2 doublePendulumPos1
  linear_combination l ^ 2 * Real.sin_sq_add_cos_sq θ₂

/-- Total kinetic energy $T = \frac{1}{2} m (\dot{x}_1^2 + \dot{y}_1^2) +
\frac{1}{2} m (\dot{x}_2^2 + \dot{y}_2^2)$ of the equal-mass, equal-length double pendulum. -/
noncomputable def doublePendulumKinetic (m l θ₁ θ₂ ω₁ ω₂ : ℝ) : ℝ :=
  (1 / 2) * m * ((l * ω₁ * Real.cos θ₁) ^ 2 + (l * ω₁ * Real.sin θ₁) ^ 2) +
    (1 / 2) * m * ((l * (ω₁ * Real.cos θ₁ + ω₂ * Real.cos θ₂)) ^ 2 +
      (l * (ω₁ * Real.sin θ₁ + ω₂ * Real.sin θ₂)) ^ 2)

/-- Definitional unfolding of `doublePendulumKinetic`. -/
theorem doublePendulumKinetic_def (m l θ₁ θ₂ ω₁ ω₂ : ℝ) :
    doublePendulumKinetic m l θ₁ θ₂ ω₁ ω₂ =
      (1 / 2) * m * ((l * ω₁ * Real.cos θ₁) ^ 2 + (l * ω₁ * Real.sin θ₁) ^ 2) +
        (1 / 2) * m * ((l * (ω₁ * Real.cos θ₁ + ω₂ * Real.cos θ₂)) ^ 2 +
          (l * (ω₁ * Real.sin θ₁ + ω₂ * Real.sin θ₂)) ^ 2) := by
  rfl

/-- Nonnegativity of `doublePendulumKinetic` whenever $m \ge 0$. -/
theorem doublePendulumKinetic_nonneg {m : ℝ} (hm : 0 ≤ m) (l θ₁ θ₂ ω₁ ω₂ : ℝ) :
    0 ≤ doublePendulumKinetic m l θ₁ θ₂ ω₁ ω₂ := by
  unfold doublePendulumKinetic
  positivity

/-- Gravitational potential energy $V = m g y_1 + m g y_2$ of the double pendulum. -/
noncomputable def doublePendulumPotential (m g l θ₁ θ₂ : ℝ) : ℝ :=
  m * g * (doublePendulumPos1 l θ₁).2 + m * g * (doublePendulumPos2 l θ₁ θ₂).2

/-- Definitional unfolding of `doublePendulumPotential`. -/
theorem doublePendulumPotential_def (m g l θ₁ θ₂ : ℝ) :
    doublePendulumPotential m g l θ₁ θ₂ =
      m * g * (doublePendulumPos1 l θ₁).2 + m * g * (doublePendulumPos2 l θ₁ θ₂).2 := by
  rfl

/-- Simplified trigonometric form $V = -m g l (2 \cos \theta_1 + \cos \theta_2)$ of the
double-pendulum potential energy. -/
theorem doublePendulumPotential_eq (m g l θ₁ θ₂ : ℝ) :
    doublePendulumPotential m g l θ₁ θ₂ = -m * g * l * (2 * Real.cos θ₁ + Real.cos θ₂) := by
  unfold doublePendulumPotential doublePendulumPos1 doublePendulumPos2
  ring

/-- Lagrangian $\mathcal{L} = m l^2 (\omega_1^2 + \frac{1}{2} \omega_2^2) +
m l^2 \omega_1 \omega_2 \cos(\theta_1 - \theta_2) + m g l (2 \cos \theta_1 + \cos \theta_2)$
of the double pendulum. -/
noncomputable def doublePendulumLagrangian (m g l θ₁ θ₂ ω₁ ω₂ : ℝ) : ℝ :=
  m * l ^ 2 * (ω₁ ^ 2 + (1 / 2) * ω₂ ^ 2) +
    m * l ^ 2 * ω₁ * ω₂ * Real.cos (θ₁ - θ₂) +
    m * g * l * (2 * Real.cos θ₁ + Real.cos θ₂)

/-- Definitional unfolding of `doublePendulumLagrangian`. -/
theorem doublePendulumLagrangian_def (m g l θ₁ θ₂ ω₁ ω₂ : ℝ) :
    doublePendulumLagrangian m g l θ₁ θ₂ ω₁ ω₂ =
      m * l ^ 2 * (ω₁ ^ 2 + (1 / 2) * ω₂ ^ 2) +
        m * l ^ 2 * ω₁ * ω₂ * Real.cos (θ₁ - θ₂) +
        m * g * l * (2 * Real.cos θ₁ + Real.cos θ₂) := by
  rfl

/-- Exact Euler–Lagrange identity $T - V = \mathcal{L}$ relating `doublePendulumKinetic`,
`doublePendulumPotential`, and `doublePendulumLagrangian`. -/
theorem doublePendulumKinetic_sub_potential_eq_lagrangian (m g l θ₁ θ₂ ω₁ ω₂ : ℝ) :
    doublePendulumKinetic m l θ₁ θ₂ ω₁ ω₂ - doublePendulumPotential m g l θ₁ θ₂ =
      doublePendulumLagrangian m g l θ₁ θ₂ ω₁ ω₂ := by
  unfold doublePendulumKinetic doublePendulumPotential doublePendulumLagrangian
    doublePendulumPos1 doublePendulumPos2
  linear_combination
    m * l ^ 2 * ω₁ ^ 2 * Real.sin_sq_add_cos_sq θ₁ +
    (1 / 2) * m * l ^ 2 * ω₂ ^ 2 * Real.sin_sq_add_cos_sq θ₂ -
    m * l ^ 2 * ω₁ * ω₂ * Real.cos_sub θ₁ θ₂

/-- Horizontal center of mass $\overline{M}_x = \frac{1}{2}(x_1 + x_2)$ of the two equal-mass
pendulum bobs. -/
noncomputable def doublePendulumCenterOfMassX (l θ₁ θ₂ : ℝ) : ℝ :=
  (1 / 2) * ((doublePendulumPos1 l θ₁).1 + (doublePendulumPos2 l θ₁ θ₂).1)

/-- Definitional unfolding of `doublePendulumCenterOfMassX`. -/
theorem doublePendulumCenterOfMassX_def (l θ₁ θ₂ : ℝ) :
    doublePendulumCenterOfMassX l θ₁ θ₂ =
      (1 / 2) * ((doublePendulumPos1 l θ₁).1 + (doublePendulumPos2 l θ₁ θ₂).1) := by
  rfl

/-- Explicit trigonometric formula
$\overline{M}_x = \frac{1}{2} l (2 \sin \theta_1 + \sin \theta_2)$ for the horizontal center
of mass. -/
theorem doublePendulumCenterOfMassX_eq (l θ₁ θ₂ : ℝ) :
    doublePendulumCenterOfMassX l θ₁ θ₂ = (1 / 2) * l * (2 * Real.sin θ₁ + Real.sin θ₂) := by
  unfold doublePendulumCenterOfMassX doublePendulumPos1 doublePendulumPos2
  ring

/-- Low-energy double-pendulum initial state
$\mathbf{s}_0^{\mathrm{low}} = [-20^\circ, -20^\circ, 0^\circ, 0^\circ]$ converted to radians. -/
noncomputable def doublePendulumLowEnergyInit : Fin 4 → ℝ :=
  ![-20 * (Real.pi / 180), -20 * (Real.pi / 180), 0, 0]

/-- High-energy double-pendulum initial state
$\mathbf{s}_0^{\mathrm{high}} = [-120^\circ, -20^\circ, -7.57^\circ, 7.68^\circ]$ converted to
radians. -/
noncomputable def doublePendulumHighEnergyInit : Fin 4 → ℝ :=
  ![-120 * (Real.pi / 180), -20 * (Real.pi / 180),
    -7.57 * (Real.pi / 180), 7.68 * (Real.pi / 180)]

/-- Energy ordering verification for the experimental parameters $m = 1, l = 1, g = 10$: the
total mechanical energy $T + V$ at `doublePendulumLowEnergyInit` is strictly negative while the
total mechanical energy at `doublePendulumHighEnergyInit` is nonnegative. -/
theorem doublePendulumEnergy_low_lt_high :
    let sLow := doublePendulumLowEnergyInit
    let sHigh := doublePendulumHighEnergyInit
    doublePendulumKinetic 1 1 (sLow 0) (sLow 1) (sLow 2) (sLow 3) +
        doublePendulumPotential 1 10 1 (sLow 0) (sLow 1) <
      doublePendulumKinetic 1 1 (sHigh 0) (sHigh 1) (sHigh 2) (sHigh 3) +
        doublePendulumPotential 1 10 1 (sHigh 0) (sHigh 1) := by
  intro sLow sHigh
  have hpi : 0 < Real.pi := Real.pi_pos
  have hLow0 : sLow 0 = -(Real.pi / 9) := by
    simp only [sLow, doublePendulumLowEnergyInit, Matrix.cons_val_zero]
    ring
  have hLow1 : sLow 1 = -(Real.pi / 9) := by
    simp only [sLow, doublePendulumLowEnergyInit, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hLow2 : sLow 2 = 0 := rfl
  have hLow3 : sLow 3 = 0 := rfl
  have hcos_pos : 0 < Real.cos (Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hE_low : doublePendulumKinetic 1 1 (sLow 0) (sLow 1) (sLow 2) (sLow 3) +
      doublePendulumPotential 1 10 1 (sLow 0) (sLow 1) < 0 := by
    rw [hLow0, hLow1, hLow2, hLow3, doublePendulumPotential_eq]
    simp only [doublePendulumKinetic, Real.cos_neg]
    nlinarith
  have hHigh0 : sHigh 0 = Real.pi / 3 - Real.pi := by
    simp only [sHigh, doublePendulumHighEnergyInit, Matrix.cons_val_zero]
    ring
  have hHigh1 : sHigh 1 = -(Real.pi / 9) := by
    simp only [sHigh, doublePendulumHighEnergyInit, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hV_high : 0 ≤ doublePendulumPotential 1 10 1 (sHigh 0) (sHigh 1) := by
    rw [hHigh0, hHigh1, doublePendulumPotential_eq, Real.cos_sub_pi, Real.cos_pi_div_three,
      Real.cos_neg]
    nlinarith [Real.cos_le_one (Real.pi / 9)]
  have hT_high : 0 ≤ doublePendulumKinetic 1 1 (sHigh 0) (sHigh 1) (sHigh 2) (sHigh 3) :=
    doublePendulumKinetic_nonneg zero_le_one _ _ _ _ _
  linarith

end ExperimentalBenchmarks

end Papers.arxiv_2108_10411
