module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji-Lie Zhang, Xiang Chen, Guoxiang Gu,
   "State Consensus for Discrete-time Multi-agent Systems over Time-varying Graphs",
   arXiv:1710.03398 (v2), https://arxiv.org/abs/1710.03398. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_03398.ConsensusTheorems
public import Papers.arxiv_1710_03398.Defs
public import Papers.arxiv_1710_03398.Formulation
public import Papers.arxiv_1710_03398.NeutrallyStable
public import Papers.arxiv_1710_03398.RiccatiARE

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Analytical Examples and Theorem 1 Counterexamples

Formalization of the analytical examples in Sections III–IV of `arXiv:1710.03398v2` together with
counterexamples showing why, over general time-varying digraphs, Theorem 1 requires strengthening
weak uniform observability ($O(k_0, T_o) > 0$ pointwise for all $k_0 \ge 0$, Definition 2, Eq. (12))
to strong uniform observability ($O(k_0, T_o) \ge \varepsilon_o I$, Definition $2'$, Eq. (21)) for
sufficiency and an extra recurrence assumption such as periodicity for necessity:

1. **Theorem 1 Sufficiency Counterexample (`theorem1_weak_obs_counterexample`)**:
   Two scalar integrators ($N = 2, n = m = 1$, $A = B = X = F = [1]$, $\mu = 1/2$,
   $\overline{\mu} = 1$) coupled by symmetric undirected Laplacians
   $\mathcal{L}(k) = (k+2)^{-2}\begin{bmatrix}1 & -1\\-1 & 1\end{bmatrix}$
   satisfy Assumptions (A) and (L), Lemma 2, uniform connectedness, and weak uniform observability
   with $T_o = 1$, yet from $x_1(0) = 1, x_2(0) = -1$ the consensus error satisfies
   $x_1(k) - x_2(k) = (k+2)/(k+1) \to 1 \ne 0$.
2. **Theorem 1 Necessity Counterexample (`theorem1_necessity_counterexample`)**:
   Two scalar integrators ($N = 2, n = m = 1$, $A = B = X = F = [1]$, $\mu = 1/4$,
   $\overline{\mu} = 1$) coupled by the finite-switching Laplacian equal to
   $\begin{bmatrix}1 & -1\\-1 & 1\end{bmatrix}$ at perfect-square times $k = j^2$ and $0$ otherwise
   satisfy Assumptions (A) and (L), Lemma 2, finite range, and global state consensus, yet weak
   uniform observability fails because $O(T_o^2 + 1, T_o) = 0$ for every $T_o > 0$.
3. **Example 1 (`example1_period4_failure` and `example1_period8_consensus`, Section III)**:
   Four planar oscillators ($N = 4, n = 2, m = 1$) with $\pi/4$-rotation plant $A$ ($A^4 = -I$)
   and $B = [0, 1]^\top$. Under period-4 cyclic edge switching ($\tau = 1$, Eq. (20)), the graph is
   uniformly connected and satisfies Assumption (L) with $\mu = 1/2, \overline{\mu} = 1$, but weak
   uniform observability fails and global consensus fails (`theorem1_necessity`). Doubling the dwell
   time to $\tau = 2$ (period 8) restores strong uniform observability ($T_o = 7$) and global
   consensus (`theorem1_sufficiency_strong`).
4. **Example 2 (`example2_neutrally_unstable_plant`, Section IV)**:
   Three-dimensional Jordan block $A$ at eigenvalue $1$ with $B = [-1, 1, -1]^\top$ satisfies
   Assumption (A) while $A \otimes_{\mathbb{R}} \mathbb{C}$ is not semisimple, so no $X > 0$
   solves $X = A^\top X A$, whereas Lemma 4 at $\gamma = 11/10$ yields $\varepsilon_\gamma > 0$ and
   a stabilizing ARE solution $X > 0$ with $\|T_F\|_{\mathcal{H}_\infty} < 11/10$.

## Main declarations

- `Papers.arxiv_1710_03398.theorem1_weak_obs_counterexample`
- `Papers.arxiv_1710_03398.theorem1_necessity_counterexample`
- `Papers.arxiv_1710_03398.example1_period4_failure`
- `Papers.arxiv_1710_03398.example1_period8_consensus`
- `Papers.arxiv_1710_03398.example2_neutrally_unstable_plant`
-/

public section

open Filter Matrix
open scoped Topology Kronecker ComplexOrder

namespace Papers.arxiv_1710_03398

/-! ### 1. Theorem 1 Weak-Observability Counterexample -/

section Theorem1Counterexample

/-- Off-diagonal decaying edge weights $a_{i,j}(k) = (k+2)^{-2}$ for $i \ne j$ on `Fin 2`. -/
@[expose] noncomputable def counterexampleWeights (k : ℕ) (i j : Fin 2) : ℝ :=
  if i = j then 0 else ((k + 2 : ℝ) ^ 2)⁻¹

/-- Definitional formula for `counterexampleWeights`. -/
theorem counterexampleWeights_def (k : ℕ) (i j : Fin 2) :
    counterexampleWeights k i j = if i = j then 0 else ((k + 2 : ℝ) ^ 2)⁻¹ := rfl

/-- Time-varying two-agent digraph Laplacian
$\mathcal{L}(k) = (k+2)^{-2}\begin{bmatrix}1 & -1\\-1 & 1\end{bmatrix}$. -/
@[expose] noncomputable def counterexampleLaplacian (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  digraphLaplacian (counterexampleWeights k)

/-- Definitional formula for `counterexampleLaplacian`. -/
theorem counterexampleLaplacian_def (k : ℕ) :
    counterexampleLaplacian k = digraphLaplacian (counterexampleWeights k) := rfl

/-- Explicit orthogonal consensus frame on `Fin 2` with $v_1 = \frac{1}{\sqrt{2}}[1, 1]^\top$ and
$\widehat{V} = \frac{1}{\sqrt{2}}[1, -1]^\top$. -/
noncomputable def counterexampleFrame : OrthogonalConsensusFrame (Fin 2) (Fin 1) where
  v₁ := fun _ ↦ (Real.sqrt 2)⁻¹
  vHat := Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
    if i = 0 then (Real.sqrt 2)⁻¹ else -((Real.sqrt 2)⁻¹)
  v₁_eq := by
    ext i
    simp
  dotProduct_v₁_self := by
    simp only [dotProduct, Fin.sum_univ_two]
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
    linarith
  transpose_vHat_mulVec_v₁ := by
    ext r
    fin_cases r
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  transpose_vHat_mul_vHat := by
    ext r c
    fin_cases r
    fin_cases c
    simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply, Fin.sum_univ_two,
      ↓reduceIte, Fin.isValue, one_ne_zero, neg_mul, mul_neg, neg_neg]
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
    linarith
  outer_add_outer_eq_one := by
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.mul_apply, replicateCol_apply, of_apply, Function.swap,
        hsq] <;> norm_num

private lemma counterexample_assumptionA :
    AssumptionA (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨fun z hz ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have hz1 : z = 1 := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz
    rw [hz1, norm_one]
  · simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 x

private lemma counterexample_assumptionL :
    AssumptionL counterexampleLaplacian (1 / 2) 1 := by
  refine assumptionL_of_isSymm_of_diag_le_one counterexampleLaplacian (1 / 2)
    (fun k ↦ ?_) (fun k ↦ ?_) (fun k i ↦ ?_) (by norm_num) (by norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [counterexampleLaplacian, digraphLaplacian_apply, counterexampleWeights]
  · refine ⟨counterexampleWeights k, fun i j ↦ ?_, fun i ↦ by simp [counterexampleWeights], rfl⟩
    by_cases hij : i = j <;> simp only [counterexampleWeights, hij, ↓reduceIte]
    · exact le_rfl
    · positivity
  · have h0 : counterexampleLaplacian k 0 0 ≤ 1 := by
      simp only [counterexampleLaplacian, digraphLaplacian_apply, ↓reduceIte, Fin.sum_univ_two,
        counterexampleWeights, Fin.isValue, zero_ne_one, zero_add]
      have hk : (1 : ℝ) ≤ (k + 2 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact inv_le_one_of_one_le₀ hk
    have h1 : counterexampleLaplacian k 1 1 ≤ 1 := by
      simp only [counterexampleLaplacian, digraphLaplacian_apply, ↓reduceIte, Fin.sum_univ_two,
        counterexampleWeights, Fin.isValue, one_ne_zero, add_zero]
      have hk : (1 : ℝ) ≤ (k + 2 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact inv_le_one_of_one_le₀ hk
    fin_cases i
    · exact h0
    · exact h1

private lemma counterexample_uniformlyConnected :
    IsUniformlyConnected counterexampleLaplacian := by
  refine ⟨1, Nat.zero_lt_one, fun k w hsum hmul ↦ ?_⟩
  have hk_ne : ((k + 2 : ℝ) ^ 2)⁻¹ ≠ 0 := by positivity
  have h0 := congrFun hmul 0
  simp only [avgLaplacian_def, Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.cast_one,
    inv_one, one_smul, counterexampleLaplacian, mulVec, dotProduct, digraphLaplacian_apply,
    Fin.sum_univ_two, counterexampleWeights, ↓reduceIte, Fin.isValue, zero_ne_one,
    zero_add, Pi.zero_apply] at h0
  have hsum2 : w 0 + w 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
  have hdiff : w 0 - w 1 = 0 := by
    have : ((k + 2 : ℝ) ^ 2)⁻¹ * (w 0 - w 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hk_ne
  ext i
  fin_cases i <;> simp <;> linarith

private lemma counterexample_reducedLaplacian (k : ℕ) :
    reducedLaplacian counterexampleFrame (counterexampleLaplacian k) =
      Matrix.of fun (_ _ : Fin 1) ↦ 2 * ((k + 2 : ℝ) ^ 2)⁻¹ := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  ext r c
  fin_cases r
  fin_cases c
  simp only [reducedLaplacian_def, counterexampleFrame, counterexampleLaplacian,
    digraphLaplacian_apply, counterexampleWeights, Matrix.mul_apply, transpose_apply, of_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add, add_zero]
  calc ((Real.sqrt 2)⁻¹ * ((k + 2 : ℝ) ^ 2)⁻¹ +
          -((Real.sqrt 2)⁻¹) * -((k + 2 : ℝ) ^ 2)⁻¹) * (Real.sqrt 2)⁻¹ +
        ((Real.sqrt 2)⁻¹ * -((k + 2 : ℝ) ^ 2)⁻¹ +
          -((Real.sqrt 2)⁻¹) * ((k + 2 : ℝ) ^ 2)⁻¹) * -((Real.sqrt 2)⁻¹)
      = 4 * ((k + 2 : ℝ) ^ 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
    _ = 2 * ((k + 2 : ℝ) ^ 2)⁻¹ := by rw [hsq]; ring

private lemma counterexample_weaklyObservable :
    IsWeaklyUniformlyObservable (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun k ↦ reducedLaplacian counterexampleFrame (counterexampleLaplacian k)) := by
  refine ⟨1, Nat.zero_lt_one, fun k₀ ↦ ?_⟩
  let G := obsGramian (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (fun k ↦ reducedLaplacian counterexampleFrame (counterexampleLaplacian k)) k₀ 1
  have hsymm : G.IsSymm := by
    ext p q
    fin_cases p
    fin_cases q
    rfl
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hv0 : v (0, 0) ≠ 0 := fun h0 ↦ hv (by ext ⟨r, s⟩; fin_cases r; fin_cases s; exact h0)
  have hG00 : 0 < G (0, 0) (0, 0) := by
    have hIcc : Finset.Icc k₀ (k₀ + 1) = {k₀, k₀ + 1} := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    simp only [G, obsGramian_def, hIcc, Finset.sum_pair (by omega : k₀ ≠ k₀ + 1),
      reducedA_def, reducedF_def, reducedLaplacianM_def, counterexample_reducedLaplacian,
      one_kronecker_one, transpose_one, one_pow, Matrix.one_mul,
      Matrix.add_apply, Matrix.mul_apply, transpose_apply, kroneckerMap_apply, of_apply,
      Matrix.one_apply, ↓reduceIte, mul_one, Fintype.sum_prod_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    positivity
  rw [star_trivial]
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  have hsq_pos : 0 < v (0, 0) * v (0, 0) := mul_self_pos.mpr hv0
  nlinarith

/-- **Theorem 1 Weak-Observability Counterexample (Section III, Theorem 1)**: on $N = 2$ scalar
integrators ($A = B = X = F = [1]$, $\mu = 1/2$, $\overline{\mu} = 1$) with decaying edge weights
$a_{i,j}(k) = (k+2)^{-2}$ ($i \ne j$), Assumptions (A) and (L), Lemma 2, uniform connectedness, and
weak uniform observability ($T_o = 1$) all hold, yet global state consensus fails because the
trajectory from $x_1(0) = 1, x_2(0) = -1$ satisfies $x_1(k) - x_2(k) = (k+2)/(k+1) \to 1 \ne 0$. -/
theorem theorem1_weak_obs_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    AssumptionA A B ∧
    AssumptionL counterexampleLaplacian (1 / 2) 1 ∧
    X.PosDef ∧
    X = Aᵀ * X * A ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) - Bᵀ * X * B).PosSemidef ∧
    F = Bᵀ * X * A ∧
    IsUniformlyConnected counterexampleLaplacian ∧
    IsWeaklyUniformlyObservable A F
      (fun k ↦ reducedLaplacian counterexampleFrame (counterexampleLaplacian k)) ∧
    ¬ AchievesGlobalStateConsensus A B F (1 / 2) counterexampleLaplacian := by
  dsimp only
  refine ⟨counterexample_assumptionA, counterexample_assumptionL, PosDef.one, by simp,
    by simpa using PosSemidef.zero, by simp, counterexample_uniformlyConnected,
    counterexample_weaklyObservable, fun hcons ↦ ?_⟩
  let x₀ : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
  let x := masClosedLoopTrajectory (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2)
    counterexampleLaplacian x₀
  have hformula : ∀ k : ℕ,
      x k (0, 0) - x k (1, 0) = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
    intro k
    induction k with
    | zero =>
      simp [x, x₀]
      norm_num
    | succ k ih =>
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hstep0 : x (k + 1) (0, 0) =
          x k (0, 0) - (1 / 2) * ((k + 2 : ℝ) ^ 2)⁻¹ * (x k (0, 0) - x k (1, 0)) := by
        simp [x, masClosedLoopTrajectory_succ, masClosedLoopMatrix_def,
          counterexampleLaplacian, mulVec, dotProduct, kroneckerMap_apply, digraphLaplacian_apply,
          counterexampleWeights, Fintype.sum_prod_type, Fin.sum_univ_two]
        ring
      have hstep1 : x (k + 1) (1, 0) =
          x k (1, 0) + (1 / 2) * ((k + 2 : ℝ) ^ 2)⁻¹ * (x k (0, 0) - x k (1, 0)) := by
        simp [x, masClosedLoopTrajectory_succ, masClosedLoopMatrix_def,
          counterexampleLaplacian, mulVec, dotProduct, kroneckerMap_apply, digraphLaplacian_apply,
          counterexampleWeights, Fintype.sum_prod_type, Fin.sum_univ_two]
        ring
      rw [hstep0, hstep1]
      have hdiff : x k (0, 0) - (1 / 2) * ((k + 2 : ℝ) ^ 2)⁻¹ * (x k (0, 0) - x k (1, 0)) -
          (x k (1, 0) + (1 / 2) * ((k + 2 : ℝ) ^ 2)⁻¹ * (x k (0, 0) - x k (1, 0))) =
          (1 - ((k + 2 : ℝ) ^ 2)⁻¹) * (x k (0, 0) - x k (1, 0)) := by ring
      rw [hdiff, ih, Nat.cast_add, Nat.cast_one]
      field_simp [hk1, hk2]
      ring
  have htend0 : Tendsto (fun k : ℕ ↦ x k (0, 0) - x k (1, 0)) atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp (hcons x₀ 0 1)) 0
  have htend1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have hrew : (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)) =
        fun k : ℕ ↦ 1 + ((k : ℝ) + 1)⁻¹ := by
      ext k
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]
      ring
    rw [hrew]
    have hnat1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnat1
    simpa using tendsto_const_nhds.add hinv
  have hlim_eq : (0 : ℝ) = 1 := by
    rw [← funext hformula] at htend1
    exact tendsto_nhds_unique htend0 htend1
  norm_num at hlim_eq

/-- Unit-weight two-agent symmetric undirected edge weights on `Fin 2`. -/
def unitTwoAgentWeights (i j : Fin 2) : ℝ :=
  if i = j then 0 else 1

/-- Unit-weight two-agent symmetric Laplacian
$\mathcal{L}_{\mathrm{edge}} = \begin{bmatrix}1 & -1\\-1 & 1\end{bmatrix}$. -/
def unitTwoAgentLaplacian : Matrix (Fin 2) (Fin 2) ℝ :=
  digraphLaplacian unitTwoAgentWeights

/-- Finite-switching two-agent Laplacian equal to `unitTwoAgentLaplacian` at perfect-square times
$k = j^2$ and $0$ otherwise. -/
def squareSwitchLaplacian (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if Nat.sqrt k * Nat.sqrt k = k then unitTwoAgentLaplacian else 0

private lemma sqrt_mul_self_eq_iff (k : ℕ) :
    Nat.sqrt k * Nat.sqrt k = k ↔ ∃ j : ℕ, k = j * j := by
  constructor
  · intro h; exact ⟨Nat.sqrt k, h.symm⟩
  · rintro ⟨j, rfl⟩; rw [Nat.sqrt_eq]

private lemma squareSwitchLaplacian_assumptionL :
    AssumptionL squareSwitchLaplacian (1 / 4) 1 := by
  refine assumptionL_of_isSymm_of_diag_le_one squareSwitchLaplacian (1 / 4)
    (fun k ↦ ?_) (fun k ↦ ?_) (fun k i ↦ ?_) (by norm_num) (by norm_num) <;>
    (dsimp only [squareSwitchLaplacian]; split_ifs)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unitTwoAgentLaplacian, digraphLaplacian_apply, unitTwoAgentWeights]
  · simp
  · refine ⟨unitTwoAgentWeights, fun i j ↦ ?_, fun i ↦ by simp [unitTwoAgentWeights], rfl⟩
    by_cases hij : i = j <;> simp [unitTwoAgentWeights, hij]
  · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ rfl, by ext i j; simp [digraphLaplacian_apply]⟩
  · fin_cases i <;>
      simp [unitTwoAgentLaplacian, digraphLaplacian_apply, unitTwoAgentWeights, Fin.sum_univ_two]
  · simp

private lemma unitTwoAgentLaplacian_reduced :
    reducedLaplacian counterexampleFrame unitTwoAgentLaplacian =
      Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ) := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  ext r c
  fin_cases r
  fin_cases c
  simp only [reducedLaplacian_def, counterexampleFrame, unitTwoAgentLaplacian,
    digraphLaplacian_apply, unitTwoAgentWeights, Matrix.mul_apply, transpose_apply, of_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add, add_zero]
  nlinarith

/-- **Theorem 1 Necessity Counterexample (Section III, Theorem 1)**: on $N = 2$ scalar integrators
($A = B = X = F = [1]$, $\mu = 1/4$, $\overline{\mu} = 1$) with finite-switching Laplacians
$\mathcal{L}(k) = \begin{bmatrix}1 & -1\\-1 & 1\end{bmatrix}$ at perfect-square times $k = j^2$
and $0$ otherwise, Assumptions (A) and (L), Lemma 2, finite range, and global state consensus all
hold (with invertible closed-loop multipliers $1/2$ and $1$), yet weak uniform observability fails
because $O(T_o^2 + 1, T_o) = 0$ for every $T_o > 0$. -/
theorem theorem1_necessity_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    AssumptionA A B ∧
    AssumptionL squareSwitchLaplacian (1 / 4) 1 ∧
    X.PosDef ∧
    X = Aᵀ * X * A ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) - Bᵀ * X * B).PosSemidef ∧
    F = Bᵀ * X * A ∧
    (Set.range squareSwitchLaplacian).Finite ∧
    AchievesGlobalStateConsensus A B F (1 / 4) squareSwitchLaplacian ∧
    ¬ IsWeaklyUniformlyObservable A F
      (fun k ↦ reducedLaplacian counterexampleFrame (squareSwitchLaplacian k)) := by
  dsimp only
  refine ⟨counterexample_assumptionA, squareSwitchLaplacian_assumptionL, PosDef.one, by simp,
    by simpa using PosSemidef.zero, by simp, ?_, ?_, ?_⟩
  · refine ((Set.finite_singleton (0 : Matrix (Fin 2) (Fin 2) ℝ)).union
      (Set.finite_singleton unitTwoAgentLaplacian)).subset ?_
    rintro _ ⟨k, rfl⟩
    dsimp only [squareSwitchLaplacian]
    split_ifs <;> simp
  · rw [lemma1_consensus_iff_reduced_asymp_stable counterexampleFrame
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 / 4) squareSwitchLaplacian_assumptionL]
    intro x₀
    let LHat := fun t ↦ reducedLaplacian counterexampleFrame (squareSwitchLaplacian t)
    let x := reducedTrajectory (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 4) LHat x₀
    have hstep : ∀ k : ℕ, x (k + 1) (0, 0) =
        if Nat.sqrt k * Nat.sqrt k = k then (1 / 2 : ℝ) * x k (0, 0) else x k (0, 0) := by
      intro k
      change (reducedClosedLoopMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 / 4) (LHat k) *ᵥ x k) (0, 0) = _
      rw [reducedClosedLoopMatrix_def, mulVec, dotProduct]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.isValue, Matrix.sub_apply,
        Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply_eq, smul_eq_mul, one_mul, LHat]
      dsimp only [squareSwitchLaplacian]
      split_ifs
      · rw [unitTwoAgentLaplacian_reduced]
        simp only [of_apply]
        ring
      · simp [reducedLaplacian_def]
    have hmono : ∀ a b : ℕ, a ≤ b → |x b (0, 0)| ≤ |x a (0, 0)| := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih =>
        refine le_trans ?_ ih
        rw [hstep m]
        split_ifs
        · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [abs_nonneg (x m (0, 0))]
        · exact le_rfl
    have hsq_bound : ∀ m : ℕ, |x (m * m) (0, 0)| ≤ (1 / 2 : ℝ) ^ m * |x₀ (0, 0)| := by
      intro m
      induction m with
      | zero => simp [x]
      | succ m ih =>
        have hmem : Nat.sqrt (m * m) * Nat.sqrt (m * m) = m * m := by rw [Nat.sqrt_eq]
        have hs : |x (m * m + 1) (0, 0)| = (1 / 2 : ℝ) * |x (m * m) (0, 0)| := by
          rw [hstep (m * m), ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim), abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc |x ((m + 1) * (m + 1)) (0, 0)|
            ≤ |x (m * m + 1) (0, 0)| := hmono _ _ (by nlinarith)
          _ = (1 / 2 : ℝ) * |x (m * m) (0, 0)| := hs
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * |x₀ (0, 0)|) := by gcongr
          _ = (1 / 2 : ℝ) ^ (m + 1) * |x₀ (0, 0)| := by ring
    rw [tendsto_pi_nhds]
    rintro ⟨r, s⟩
    fin_cases r
    fin_cases s
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * |x₀ (0, 0)|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const |x₀ (0, 0)|
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨M * M, fun k hk ↦ ?_⟩
    have hM' := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM'
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    exact lt_of_le_of_lt (le_trans (hmono _ _ hk) (hsq_bound M)) hM'
  · rintro ⟨To, hTo, hpos⟩
    have h0 : obsGramian (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun k ↦ reducedLaplacian counterexampleFrame (squareSwitchLaplacian k))
        (To * To + 1) To = 0 := by
      rw [obsGramian_def]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hnosq : Nat.sqrt k * Nat.sqrt k ≠ k := by
        intro hsq
        obtain ⟨j, rfl⟩ := (sqrt_mul_self_eq_iff k).mp hsq
        by_cases hj : j ≤ To
        · have : j * j ≤ To * To := Nat.mul_le_mul hj hj
          omega
        · have : (To + 1) * (To + 1) ≤ j * j := Nat.mul_le_mul (by omega) (by omega)
          nlinarith
      have hLk : squareSwitchLaplacian k = 0 := by
        dsimp only [squareSwitchLaplacian]
        exact ite_eq_right_iff.mpr (fun h ↦ (hnosq h).elim)
      simp [hLk, reducedLaplacian_def, reducedLaplacianM_def]
    have hpd := hpos (To * To + 1)
    rw [h0] at hpd
    have hgt := hpd.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
      (fun h ↦ by simpa using congrFun h (0, 0))
    simp at hgt

end Theorem1Counterexample

/-! ### 2. Example 1: Periodic Switching Graphs with Period 4 vs. Period 8 -/

section Example1Section

/-- Plant state matrix
$A = \begin{bmatrix}\cos(\pi/4) & \sin(\pi/4)\\-\sin(\pi/4) & \cos(\pi/4)\end{bmatrix}$
for Example 1. -/
noncomputable def example1PlantA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then Real.cos (Real.pi / 4)
    else if i = 0 then Real.sin (Real.pi / 4) else -Real.sin (Real.pi / 4)

/-- Plant input matrix $B = \begin{bmatrix}0\\1\end{bmatrix}$ for Example 1. -/
def example1PlantB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (0 : ℝ) else 1

/-- Unitary Lyapunov matrix $X = I_2$ for Example 1. -/
def example1LyapunovX : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Feedback gain $F = B^\top X A$ for Example 1. -/
noncomputable def example1FeedbackF : Matrix (Fin 1) (Fin 2) ℝ :=
  example1PlantBᵀ * example1LyapunovX * example1PlantA

/-- Normalized Sylvester–Hadamard orthogonal consensus frame on `Fin 4` with entries $\pm 1/2$. -/
noncomputable def example1Frame : OrthogonalConsensusFrame (Fin 4) (Fin 3) where
  v₁ := fun _ ↦ 1 / 2
  vHat := Matrix.of fun (i : Fin 4) (r : Fin 3) ↦
    match i, r with
    | 0, _ => 1 / 2
    | 1, 0 => 1 / 2
    | 1, 1 => -(1 / 2)
    | 1, 2 => -(1 / 2)
    | 2, 0 => -(1 / 2)
    | 2, 1 => 1 / 2
    | 2, 2 => -(1 / 2)
    | 3, 0 => -(1 / 2)
    | 3, 1 => -(1 / 2)
    | 3, 2 => 1 / 2
  v₁_eq := by
    ext i
    have hsqrt4 : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
      change Real.sqrt (4 : ℝ) = 2
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    norm_num
  dotProduct_v₁_self := by
    simp [dotProduct]
    norm_num
  transpose_vHat_mulVec_v₁ := by
    ext r
    fin_cases r <;>
      simp [mulVec, dotProduct, of_apply, Fin.sum_univ_four]
  transpose_vHat_mul_vHat := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, of_apply, Function.swap, Fin.sum_univ_four] <;>
      norm_num
  outer_add_outer_eq_one := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.mul_apply, replicateCol_apply, of_apply, Function.swap,
        Fin.sum_univ_three] <;>
      norm_num

/-- Edge weights for the single undirected link $(i_0, i_1)$ on `Fin 4`. -/
def unitEdgeWeights (i₀ i₁ : Fin 4) (i j : Fin 4) : ℝ :=
  if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then 1 else 0

/-- First cyclic Laplacian $\mathcal{L}_0$ (link between agents $0$ and $1$). -/
def example1Laplacian0 : Matrix (Fin 4) (Fin 4) ℝ :=
  digraphLaplacian (unitEdgeWeights 0 1)

/-- Second cyclic Laplacian $\mathcal{L}_1$ (link between agents $1$ and $2$). -/
def example1Laplacian1 : Matrix (Fin 4) (Fin 4) ℝ :=
  digraphLaplacian (unitEdgeWeights 1 2)

/-- Third cyclic Laplacian $\mathcal{L}_2$ (link between agents $2$ and $3$). -/
def example1Laplacian2 : Matrix (Fin 4) (Fin 4) ℝ :=
  digraphLaplacian (unitEdgeWeights 2 3)

/-- Fourth cyclic Laplacian $\mathcal{L}_3$ (link between agents $3$ and $0$). -/
def example1Laplacian3 : Matrix (Fin 4) (Fin 4) ℝ :=
  digraphLaplacian (unitEdgeWeights 3 0)

/-- Period-4 switching Laplacian schedule ($\tau = 1$) in Example 1 (Section III). -/
def example1LaplacianPer4 (k : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  match k % 4 with
  | 0 => example1Laplacian0
  | 1 => example1Laplacian1
  | 2 => example1Laplacian2
  | _ => example1Laplacian3

/-- Period-8 switching Laplacian schedule with dwell time $\tau = 2$ in Example 1. -/
def example1LaplacianPer8 (k : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  example1LaplacianPer4 (k / 2)

private lemma example1PlantA_entries :
    example1PlantA 0 0 = Real.sqrt 2 / 2 ∧
    example1PlantA 0 1 = Real.sqrt 2 / 2 ∧
    example1PlantA 1 0 = -(Real.sqrt 2 / 2) ∧
    example1PlantA 1 1 = Real.sqrt 2 / 2 := by
  simp [example1PlantA, of_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]

private lemma example1FeedbackF_entries :
    example1FeedbackF 0 0 = -(Real.sqrt 2 / 2) ∧
    example1FeedbackF 0 1 = Real.sqrt 2 / 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := example1PlantA_entries
  refine ⟨?_, ?_⟩ <;>
    simp [example1FeedbackF, example1PlantB, example1LyapunovX, Matrix.mul_apply, of_apply,
      Function.swap, Fin.sum_univ_two, h10, h11]

private lemma example1_lyapunov_props :
    example1LyapunovX.PosDef ∧
    example1LyapunovX = example1PlantAᵀ * example1LyapunovX * example1PlantA ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      example1PlantBᵀ * example1LyapunovX * example1PlantB).PosSemidef ∧
    example1FeedbackF = example1PlantBᵀ * example1LyapunovX * example1PlantA := by
  obtain ⟨h00, h01, h10, h11⟩ := example1PlantA_entries
  have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine ⟨PosDef.one, ?_, ?_, rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example1LyapunovX, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
        h00, h01, h10, h11] <;>
      linarith
  · have hzero : (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        example1PlantBᵀ * example1LyapunovX * example1PlantB = 0 := by
      ext r c
      fin_cases r
      fin_cases c
      simp [example1PlantB, example1LyapunovX, Matrix.mul_apply, of_apply, Function.swap,
        Fin.sum_univ_two]
    rw [hzero]
    exact PosSemidef.zero

private lemma example1PlantA_pow_two :
    example1PlantA ^ 2 = Matrix.of fun i j : Fin 2 ↦
      if i = j then (0 : ℝ) else if i = 0 then 1 else -1 := by
  obtain ⟨h00, h01, h10, h11⟩ := example1PlantA_entries
  have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, of_apply, Fin.sum_univ_two, h00, h01, h10, h11] <;>
    linarith

private lemma example1PlantA_pow_four :
    example1PlantA ^ 4 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h4 : example1PlantA ^ 4 = (example1PlantA ^ 2) * (example1PlantA ^ 2) := by
    rw [← pow_add]
  rw [h4, example1PlantA_pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, of_apply, Fin.sum_univ_two]

private lemma example1_assumptionA : AssumptionA example1PlantA example1PlantB := by
  refine ⟨fun z hz ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have hnot : ¬ IsUnit (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        example1PlantA.map Complex.ofRealHom) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        example1PlantA.map Complex.ofRealHom).det = 0 := by
      by_contra h0
      exact hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h0))
    obtain ⟨h00, h01, h10, h11⟩ := example1PlantA_entries
    set c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    have hc2_real : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hc2 : c ^ 2 = 1 / 2 := by
      dsimp only [c]
      rw [← Complex.ofReal_pow, hc2_real]
      norm_num
    have hdet_eq : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        example1PlantA.map Complex.ofRealHom).det = (z - c) ^ 2 + c ^ 2 := by
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, h00, h01, h10, h11, Complex.ofReal_neg, c]
      ring
    rw [hdet_eq, hc2] at hdet
    have hfac : (z - c - Complex.I * c) * (z - c + Complex.I * c) = 0 := by
      calc (z - c - Complex.I * c) * (z - c + Complex.I * c)
          = (z - c) ^ 2 - (Complex.I ^ 2) * c ^ 2 := by ring
        _ = (z - c) ^ 2 + 1 / 2 := by rw [Complex.I_sq, hc2]; ring
        _ = 0 := hdet
    have hc_norm : ‖c‖ = Real.sqrt 2 / 2 := by
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hz_eq : z = (1 + Complex.I) * c := by linear_combination h1
      have h1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        norm_num
      rw [hz_eq, norm_mul, h1I, hc_norm]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    · have hz_eq : z = (1 - Complex.I) * c := by linear_combination h2
      have h1I : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        norm_num
      rw [hz_eq, norm_mul, h1I, hc_norm]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · let e₀ : Fin 1 → ℝ := fun _ ↦ 1
    let v₀ := ((example1PlantA ^ 0 * example1PlantB) *ᵥ e₀)
    let v₁ := ((example1PlantA ^ 1 * example1PlantB) *ᵥ e₀)
    have hv₀_mem : v₀ ∈ reachableSubmodule example1PlantA example1PlantB :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule example1PlantA example1PlantB 0 e₀
    have hv₁_mem : v₁ ∈ reachableSubmodule example1PlantA example1PlantB :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule example1PlantA example1PlantB 1 e₀
    obtain ⟨h00, h01, h10, h11⟩ := example1PlantA_entries
    have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hx_eq : x = (x 0 * Real.sqrt 2) • v₁ + (x 1 - x 0) • v₀ := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          v₀, v₁, e₀, pow_zero, pow_one, Matrix.one_mul, mulVec, dotProduct,
          Matrix.mul_apply, example1PlantB, of_apply, Fin.sum_univ_two, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte, Fin.reduceEq, h00, h01]
        calc x 0 = x 0 * (Real.sqrt 2 * (Real.sqrt 2 / 2)) := by rw [hsq2, mul_one]
          _ = x 0 * Real.sqrt 2 * ((Real.sqrt 2 / 2 * 0 + Real.sqrt 2 / 2 * 1) * 1) +
                (x 1 - x 0) * (0 * 1) := by ring
      · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          v₀, v₁, e₀, pow_zero, pow_one, Matrix.one_mul, mulVec, dotProduct,
          Matrix.mul_apply, example1PlantB, of_apply, Fin.sum_univ_two, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, one_ne_zero, ↓reduceIte, h10, h11]
        calc x 1 = x 0 * (Real.sqrt 2 * (Real.sqrt 2 / 2)) + (x 1 - x 0) := by
              rw [hsq2]; ring
          _ = x 0 * Real.sqrt 2 * ((-(Real.sqrt 2 / 2) * 0 + Real.sqrt 2 / 2 * 1) * 1) +
                (x 1 - x 0) * (1 * 1) := by ring
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv₁_mem) (Submodule.smul_mem _ _ hv₀_mem)

private lemma unitEdgeLaplacian_assumptionL_helpers (i₀ i₁ : Fin 4) (hne : i₀ ≠ i₁) :
    (digraphLaplacian (unitEdgeWeights i₀ i₁)).IsSymm ∧
    IsDigraphLaplacian (digraphLaplacian (unitEdgeWeights i₀ i₁)) ∧
    ∀ i : Fin 4, digraphLaplacian (unitEdgeWeights i₀ i₁) i i ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> fin_cases i₀ <;> fin_cases i₁ <;>
      simp_all [digraphLaplacian_apply, unitEdgeWeights]
  · refine ⟨unitEdgeWeights i₀ i₁, fun i j ↦ ?_, fun i ↦ ?_, rfl⟩
    · by_cases h : (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) <;> simp [unitEdgeWeights, h]
    · simp only [unitEdgeWeights]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hne
      · rfl
  · intro i
    fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;>
      simp_all [digraphLaplacian_apply, unitEdgeWeights]

private lemma example1_assumptionL_per4 :
    AssumptionL example1LaplacianPer4 (1 / 2) 1 := by
  refine assumptionL_of_isSymm_of_diag_le_one example1LaplacianPer4 (1 / 2)
    (fun k ↦ ?_) (fun k ↦ ?_) (fun k i ↦ ?_) (by norm_num) (by norm_num)
  · dsimp only [example1LaplacianPer4]
    split
    · exact (unitEdgeLaplacian_assumptionL_helpers 0 1 (by decide)).1
    · exact (unitEdgeLaplacian_assumptionL_helpers 1 2 (by decide)).1
    · exact (unitEdgeLaplacian_assumptionL_helpers 2 3 (by decide)).1
    · exact (unitEdgeLaplacian_assumptionL_helpers 3 0 (by decide)).1
  · dsimp only [example1LaplacianPer4]
    split
    · exact (unitEdgeLaplacian_assumptionL_helpers 0 1 (by decide)).2.1
    · exact (unitEdgeLaplacian_assumptionL_helpers 1 2 (by decide)).2.1
    · exact (unitEdgeLaplacian_assumptionL_helpers 2 3 (by decide)).2.1
    · exact (unitEdgeLaplacian_assumptionL_helpers 3 0 (by decide)).2.1
  · dsimp only [example1LaplacianPer4]
    generalize k % 4 = r
    match r with
    | 0 => exact (unitEdgeLaplacian_assumptionL_helpers 0 1 (by decide)).2.2 i
    | 1 => exact (unitEdgeLaplacian_assumptionL_helpers 1 2 (by decide)).2.2 i
    | 2 => exact (unitEdgeLaplacian_assumptionL_helpers 2 3 (by decide)).2.2 i
    | n + 3 => exact (unitEdgeLaplacian_assumptionL_helpers 3 0 (by decide)).2.2 i

private lemma example1_uniformlyConnected_per4 :
    IsUniformlyConnected example1LaplacianPer4 := by
  refine ⟨4, by norm_num, fun k w hsum hmul ↦ ?_⟩
  have hsum_L : ∑ i ∈ Finset.range 4, example1LaplacianPer4 (k + i) =
      example1Laplacian0 + example1Laplacian1 + example1Laplacian2 + example1Laplacian3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hmod4 : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    interval_cases hm : k % 4 <;>
      simp [example1LaplacianPer4, Nat.add_mod, hm] <;>
      abel
  have hmul' : (example1Laplacian0 + example1Laplacian1 +
      example1Laplacian2 + example1Laplacian3) *ᵥ w = 0 := by
    have h4 : ((4 : ℝ)⁻¹) • ((∑ i ∈ Finset.range 4, example1LaplacianPer4 (k + i)) *ᵥ w) = 0 := by
      rw [← smul_mulVec]
      exact hmul
    rw [hsum_L] at h4
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have h0 := congrFun hmul' 0
  have h1 := congrFun hmul' 1
  have h2 := congrFun hmul' 2
  have h3 := congrFun hmul' 3
  simp only [mulVec, dotProduct, Matrix.add_apply, example1Laplacian0, example1Laplacian1,
    example1Laplacian2, example1Laplacian3, digraphLaplacian_apply, unitEdgeWeights,
    Fin.sum_univ_four, Pi.zero_apply] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have hsum4 : w 0 + w 1 + w 2 + w 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  ext i
  fin_cases i <;> simp <;> linarith

private lemma reducedA_pow {V_red S : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) (m : ℕ) :
    (reducedA (V_red := V_red) A) ^ m = (1 : Matrix V_red V_red ℝ) ⊗ₖ (A ^ m) := by
  induction m with
  | zero => simp [reducedA_def]
  | succ m ih =>
    rw [pow_succ, ih, reducedA_def, ← mul_kronecker_mul, Matrix.one_mul, ← pow_succ]

private lemma example1PlantA_pow_three :
    example1PlantA ^ 3 = Matrix.of fun i j : Fin 2 ↦
      if i = j then -(Real.sqrt 2 / 2)
      else if i = 0 then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2) := by
  obtain ⟨h00, h01, h10, h11⟩ := example1PlantA_entries
  rw [pow_succ example1PlantA 2, example1PlantA_pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, of_apply, Fin.sum_univ_two, h00, h01, h10, h11]

private lemma example1_reducedLaplacians_eq :
    reducedLaplacian example1Frame example1Laplacian0 =
      Matrix.of (fun r c : Fin 3 ↦ if r = 0 ∨ c = 0 then (0 : ℝ) else 1) ∧
    reducedLaplacian example1Frame example1Laplacian1 =
      Matrix.of (fun r c : Fin 3 ↦
        if r = 2 ∨ c = 2 then (0 : ℝ) else if r = c then 1 else -1) ∧
    reducedLaplacian example1Frame example1Laplacian2 =
      Matrix.of (fun r c : Fin 3 ↦
        if r = 0 ∨ c = 0 then (0 : ℝ) else if r = c then 1 else -1) ∧
    reducedLaplacian example1Frame example1Laplacian3 =
      Matrix.of (fun r c : Fin 3 ↦ if r = 2 ∨ c = 2 then (0 : ℝ) else 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext r c
      fin_cases r <;> fin_cases c <;>
        simp [reducedLaplacian_def, example1Frame, example1Laplacian0, example1Laplacian1,
          example1Laplacian2, example1Laplacian3, digraphLaplacian_apply, unitEdgeWeights,
          Matrix.mul_apply, of_apply, Function.swap, Fin.sum_univ_four, -Finset.sum_boole] <;>
        norm_num

private lemma example1_period4_not_weaklyObservable :
    ¬ IsWeaklyUniformlyObservable example1PlantA example1FeedbackF
      (fun k ↦ reducedLaplacian example1Frame (example1LaplacianPer4 k)) := by
  rintro ⟨To, _, hpd⟩
  let ξ : Fin 3 × Fin 2 → ℝ := fun p ↦
    match p.1, p.2 with
    | 0, 1 => -1
    | 1, 1 => 1
    | 2, 0 => 1
    | _, _ => 0
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have := congrFun h0 (2, 0)
    simp [ξ] at this
  let AHat := reducedA (V_red := Fin 3) example1PlantA
  let FHat := reducedF (V_red := Fin 3) example1FeedbackF
  let LHat_m := fun k ↦
    reducedLaplacianM (U := Fin 1) (reducedLaplacian example1Frame (example1LaplacianPer4 k))
  obtain ⟨h00, h01, h10, h11⟩ := example1PlantA_entries
  obtain ⟨hf0, hf1⟩ := example1FeedbackF_entries
  obtain ⟨hL0, hL1, hL2, hL3⟩ := example1_reducedLaplacians_eq
  have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hbase : ∀ r ∈ ({0, 1, 2, 3} : Finset ℕ),
      LHat_m r *ᵥ (FHat *ᵥ ((AHat ^ r) *ᵥ ξ)) = 0 := by
    intro r hr
    fin_cases hr
    · ext ⟨idx, u⟩
      fin_cases idx
      all_goals
        fin_cases u
        simp [LHat_m, FHat, AHat, reducedLaplacianM_def, reducedF_def, reducedA_def,
          example1LaplacianPer4, hL0, ξ, mulVec, dotProduct, kroneckerMap_apply,
          of_apply, Matrix.one_apply, Fintype.sum_prod_type,
          Fin.sum_univ_three, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
          hf0, hf1]
    · ext ⟨idx, u⟩
      fin_cases idx
      all_goals
        fin_cases u
        simp [LHat_m, FHat, AHat, reducedLaplacianM_def, reducedF_def, reducedA_def,
          example1LaplacianPer4, hL1, ξ, mulVec, dotProduct, kroneckerMap_apply,
          of_apply, Matrix.one_apply, Fintype.sum_prod_type,
          Fin.sum_univ_three, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
          h00, h01, h10, h11, hf0, hf1]
    · ext ⟨idx, u⟩
      fin_cases idx
      all_goals
        fin_cases u
        simp [LHat_m, FHat, AHat, reducedLaplacianM_def, reducedF_def, reducedA_def,
          example1LaplacianPer4, hL2, ξ, sq, mulVec, dotProduct, kroneckerMap_apply,
          Matrix.mul_apply, of_apply, Matrix.one_apply, Fintype.sum_prod_type,
          Fin.sum_univ_three, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
          h00, h01, h10, h11, hf0, hf1]
      · ring
      · ring
    · ext ⟨idx, u⟩
      fin_cases idx
      all_goals
        fin_cases u
        dsimp only [AHat]
        rw [reducedA_pow, example1PlantA_pow_three]
        simp [LHat_m, FHat, reducedLaplacianM_def, reducedF_def,
          example1LaplacianPer4, hL3, ξ, mulVec, dotProduct, kroneckerMap_apply,
          of_apply, Matrix.one_apply, Fintype.sum_prod_type,
          Fin.sum_univ_three, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
          hf0, hf1]
  have hall_k : ∀ k : ℕ, LHat_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ ξ)) = 0 := by
    intro k
    have hdiv : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
    have hL_mod : LHat_m k = LHat_m (k % 4) := by
      simp [LHat_m, example1LaplacianPer4]
    have hA_pow : AHat ^ k = ((-1 : ℝ) ^ (k / 4)) • (AHat ^ (k % 4)) := by
      have hA4 : AHat ^ 4 = (-1 : ℝ) • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) := by
        dsimp only [AHat]
        rw [reducedA_pow, example1PlantA_pow_four, ← neg_one_smul ℝ,
          kronecker_smul, one_kronecker_one]
      conv_lhs => rw [← hdiv]
      rw [pow_add, pow_mul, hA4, smul_pow, one_pow, smul_mul, Matrix.one_mul]
    have hmod4 : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    rw [hL_mod, hA_pow, smul_mulVec, mulVec_smul, mulVec_smul,
      hbase (k % 4) (by interval_cases hm : k % 4 <;> simp), smul_zero]
  have hpos := (hpd 0).dotProduct_mulVec_pos hξ_ne
  rw [star_trivial] at hpos
  have hzero_quad : ξ ⬝ᵥ (obsGramian example1PlantA example1FeedbackF
      (fun k ↦ reducedLaplacian example1Frame (example1LaplacianPer4 k)) 0 To *ᵥ ξ) = 0 := by
    simp only [obsGramian_def, sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hterm :
        ((AHatᵀ ^ k) * FHatᵀ * (LHat_m k)ᵀ * LHat_m k * FHat * (AHat ^ k)) *ᵥ ξ = 0 := by
      have hk0 := hall_k k
      dsimp only [AHat, FHat, LHat_m] at hk0 ⊢
      simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      rw [hk0, mulVec_zero, mulVec_zero, mulVec_zero]
    rw [hterm, dotProduct_zero]
  linarith

/-- **Example 1, Part A (Period-4 Consensus Failure, Section III)**: for the planar
$\pi/4$-rotation plant $A$ ($A^4 = -I$), $B = [0, 1]^\top$, $X = I_2$, and period-4 cyclic edge
switching ($\tau = 1$) with $\mu = 1/2, \overline{\mu} = 1$, Assumptions (A) and (L), Lemma 2, and
uniform connectedness all hold, yet weak uniform observability fails and global state consensus is
not achieved. -/
theorem example1_period4_failure :
    AssumptionA example1PlantA example1PlantB ∧
    AssumptionL example1LaplacianPer4 (1 / 2) 1 ∧
    example1LyapunovX.PosDef ∧
    example1LyapunovX = example1PlantAᵀ * example1LyapunovX * example1PlantA ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      example1PlantBᵀ * example1LyapunovX * example1PlantB).PosSemidef ∧
    example1FeedbackF = example1PlantBᵀ * example1LyapunovX * example1PlantA ∧
    example1PlantA ^ 4 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    IsUniformlyConnected example1LaplacianPer4 ∧
    ¬ IsWeaklyUniformlyObservable example1PlantA example1FeedbackF
      (fun k ↦ reducedLaplacian example1Frame (example1LaplacianPer4 k)) ∧
    ¬ AchievesGlobalStateConsensus example1PlantA example1PlantB example1FeedbackF
      (1 / 2) example1LaplacianPer4 := by
  obtain ⟨hX, hlyap, hBXB, hF⟩ := example1_lyapunov_props
  refine ⟨example1_assumptionA, example1_assumptionL_per4, hX, hlyap, hBXB, hF,
    example1PlantA_pow_four, example1_uniformlyConnected_per4,
    example1_period4_not_weaklyObservable, fun hcons ↦ ?_⟩
  have hper : ∀ k : ℕ, example1LaplacianPer4 (k + 4) = example1LaplacianPer4 k := fun k ↦ by
    simp [example1LaplacianPer4]
  exact example1_period4_not_weaklyObservable
    (theorem1_necessity example1Frame example1_assumptionL_per4
      hX hlyap ⟨4, by norm_num, hper⟩ hcons)

private lemma example1_assumptionL_per8 :
    AssumptionL example1LaplacianPer8 (1 / 2) 1 := by
  obtain ⟨hμ₀, hμ₁, hlap, hpsd⟩ := example1_assumptionL_per4
  exact ⟨hμ₀, hμ₁, fun k ↦ hlap (k / 2), fun k ↦ hpsd (k / 2)⟩

private lemma example1_ker_F_FA_eq_zero (u : Fin 2 → ℝ)
    (h1 : example1FeedbackF *ᵥ u = 0)
    (h2 : example1FeedbackF *ᵥ (example1PlantA *ᵥ u) = 0) : u = 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := example1PlantA_entries
  obtain ⟨hf0, hf1⟩ := example1FeedbackF_entries
  have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have e1 := congrFun h1 0
  have e2 := congrFun h2 0
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, hf0, hf1, h00, h01, h10, h11]
    at e1 e2
  have he2_simpl : -u 0 = 0 := by
    calc -u 0 = -2 * ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) * u 0 := by rw [hsq2]; ring
      _ = -(Real.sqrt 2 / 2) * (Real.sqrt 2 / 2 * u 0 + Real.sqrt 2 / 2 * u 1) +
            Real.sqrt 2 / 2 * (-(Real.sqrt 2 / 2) * u 0 + Real.sqrt 2 / 2 * u 1) := by ring
      _ = 0 := e2
  have hu0 : u 0 = 0 := by linarith
  rw [hu0, mul_zero, zero_add] at e1
  have hu1 : u 1 = 0 := (mul_eq_zero.mp e1).resolve_left (by positivity)
  ext s
  fin_cases s <;> simp [hu0, hu1]

private lemma example1_ker_reducedLaplacians_eq_zero (y : Fin 3 → ℝ)
    (h0 : reducedLaplacian example1Frame example1Laplacian0 *ᵥ y = 0)
    (h1 : reducedLaplacian example1Frame example1Laplacian1 *ᵥ y = 0)
    (h2 : reducedLaplacian example1Frame example1Laplacian2 *ᵥ y = 0)
    (h3 : reducedLaplacian example1Frame example1Laplacian3 *ᵥ y = 0) : y = 0 := by
  obtain ⟨hL0, hL1, hL2, hL3⟩ := example1_reducedLaplacians_eq
  have e0 := congrFun h0 1
  have e1 := congrFun h1 0
  have e2 := congrFun h2 1
  have e3 := congrFun h3 0
  simp only [hL0, hL1, hL2, hL3, mulVec, dotProduct, of_apply,
    Fin.sum_univ_three, Pi.zero_apply] at e0 e1 e2 e3
  norm_num at e0 e1 e2 e3
  ext r
  fin_cases r <;> simp <;> linarith

private lemma example1_period8_stronglyObservable :
    IsStronglyUniformlyObservable example1PlantA example1FeedbackF
      (fun k ↦ reducedLaplacian example1Frame (example1LaplacianPer8 k)) := by
  have hfinite : (Set.range example1LaplacianPer8).Finite := by
    have hsub : Set.range example1LaplacianPer8 ⊆
        {example1Laplacian0, example1Laplacian1, example1Laplacian2, example1Laplacian3} := by
      rintro _ ⟨k, rfl⟩
      dsimp only [example1LaplacianPer8, example1LaplacianPer4]
      split <;> simp
    exact (Set.toFinite _).subset hsub
  obtain ⟨hX, hlyap, _, _⟩ := example1_lyapunov_props
  refine isStronglyUniformlyObservable_of_isWeaklyUniformlyObservable_of_finite_range
    example1Frame hX hlyap hfinite ⟨7, by norm_num, fun k₀ ↦ ?_⟩
  let LHat8 := fun k ↦ reducedLaplacian example1Frame (example1LaplacianPer8 k)
  let AHat := reducedA (V_red := Fin 3) example1PlantA
  let FHat := reducedF (V_red := Fin 3) example1FeedbackF
  let LHat8_m := fun k ↦ reducedLaplacianM (U := Fin 1) (LHat8 k)
  let G := obsGramian example1PlantA example1FeedbackF LHat8 k₀ 7
  have hsymm : G.IsSymm := by
    rw [IsSymm]
    dsimp only [G]
    rw [obsGramian_def, transpose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [transpose_mul, transpose_transpose, transpose_pow, Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  rw [star_trivial]
  have hquad : v ⬝ᵥ (G *ᵥ v) = ∑ k ∈ Finset.Icc k₀ (k₀ + 7),
      (LHat8_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ v))) ⬝ᵥ
        (LHat8_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ v))) := by
    simp only [G, obsGramian_def, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set u := LHat8_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ v))
    have hterm : ((AHatᵀ ^ k) * FHatᵀ * (LHat8_m k)ᵀ * LHat8_m k * FHat * (AHat ^ k)) *ᵥ v =
        ((AHat ^ k)ᵀ * FHatᵀ * (LHat8_m k)ᵀ) *ᵥ u := by
      rw [transpose_pow]
      simp only [u, ← mulVec_mulVec]
    rw [hterm, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]
  rw [hquad]
  by_contra hle
  push Not at hle
  have hall_term : ∀ k ∈ Finset.Icc k₀ (k₀ + 7),
      LHat8_m k *ᵥ (FHat *ᵥ ((AHat ^ k) *ᵥ v)) = 0 := by
    intro k hk
    have hnn : ∀ j ∈ Finset.Icc k₀ (k₀ + 7),
        0 ≤ (LHat8_m j *ᵥ (FHat *ᵥ ((AHat ^ j) *ᵥ v))) ⬝ᵥ
          (LHat8_m j *ᵥ (FHat *ᵥ ((AHat ^ j) *ᵥ v))) := fun j _ ↦
      Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _
    have hdot0 := le_antisymm ((Finset.single_le_sum hnn hk).trans hle) (hnn k hk)
    ext p
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp
      hdot0 p (Finset.mem_univ p)
    exact mul_self_eq_zero.mp hsq
  have hinv : example1PlantAᵀ * example1PlantA = 1 := by
    simpa [example1LyapunovX] using hlyap.symm
  have hApow_inv : ∀ m : ℕ, example1PlantAᵀ ^ m * example1PlantA ^ m = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc example1PlantAᵀ ^ (m + 1) * example1PlantA ^ (m + 1)
          = example1PlantAᵀ ^ m * (example1PlantAᵀ * example1PlantA) *
              example1PlantA ^ m := by
            rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hinv, Matrix.mul_one, ih]
  have hA_inj : ∀ m : ℕ, Function.Injective (fun u : Fin 3 × Fin 2 → ℝ ↦ (AHat ^ m) *ᵥ u) := by
    intro m u₁ u₂ heq
    have hAinv : (AHatᵀ ^ m) * (AHat ^ m) = 1 := by
      dsimp only [AHat]
      rw [← transpose_pow, reducedA_pow, ← kroneckerMap_transpose, transpose_one,
        ← mul_kronecker_mul, Matrix.one_mul, transpose_pow, hApow_inv m, one_kronecker_one]
    have h1 := congrArg (fun z ↦ (AHatᵀ ^ m) *ᵥ z) heq
    dsimp only at h1
    rw [mulVec_mulVec, mulVec_mulVec, hAinv, one_mulVec, one_mulVec] at h1
    exact h1
  let w : Fin 3 × Fin 2 → ℝ := (AHat ^ k₀) *ᵥ v
  have hw_ne : w ≠ 0 := fun h0 ↦
    hv (hA_inj k₀ (by change w = (AHat ^ k₀) *ᵥ 0; rw [h0, mulVec_zero]))
  have hA8 : AHat ^ 8 = 1 := by
    have h8 : AHat ^ 8 = (AHat ^ 4) * (AHat ^ 4) := by rw [← pow_add]
    have h4 : AHat ^ 4 = (-1 : ℝ) • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) := by
      dsimp only [AHat]
      rw [reducedA_pow, example1PlantA_pow_four, ← neg_one_smul ℝ,
        kronecker_smul, one_kronecker_one]
    rw [h8, h4, smul_mul, Matrix.one_mul, smul_smul]
    norm_num
  have hdwell_zero : ∀ i : Fin 4,
      (reducedLaplacian example1Frame (example1LaplacianPer4 i) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w = 0 := by
    intro i
    let m₁ : ℕ := (8 + 2 * i.1 - k₀ % 8) % 8
    let m₂ : ℕ := (m₁ + 1) % 8
    have hm₁_lt : m₁ < 8 := Nat.mod_lt _ (by norm_num)
    have hm₂_lt : m₂ < 8 := Nat.mod_lt _ (by norm_num)
    have hmod1 : (k₀ + m₁) % 8 = 2 * i.1 := by
      dsimp only [m₁]
      rw [Nat.add_mod, Nat.mod_mod]
      have : k₀ % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have : i.1 < 4 := i.2
      omega
    have hmod2 : (k₀ + m₂) % 8 = 2 * i.1 + 1 := by
      dsimp only [m₂]
      rw [Nat.add_mod, Nat.mod_mod]
      have : (k₀ + m₁) % 8 = 2 * i.1 := hmod1
      have : k₀ % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have : i.1 < 4 := i.2
      omega
    have hL1 : LHat8_m (k₀ + m₁) =
        reducedLaplacianM (U := Fin 1)
          (reducedLaplacian example1Frame (example1LaplacianPer4 i)) := by
      dsimp only [LHat8_m, LHat8, example1LaplacianPer8]
      have hdiv1 : (k₀ + m₁) / 2 % 4 = i.1 % 4 := by
        have h1 := Nat.div_add_mod (k₀ + m₁) 8
        omega
      simp only [example1LaplacianPer4, hdiv1]
    have hL2 : LHat8_m (k₀ + m₂) =
        reducedLaplacianM (U := Fin 1)
          (reducedLaplacian example1Frame (example1LaplacianPer4 i)) := by
      dsimp only [LHat8_m, LHat8, example1LaplacianPer8]
      have hdiv2 : (k₀ + m₂) / 2 % 4 = i.1 % 4 := by
        have h2 := Nat.div_add_mod (k₀ + m₂) 8
        omega
      simp only [example1LaplacianPer4, hdiv2]
    have ht1 := hall_term (k₀ + m₁) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have ht2 := hall_term (k₀ + m₂) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hL1, Nat.add_comm k₀ m₁, pow_add, ← mulVec_mulVec] at ht1
    rw [hL2, pow_add] at ht2
    have hAm2 : AHat ^ m₂ = AHat * (AHat ^ m₁) := by
      dsimp only [m₂]
      by_cases hm17 : m₁ = 7
      · rw [hm17]
        simp [hA8, ← pow_succ']
      · have hlt : m₁ + 1 < 8 := by omega
        rw [Nat.mod_eq_of_lt hlt, pow_succ']
    rw [hAm2, ← mul_assoc, ← pow_succ, ← pow_add,
      show k₀ + 1 + m₁ = m₁ + 1 + k₀ by omega, pow_add, pow_succ', ← mulVec_mulVec] at ht2
    let LHat_i := reducedLaplacian example1Frame (example1LaplacianPer4 i)
    let z : Fin 3 × Fin 2 → ℝ := (AHat ^ m₁) *ᵥ w
    have ht1_z : reducedLaplacianM (U := Fin 1) LHat_i *ᵥ (FHat *ᵥ z) = 0 := by
      simpa only [LHat_i, z, w, Matrix.mul_assoc, ← mulVec_mulVec] using ht1
    have ht2_z : reducedLaplacianM (U := Fin 1) LHat_i *ᵥ (FHat *ᵥ (AHat *ᵥ z)) = 0 := by
      simpa only [LHat_i, z, w, pow_mul_comm' AHat m₁, Matrix.mul_assoc, ← mulVec_mulVec] using ht2
    have hz_step : ∀ r : Fin 3, ∀ s : Fin 2,
        (LHat_i *ᵥ fun r' ↦ z (r', s)) r = 0 := by
      intro r s
      have hvec : (fun s' : Fin 2 ↦ (LHat_i *ᵥ fun r' ↦ z (r', s')) r) = 0 := by
        refine example1_ker_F_FA_eq_zero _ ?_ ?_
        · ext u
          have hu0 : u = 0 := Subsingleton.elim u 0
          subst hu0
          have h1r := congrFun ht1_z (r, 0)
          simp only [FHat, reducedLaplacianM_def, reducedF_def, mulVec, dotProduct,
            kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique,
            Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply, ↓reduceIte,
            mul_one, Pi.zero_apply] at h1r ⊢
          have hdiag_sum : ∀ x : Fin 3,
              (∑ x_1 : Fin 3,
                ((if x = x_1 then (1 : ℝ) else 0) * example1FeedbackF 0 0 * z (x_1, 0) +
                 (if x = x_1 then (1 : ℝ) else 0) * example1FeedbackF 0 1 * z (x_1, 1))) =
              example1FeedbackF 0 0 * z (x, 0) + example1FeedbackF 0 1 * z (x, 1) := by
            intro x
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Finset.sum_eq_zero, add_zero]
            · simp
            · intro x' hx'
              have hne : x ≠ x' := (Finset.ne_of_mem_erase hx').symm
              simp [hne]
          simp_rw [hdiag_sum] at h1r
          calc example1FeedbackF 0 0 * ∑ x : Fin 3, LHat_i r x * z (x, 0) +
                example1FeedbackF 0 1 * ∑ x : Fin 3, LHat_i r x * z (x, 1)
              = ∑ x : Fin 3, LHat_i r x *
                  (example1FeedbackF 0 0 * z (x, 0) + example1FeedbackF 0 1 * z (x, 1)) := by
                  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun x _ ↦ by ring
            _ = 0 := h1r
        · ext u
          have hu0 : u = 0 := Subsingleton.elim u 0
          subst hu0
          have h2r := congrFun ht2_z (r, 0)
          simp only [FHat, AHat, reducedLaplacianM_def, reducedF_def, reducedA_def, mulVec,
            dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply,
            ↓reduceIte, mul_one, Pi.zero_apply] at h2r ⊢
          have h2r_simp : ∑ x : Fin 3, LHat_i r x *
              (example1FeedbackF 0 0 *
                (example1PlantA 0 0 * z (x, 0) + example1PlantA 0 1 * z (x, 1)) +
               example1FeedbackF 0 1 *
                (example1PlantA 1 0 * z (x, 0) + example1PlantA 1 1 * z (x, 1))) = 0 := by
            rw [← h2r]
            refine Finset.sum_congr rfl fun x _ ↦ congrArg (LHat_i r x * ·) ?_
            fin_cases x <;>
              simp [Fin.sum_univ_three]
          calc example1FeedbackF 0 0 *
                (example1PlantA 0 0 * ∑ x : Fin 3, LHat_i r x * z (x, 0) +
                 example1PlantA 0 1 * ∑ x : Fin 3, LHat_i r x * z (x, 1)) +
              example1FeedbackF 0 1 *
                (example1PlantA 1 0 * ∑ x : Fin 3, LHat_i r x * z (x, 0) +
                 example1PlantA 1 1 * ∑ x : Fin 3, LHat_i r x * z (x, 1))
              = ∑ x : Fin 3, LHat_i r x *
                  (example1FeedbackF 0 0 *
                    (example1PlantA 0 0 * z (x, 0) + example1PlantA 0 1 * z (x, 1)) +
                   example1FeedbackF 0 1 *
                    (example1PlantA 1 0 * z (x, 0) + example1PlantA 1 1 * z (x, 1))) := by
                  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun x _ ↦ by ring
            _ = 0 := h2r_simp
      exact congrFun hvec s
    have hz_zero : (LHat_i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ z = 0 := by
      ext ⟨r, s⟩
      simpa [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
        using hz_step r s
    have hcomm : (LHat_i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (AHat ^ m₁) =
        (AHat ^ m₁) * (LHat_i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      dsimp only [AHat]
      rw [reducedA_pow, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    refine hA_inj m₁ ?_
    calc (AHat ^ m₁) *ᵥ ((LHat_i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w)
        = ((AHat ^ m₁) * (LHat_i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ w := by
            rw [mulVec_mulVec]
      _ = ((LHat_i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (AHat ^ m₁)) *ᵥ w := by
            rw [hcomm]
      _ = (LHat_i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ z := by
            dsimp only [z]; rw [← mulVec_mulVec]
      _ = (AHat ^ m₁) *ᵥ 0 := by
            rw [hz_zero, mulVec_zero]
  have hw_slice : ∀ i : Fin 4, ∀ s : Fin 2,
      reducedLaplacian example1Frame (example1LaplacianPer4 i) *ᵥ
        (fun r' : Fin 3 ↦ w (r', s)) = 0 := by
    intro i s
    ext r
    have hwi := congrFun (hdwell_zero i) (r, s)
    simpa [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply] using hwi
  have hw_zero : w = 0 := by
    ext ⟨r, s⟩
    have hy0 : (fun r' : Fin 3 ↦ w (r', s)) = 0 :=
      example1_ker_reducedLaplacians_eq_zero _
        (hw_slice 0 s) (hw_slice 1 s) (hw_slice 2 s) (hw_slice 3 s)
    exact congrFun hy0 r
  exact hw_ne hw_zero

/-- **Example 1, Part B (Period-8 Dwell-Time-2 Consensus, Section III)**: doubling the dwell time
to $\tau = 2$ (period 8) yields strong uniform observability (`IsStronglyUniformlyObservable`)
and global state consensus (`AchievesGlobalStateConsensus`) via `theorem1_sufficiency_strong`. -/
theorem example1_period8_consensus :
    AssumptionA example1PlantA example1PlantB ∧
    AssumptionL example1LaplacianPer8 (1 / 2) 1 ∧
    IsStronglyUniformlyObservable example1PlantA example1FeedbackF
      (fun k ↦ reducedLaplacian example1Frame (example1LaplacianPer8 k)) ∧
    AchievesGlobalStateConsensus example1PlantA example1PlantB example1FeedbackF
      (1 / 2) example1LaplacianPer8 := by
  obtain ⟨hX, hlyap, hBXB, hF⟩ := example1_lyapunov_props
  refine ⟨example1_assumptionA, example1_assumptionL_per8,
    example1_period8_stronglyObservable, ?_⟩
  exact theorem1_sufficiency_strong example1Frame example1_assumptionL_per8
    hX hlyap hBXB hF example1_period8_stronglyObservable

end Example1Section

/-! ### 3. Example 2: Neutrally Unstable Jordan Plant and ARE Synthesis -/

section Example2Section

/-- Three-dimensional upper-triangular Jordan block
$A = \begin{bmatrix}1 & 1 & 0\\0 & 1 & 1\\0 & 0 & 1\end{bmatrix}$
at eigenvalue $1$ for Example 2. -/
def example2PlantA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then (1 : ℝ) else if i.1 + 1 = j.1 then 1 else 0

/-- Input matrix $B = \begin{bmatrix}-1\\1\\-1\end{bmatrix}$ for Example 2. -/
def example2PlantB : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i.1 % 2 = 0 then (-1 : ℝ) else 1

private lemma example2_assumptionA : AssumptionA example2PlantA example2PlantB := by
  refine ⟨fun z hz ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have hnot : ¬ IsUnit (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        example2PlantA.map Complex.ofRealHom) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz
    have hdet : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        example2PlantA.map Complex.ofRealHom).det = 0 := by
      by_contra h0
      exact hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h0))
    have hdet_eq : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        example2PlantA.map Complex.ofRealHom).det = (z - 1) ^ 3 := by
      simp [Matrix.det_fin_three, example2PlantA, of_apply]
      ring
    rw [hdet_eq] at hdet
    have hz1 : z = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdet)
    rw [hz1, norm_one]
  · let e₀ : Fin 1 → ℝ := fun _ ↦ 1
    let v₀ := ((example2PlantA ^ 0 * example2PlantB) *ᵥ e₀)
    let v₁ := ((example2PlantA ^ 1 * example2PlantB) *ᵥ e₀)
    let v₂ := ((example2PlantA ^ 2 * example2PlantB) *ᵥ e₀)
    have hv₀_mem : v₀ ∈ reachableSubmodule example2PlantA example2PlantB :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule example2PlantA example2PlantB 0 e₀
    have hv₁_mem : v₁ ∈ reachableSubmodule example2PlantA example2PlantB :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule example2PlantA example2PlantB 1 e₀
    have hv₂_mem : v₂ ∈ reachableSubmodule example2PlantA example2PlantB :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule example2PlantA example2PlantB 2 e₀
    have hx_eq : x = (-x 0) • v₀ + (2 * x 0 + x 1 - x 2) • v₁ + (-x 0 - x 1) • v₂ := by
      ext i
      fin_cases i <;>
        simp [v₀, v₁, v₂, e₀, sq, pow_zero, pow_one, Matrix.one_mul, mulVec, dotProduct,
          Matrix.mul_apply, example2PlantA, example2PlantB, of_apply,
          Fin.sum_univ_three, Finset.univ_unique, Fin.default_eq_zero];
        ring
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hv₀_mem) (Submodule.smul_mem _ _ hv₁_mem))
      (Submodule.smul_mem _ _ hv₂_mem)

private lemma example2_not_isSemisimple :
    ¬ Module.End.IsSemisimple (Matrix.toLin' (example2PlantA.map Complex.ofRealHom)) := by
  let Aℂ : Matrix (Fin 3) (Fin 3) ℂ := example2PlantA.map Complex.ofRealHom
  let f : Module.End ℂ (Fin 3 → ℂ) := Matrix.toLin' Aℂ
  rw [Module.End.isSemisimple_iff]
  push Not
  let e₀ : Fin 3 → ℂ := ![1, 0, 0]
  let e₁ : Fin 3 → ℂ := ![0, 1, 0]
  let p : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ ({e₀} : Set (Fin 3 → ℂ))
  have hp_inv : p ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule, Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
    have hfe₀ : f e₀ = e₀ := by
      ext i
      fin_cases i <;>
        simp [f, Aℂ, e₀, example2PlantA, Matrix.toLin'_apply, mulVec, dotProduct,
          of_apply, Fin.sum_univ_three]
    rw [hfe₀]
    exact Submodule.subset_span (Set.mem_singleton e₀)
  refine ⟨p, hp_inv, fun q hq_inv hcompl ↦ ?_⟩
  have hsup : p ⊔ q = ⊤ := codisjoint_iff.mp hcompl.2
  have he₁_mem : e₁ ∈ p ⊔ q := hsup ▸ Submodule.mem_top
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp he₁_mem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hw_eq : w = e₁ - c • e₀ := eq_sub_of_add_eq' huw
  have hfw_mem : f w ∈ q := (Module.End.mem_invtSubmodule f).mp hq_inv hw
  have hdiff_mem : f w - w ∈ q := q.sub_mem hfw_mem hw
  have hdiff_eq : f w - w = e₀ := by
    rw [hw_eq]
    ext i
    fin_cases i <;>
      simp [f, Aℂ, e₀, e₁, example2PlantA, Matrix.toLin'_apply, mulVec, dotProduct,
        of_apply, Fin.sum_univ_three]
  rw [hdiff_eq] at hdiff_mem
  have he₀_p : e₀ ∈ p := Submodule.subset_span (Set.mem_singleton e₀)
  have he₀_inf : e₀ ∈ p ⊓ q := Submodule.mem_inf.mpr ⟨he₀_p, hdiff_mem⟩
  rw [disjoint_iff.mp hcompl.1, Submodule.mem_bot] at he₀_inf
  have h10 := congrFun he₀_inf 0
  simp [e₀] at h10

/-- **Example 2 (Neutrally Unstable Jordan Plant and ARE Synthesis, Section IV)**: for the
three-dimensional Jordan block $A$ at eigenvalue $1$ with $B = [-1, 1, -1]^\top$, Assumption (A)
holds while $A \otimes_{\mathbb{R}} \mathbb{C}$ is not semisimple (so no $X > 0$ solves
$X = A^\top X A$), whereas Lemma 4 at $\gamma = 11/10$ yields $\varepsilon_\gamma > 0$ and a
stabilizing ARE solution $X > 0$ achieving $\|T_F\|_{\mathcal{H}_\infty} < 11/10$. -/
theorem example2_neutrally_unstable_plant :
    AssumptionA example2PlantA example2PlantB ∧
    ¬ Module.End.IsSemisimple (Matrix.toLin' (example2PlantA.map Complex.ofRealHom)) ∧
    (¬ ∃ X : Matrix (Fin 3) (Fin 3) ℝ,
      X.PosDef ∧ X = example2PlantAᵀ * X * example2PlantA) ∧
    ∃ εγ : ℝ, 0 < εγ ∧ ∃ X : Matrix (Fin 3) (Fin 3) ℝ,
      X.PosDef ∧
      IsAreSolution example2PlantA example2PlantB (11 / 10) εγ X ∧
      let F := areFeedbackGain example2PlantA example2PlantB X (11 / 10)
      Matrix.IsSchurStable (example2PlantA - example2PlantB * F) ∧
      hinfNorm (example2PlantA - example2PlantB * F) example2PlantB F < 11 / 10 := by
  obtain ⟨εγ, hεγ, X, hare, hschur, _, hhinf⟩ :=
    lemma4 example2_assumptionA (by norm_num : (1 : ℝ) < 11 / 10)
  exact ⟨example2_assumptionA, example2_not_isSemisimple,
    not_exists_posDef_lyapunov_of_not_isSemisimple example2_not_isSemisimple,
    εγ, hεγ, X, hare.2.2.1, hare, hschur, hhinf⟩

end Example2Section

end Papers.arxiv_1710_03398
