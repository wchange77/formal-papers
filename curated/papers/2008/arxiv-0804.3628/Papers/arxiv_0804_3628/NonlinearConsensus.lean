module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiwei Liu and Tianping Chen, "Consensus Problems in Networks of Agents under Nonlinear Protocols
with Directed Interaction Topology", arXiv:0804.3628v1 (2008-04-22),
https://arxiv.org/abs/0804.3628. Original paper copyright (c) 2008 Xiwei Liu and Tianping Chen,
licensed under Creative Commons Attribution 3.0 Unported (CC BY 3.0)
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_0804_3628.SpectralTheory
public import Papers.arxiv_0804_3628.LyapunovPotential

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.QuasiFejer
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonlinear Consensus on Strongly Connected Directed Graphs

Formalization of Section III.C of Liu and Chen (`arXiv:0804.3628v1`), establishing collective
decision invariance, symmetrized stationary-weighted Laplacian quadratic forms and Rayleigh
spectral gaps, global consensus under strictly increasing protocols, exponential consensus under
secant lower bounds, and sharpness counterexamples:

1. **Collective decision and time invariance**: `weightedDecision` (`x_ξ = ∑ i, ξ_i x_i`), constant
   and shift identities (`weightedDecision_const`, `weightedDecision_sub_const`), and trajectory
   conservation `weightedDecision_invariant` along any forward solution without monotonicity or
   continuity assumptions on `h`.
2. **Symmetrized weighted Laplacian `B = (Ξ L + Lᵀ Ξ) / 2`**: `symmWeightedLaplacian`, symmetry
   (`symmWeightedLaplacian_isSymm`), zero row sums (`symmWeightedLaplacian_rowSum_zero`),
   nonpositive/negative off-diagonal entries (`symmWeightedLaplacian_offDiag_nonpos`,
   `symmWeightedLaplacian_offDiag_neg_of_pos`), pairing and weighted Dirichlet identities
   (`dotProduct_symmWeightedLaplacian_eq_dotProduct_diag_outLaplacian`,
   `dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet`), ordered sum-of-squares decomposition
   (`dotProduct_symmWeightedLaplacian_eq_neg_sum_gt`), positive semidefiniteness and agreement-set
   kernel (`dotProduct_symmWeightedLaplacian_nonneg`,
   `dotProduct_symmWeightedLaplacian_eq_zero_iff`), and positive weighted Rayleigh spectral gap
   (`exists_pos_spectralGap_symmWeightedLaplacian`).
3. **Global nonlinear and linear consensus**: unconditional asymptotic convergence of any forward
   trajectory for arbitrary `StrictMono h` (`reachesConsensus_of_strictMono`), global Peano forward
   existence and consensus when `Continuous h` also holds
   (`exists_globalSolution_and_reachesConsensus`), and existence, uniqueness, and exponential
   consensus for linear protocols (`linear_consensus_unique_exp`).
4. **Exponential consensus under secant lower bounds**: quadratic dissipation comparison
   (`dissipation_le_alpha_sq`, `dissipation_sum_gt_le_alpha_sq`), unconditional exponential
   trajectory convergence (`reachesConsensusExp_of_chord_lb`), and global Peano existence with
   exponential consensus (`exists_globalSolution_and_reachesConsensusExp`).
5. **Counterexamples and formalization witnesses**: non-existence of a global classical forward
   trajectory on `Fin 2` for a discontinuous strictly increasing protocol with chord slope `≥ 1`
   (`not_exists_globalSolution_discontinuous_finTwo`), non-vanishing of `ξᵀ A` on the 3-agent
   digraph of Section IV (`stationaryWeights_vecMul_adj_ne_zero_sectionFour`), and
   neighbor-restricted dissipation discrepancy in display `(9)`
   (`neighborSum_dissipation_ne_quadForm_sectionFour`).

## Main declarations (`namespace Papers.«arxiv-0804.3628»`)

- `weightedDecision`, `weightedDecision_def`, `weightedDecision_const`,
  `weightedDecision_sub_const`, `weightedDecision_invariant`
- `symmWeightedLaplacian`, `symmWeightedLaplacian_def`, `symmWeightedLaplacian_apply`,
  `symmWeightedLaplacian_isSymm`, `symmWeightedLaplacian_rowSum_zero`,
  `symmWeightedLaplacian_offDiag_nonpos`, `symmWeightedLaplacian_offDiag_neg_of_pos`,
  `dotProduct_symmWeightedLaplacian_eq_dotProduct_diag_outLaplacian`,
  `dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet`,
  `dotProduct_symmWeightedLaplacian_eq_neg_sum_gt`, `dotProduct_symmWeightedLaplacian_nonneg`,
  `dotProduct_symmWeightedLaplacian_eq_zero_iff`, `exists_pos_spectralGap_symmWeightedLaplacian`
- `sum_stationaryWeights_mul_sub_protocol_eq_neg_quadForm`, `reachesConsensus_of_strictMono`,
  `exists_globalSolution_and_reachesConsensus`, `linear_consensus_unique_exp`
- `dissipation_le_alpha_sq`, `dissipation_sum_gt_le_alpha_sq`,
  `reachesConsensusExp_of_chord_lb`, `exists_globalSolution_and_reachesConsensusExp`
- `not_exists_globalSolution_discontinuous_finTwo`,
  `stationaryWeights_vecMul_adj_ne_zero_sectionFour`,
  `neighborSum_dissipation_ne_quadForm_sectionFour`

## Source correspondence

- `chent.tex` (`arXiv:0804.3628v1`, Section III.C):
  - Reference node `x_ξ(t)`, Eq. (6), and Proposition 1 (`chent.tex:263-276`):
    `weightedDecision`, `weightedDecision_invariant`.
  - Symmetrized matrix `B = (Ξ L + Lᵀ Ξ) / 2` and Eq. (9) (`chent.tex:293-304`):
    `symmWeightedLaplacian`, `symmWeightedLaplacian_isSymm`, `symmWeightedLaplacian_rowSum_zero`,
    `symmWeightedLaplacian_offDiag_nonpos`,
    `dotProduct_symmWeightedLaplacian_eq_dotProduct_diag_outLaplacian`,
    `dotProduct_symmWeightedLaplacian_eq_neg_sum_gt`,
    `sum_stationaryWeights_mul_sub_protocol_eq_neg_quadForm`.
  - Theorem 1 and Eqs. (10)–(11) (`chent.tex:254-261, 278-323`):
    `reachesConsensus_of_strictMono`, `exists_globalSolution_and_reachesConsensus`.
  - Remark 2 (`chent.tex:325-331`): `linear_consensus_unique_exp`.
  - Remark 3 and Eq. (12) (`chent.tex:333-345`): `dissipation_le_alpha_sq`,
    `dissipation_sum_gt_le_alpha_sq`, `reachesConsensusExp_of_chord_lb`,
    `exists_globalSolution_and_reachesConsensusExp`.

## Formalization notes

- **Section III.A / III.C (`chent.tex:212-213, 254-261, 333-345`, `arXiv:0804.3628v1`)**:
  Theorem 1 and Remark 3 state global realization of consensus for all initial states under a
  strictly increasing protocol `h` (with `h(0) = 0`), without explicitly assuming continuity of
  `h`. Any classical forward solution on `[0, ∞)` indeed converges to `x_ξ` (exponentially under
  the chord lower bound of Remark 3) without continuity of `h` or `h(0) = 0`
  (`reachesConsensus_of_strictMono`, `reachesConsensusExp_of_chord_lb`), whereas global existence
  of a classical ODE trajectory can fail at jump discontinuities of `h` even on a 2-node strongly
  connected loopless graph with `h(0) = 0` and chord slope `≥ 1`
  (`not_exists_globalSolution_discontinuous_finTwo`), and holds once `Continuous h` is assumed
  (`exists_globalSolution_and_reachesConsensus`, `exists_globalSolution_and_reachesConsensusExp`).
- **Section III.C, display `(6)` (`chent.tex:268`, `arXiv:0804.3628v1`)**: the intermediate
  algebraic step writes `\sum_{i=1}^n \xi_i a_{ij} = 0` in place of the left-Laplacian identity
  `\sum_{i=1}^n \xi_i l_{ij} = 0` (`stationaryWeights_vecMul_adj_ne_zero_sectionFour`);
  Proposition 1 (`weightedDecision_invariant`) holds as stated via `ξᵀ L = 0`.
- **Section III.C, display `(9)` (`chent.tex:299-301`, `arXiv:0804.3628v1`)**: restricting the
  inner sum in `-\sum_{i=1}^n \xi_i h(x_i(t)) \sum_{j \in \mathcal{N}_i} l_{ij} h(x_j(t))` to
  neighbors `j ∈ \mathcal{N}_i` omits the diagonal terms `l_{ii} h(x_i(t))`
  (`neighborSum_dissipation_ne_quadForm_sectionFour`); using the full sum `j = 1, ..., n` yields
  `sum_stationaryWeights_mul_sub_protocol_eq_neg_quadForm`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_0804_3628

/-! ### 1. Collective decision functional and time invariance -/

section WeightedDecision

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Collective group decision (virtual leader state) `∑ i, stationaryWeights A i * x i` associated
with the stationary left zero eigenvector `stationaryWeights A`. -/
noncomputable def weightedDecision (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, stationaryWeights A i * x i

/-- Definitional expansion of `weightedDecision`. -/
theorem weightedDecision_def (A : Matrix V V ℝ) (x : V → ℝ) :
    weightedDecision A x = ∑ i, stationaryWeights A i * x i := by rfl

@[simp, grind =]
theorem weightedDecision_zero (A : Matrix V V ℝ) : weightedDecision A 0 = 0 := by
  simp [weightedDecision_def]

private noncomputable def weightedDecisionCLM (A : Matrix V V ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ i : V, stationaryWeights A i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i

private lemma weightedDecisionCLM_apply (A : Matrix V V ℝ) (x : V → ℝ) :
    weightedDecisionCLM A x = weightedDecision A x := by
  simp [weightedDecisionCLM, weightedDecision_def, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

private lemma weightedDecisionCLM_neg_outLaplacian_mulVec {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (z : V → ℝ) :
    weightedDecisionCLM A (-(A.outLaplacian *ᵥ z)) = 0 := by
  rw [map_neg, weightedDecisionCLM_apply, weightedDecision_def]
  change -(stationaryWeights A ⬝ᵥ (A.outLaplacian *ᵥ z)) = 0
  rw [Matrix.dotProduct_mulVec, stationaryWeights_vecMul_outLaplacian hA hconn, zero_dotProduct,
    neg_zero]

/-- On a uniform state `fun _ ↦ c`, `weightedDecision A` evaluates to `c` for any strongly
connected nonnegative weight matrix `A`. -/
theorem weightedDecision_const {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (c : ℝ) :
    weightedDecision A (fun _ ↦ c) = c := by
  rw [weightedDecision_def, ← Finset.sum_mul, sum_stationaryWeights_eq_one hA hconn, one_mul]

/-- Subtracting a uniform constant `c` shifts `weightedDecision A x` by `-c` for any strongly
connected nonnegative weight matrix `A`. -/
theorem weightedDecision_sub_const {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (x : V → ℝ) (c : ℝ) :
    weightedDecision A (fun i ↦ x i - c) = weightedDecision A x - c := by
  simp only [weightedDecision_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_stationaryWeights_eq_one hA hconn, one_mul]

/-- **Time invariance of the collective decision**: for any strongly connected nonnegative weight
matrix `A`, any function `h : ℝ → ℝ` (with no monotonicity or continuity assumptions), and any
trajectory `x : ℝ → V → ℝ` solving `x' = -(A.outLaplacian *ᵥ (h ∘ x))` on `[0, ∞)`,
`weightedDecision A (x t) = weightedDecision A (x 0)` for all `t ≥ 0`. -/
theorem weightedDecision_invariant {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {h : ℝ → ℝ} {x : ℝ → V → ℝ}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) (Set.Ici 0) t) :
    ∀ t ≥ 0, weightedDecision A (x t) = weightedDecision A (x 0) := by
  intro t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · rfl
  · let φ := weightedDecisionCLM A
    have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s ↦ φ (x s))
      (fun s hs ↦ (φ.hasFDerivAt.comp_hasDerivWithinAt s
        ((hx s hs.1).mono Icc_subset_Ici_self)).differentiableWithinAt)
      (fun s hs ↦ by
        have hd : HasDerivWithinAt (fun r ↦ φ (x r)) 0 (Icc 0 t) s := by
          have h1 := φ.hasFDerivAt.comp_hasDerivWithinAt s
            ((hx s hs.1).mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
          rw [weightedDecisionCLM_neg_outLaplacian_mulVec hA hconn (h ∘ x s)] at h1
          exact h1
        have hf := hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht_pos s hs)
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
      ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
    simpa only [φ, weightedDecisionCLM_apply] using hconst

end WeightedDecision

/-! ### 2. Symmetrized stationary-weighted Laplacian and Rayleigh spectral gap -/

section SymmWeightedLaplacian

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Symmetrized stationary-weighted Laplacian `(Ξ L + Lᵀ Ξ) / 2` where
`Ξ = Matrix.diagonal (stationaryWeights A)` and `L = A.outLaplacian`. -/
noncomputable def symmWeightedLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) •
    (Matrix.diagonal (stationaryWeights A) * A.outLaplacian +
      A.outLaplacianᵀ * Matrix.diagonal (stationaryWeights A))

/-- Definitional expansion of `symmWeightedLaplacian`. -/
theorem symmWeightedLaplacian_def (A : Matrix V V ℝ) :
    symmWeightedLaplacian A =
      (1 / 2 : ℝ) •
        (Matrix.diagonal (stationaryWeights A) * A.outLaplacian +
          A.outLaplacianᵀ * Matrix.diagonal (stationaryWeights A)) := by rfl

/-- Entrywise expression of `symmWeightedLaplacian A` in terms of `A.outLaplacian`. -/
theorem symmWeightedLaplacian_apply_outLaplacian (A : Matrix V V ℝ) (i j : V) :
    symmWeightedLaplacian A i j =
      (1 / 2 : ℝ) *
        (stationaryWeights A i * A.outLaplacian i j +
          stationaryWeights A j * A.outLaplacian j i) := by
  rw [symmWeightedLaplacian_def, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.transpose_apply, smul_eq_mul]
  ring

@[simp, grind =]
theorem symmWeightedLaplacian_apply (A : Matrix V V ℝ) (i j : V) :
    symmWeightedLaplacian A i j =
      (if i = j then stationaryWeights A i * A.outWeight i else 0) -
        (2 : ℝ)⁻¹ * (stationaryWeights A i * A i j + stationaryWeights A j * A j i) := by
  rw [symmWeightedLaplacian_apply_outLaplacian, Matrix.outLaplacian_apply,
    Matrix.outLaplacian_apply]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij, Ne.symm hij]; ring

/-- Off-diagonal entry formula for `symmWeightedLaplacian A`. -/
theorem symmWeightedLaplacian_apply_of_ne (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    symmWeightedLaplacian A i j =
      -(2 : ℝ)⁻¹ * (stationaryWeights A i * A i j + stationaryWeights A j * A j i) := by
  simp [hij]

/-- `symmWeightedLaplacian A` is symmetric for every square matrix `A`. -/
theorem symmWeightedLaplacian_isSymm (A : Matrix V V ℝ) :
    (symmWeightedLaplacian A).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, symmWeightedLaplacian_apply_outLaplacian,
    symmWeightedLaplacian_apply_outLaplacian]
  ring

/-- Every row sum of `symmWeightedLaplacian A` vanishes for a strongly connected nonnegative
weight matrix `A`. -/
theorem symmWeightedLaplacian_rowSum_zero {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (i : V) :
    ∑ j, symmWeightedLaplacian A i j = 0 := by
  have hrowL : ∑ j, A.outLaplacian i j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (A.outLaplacian_mulVec_const 1) i
  have hcolL : ∑ j, stationaryWeights A j * A.outLaplacian j i = 0 := by
    simpa [Matrix.vecMul, dotProduct] using
      congrFun (stationaryWeights_vecMul_outLaplacian hA hconn) i
  simp_rw [symmWeightedLaplacian_apply_outLaplacian, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, hrowL, hcolL, mul_zero, add_zero, mul_zero]

/-- Off-diagonal entries of `symmWeightedLaplacian A` are nonpositive for any strongly connected
nonnegative weight matrix `A`. -/
theorem symmWeightedLaplacian_offDiag_nonpos {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {i j : V} (hij : i ≠ j) :
    symmWeightedLaplacian A i j ≤ 0 := by
  have hξ := stationaryWeights_pos hA hconn
  rw [symmWeightedLaplacian_apply_of_ne A hij]
  have hnn : 0 ≤ stationaryWeights A i * A i j + stationaryWeights A j * A j i :=
    add_nonneg (mul_nonneg (hξ i).le (hA i j)) (mul_nonneg (hξ j).le (hA j i))
  linarith

/-- If `0 < A i j` for `i ≠ j`, then `symmWeightedLaplacian A i j < 0` for any strongly connected
nonnegative weight matrix `A`. -/
theorem symmWeightedLaplacian_offDiag_neg_of_pos {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {i j : V} (hij : i ≠ j)
    (hpos : 0 < A i j) :
    symmWeightedLaplacian A i j < 0 := by
  have hξ := stationaryWeights_pos hA hconn
  rw [symmWeightedLaplacian_apply_of_ne A hij]
  have hp : 0 < stationaryWeights A i * A i j + stationaryWeights A j * A j i :=
    add_pos_of_pos_of_nonneg (mul_pos (hξ i) hpos) (mul_nonneg (hξ j).le (hA j i))
  linarith

/-- Quadratic pairing identity `(Ξ y) ⬝ᵥ (L *ᵥ y) = y ⬝ᵥ (B *ᵥ y)` relating the asymmetric
stationary-weighted Laplacian pairing to `symmWeightedLaplacian A`. -/
theorem dotProduct_symmWeightedLaplacian_eq_dotProduct_diag_outLaplacian
    (A : Matrix V V ℝ) (y : V → ℝ) :
    (fun i ↦ stationaryWeights A i * y i) ⬝ᵥ (A.outLaplacian *ᵥ y) =
      y ⬝ᵥ (symmWeightedLaplacian A *ᵥ y) := by
  let Ξ : Matrix V V ℝ := Matrix.diagonal (stationaryWeights A)
  have hdiag : (fun i ↦ stationaryWeights A i * y i) = Ξ *ᵥ y := by
    ext i; simp [Ξ, Matrix.mulVec_diagonal]
  have h1 : y ⬝ᵥ ((Ξ * A.outLaplacian) *ᵥ y) = (Ξ *ᵥ y) ⬝ᵥ (A.outLaplacian *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.diagonal_transpose]
  have h2 : y ⬝ᵥ ((A.outLaplacianᵀ * Ξ) *ᵥ y) = (Ξ *ᵥ y) ⬝ᵥ (A.outLaplacian *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hdiag, symmWeightedLaplacian_def, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec,
    dotProduct_add]
  change (Ξ *ᵥ y) ⬝ᵥ (A.outLaplacian *ᵥ y) =
    (1 / 2 : ℝ) * (y ⬝ᵥ ((Ξ * A.outLaplacian) *ᵥ y) + y ⬝ᵥ ((A.outLaplacianᵀ * Ξ) *ᵥ y))
  rw [h1, h2]; ring

private lemma diagStationary_mul_properties {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    let W : Matrix V V ℝ := Matrix.diagonal (stationaryWeights A) * A
    (∀ i j, 0 ≤ W i j) ∧ W.IsWeightBalanced ∧ W.IsStronglyConnected ∧
      W.symOutLaplacian = symmWeightedLaplacian A := by
  intro W
  have hξ := stationaryWeights_pos hA hconn
  have hW_apply : ∀ i j, W i j = stationaryWeights A i * A i j := fun i j ↦
    Matrix.diagonal_mul (stationaryWeights A) A i j
  have hW_out : ∀ i, W.outWeight i = stationaryWeights A i * A.outWeight i := fun i ↦ by
    simp only [Matrix.outWeight_def, hW_apply, ← Finset.mul_sum]
  have hW_bal : W.IsWeightBalanced := fun j ↦ by
    have hker := congrFun (stationaryWeights_vecMul_outLaplacian hA hconn) j
    simp only [Matrix.vecMul, dotProduct, Matrix.outLaplacian_apply, mul_sub, mul_ite, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      at hker
    rw [hW_out, Matrix.inWeight_def]; simp_rw [hW_apply]; linarith
  have hW_conn : W.IsStronglyConnected := by
    have hadj : W.supportDigraph = A.supportDigraph := by
      ext i j; simp only [Matrix.supportDigraph_adj, hW_apply]
      exact ⟨fun h ↦ pos_of_mul_pos_right h (hξ i).le, mul_pos (hξ i)⟩
    rwa [Matrix.isStronglyConnected_iff, hadj, ← Matrix.isStronglyConnected_iff]
  have hW_lap : W.outLaplacian = Matrix.diagonal (stationaryWeights A) * A.outLaplacian := by
    ext i j
    rw [Matrix.outLaplacian_apply, Matrix.diagonal_mul, Matrix.outLaplacian_apply, hW_out, hW_apply]
    by_cases hij : i = j <;> simp [hij, mul_sub]
  exact ⟨fun i j ↦ by rw [hW_apply]; exact mul_nonneg (hξ i).le (hA i j), hW_bal, hW_conn, by
    rw [Matrix.symOutLaplacian_def, hW_lap, Matrix.transpose_mul, Matrix.diagonal_transpose,
      symmWeightedLaplacian_def, one_div]⟩

/-- Weighted Dirichlet quadratic identity for `symmWeightedLaplacian A` without any vertex
ordering. -/
theorem dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (y : V → ℝ) :
    y ⬝ᵥ (symmWeightedLaplacian A *ᵥ y) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, stationaryWeights A i * A i j * (y i - y j) ^ 2 := by
  obtain ⟨_, hW_bal, _, hW_sym⟩ := diagStationary_mul_properties hA hconn
  rw [← hW_sym, Matrix.dotProduct_symOutLaplacian_mulVec_eq_dirichlet hW_bal, one_div]
  simp only [Matrix.diagonal_mul]

private lemma dotProduct_symmWeightedLaplacian_sub_const {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (y : V → ℝ) (d : ℝ) :
    (fun i ↦ y i - d) ⬝ᵥ (symmWeightedLaplacian A *ᵥ (fun i ↦ y i - d)) =
      y ⬝ᵥ (symmWeightedLaplacian A *ᵥ y) := by
  rw [dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet hA hconn,
    dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet hA hconn]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `symmWeightedLaplacian A` for any strongly connected nonnegative
weight matrix `A`. -/
theorem dotProduct_symmWeightedLaplacian_nonneg {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (y : V → ℝ) :
    0 ≤ y ⬝ᵥ (symmWeightedLaplacian A *ᵥ y) := by
  have hξ := stationaryWeights_pos hA hconn
  rw [dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet hA hconn]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hξ i).le (hA i j)) (sq_nonneg _))

/-- The quadratic form of `symmWeightedLaplacian A` vanishes at `y` if and only if `y` lies in
`agreementSet V`. -/
theorem dotProduct_symmWeightedLaplacian_eq_zero_iff {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {y : V → ℝ} :
    y ⬝ᵥ (symmWeightedLaplacian A *ᵥ y) = 0 ↔ y ∈ agreementSet V := by
  obtain ⟨hW_nn, hW_bal, hW_conn, hW_sym⟩ := diagStationary_mul_properties hA hconn
  rw [← hW_sym, Matrix.dotProduct_symOutLaplacian_mulVec,
    Matrix.dotProduct_outLaplacian_mulVec_eq_zero_iff_forall_eq hW_nn hW_bal hW_conn,
    mem_agreementSet_iff]

end SymmWeightedLaplacian

section SymmWeightedLaplacianLinearOrder

variable {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]

/-- Ordered sum-of-squares energy formula for `symmWeightedLaplacian A` over pairs `j < i`. -/
theorem dotProduct_symmWeightedLaplacian_eq_neg_sum_gt {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (y : V → ℝ) :
    y ⬝ᵥ (symmWeightedLaplacian A *ᵥ y) =
      -∑ i, ∑ j ∈ Finset.univ.filter (· < i),
        symmWeightedLaplacian A i j * (y i - y j) ^ 2 :=
  dotProduct_mulVec_eq_neg_sum_gt_of_isSymm_of_rowSum_zero
    (symmWeightedLaplacian_isSymm A) (symmWeightedLaplacian_rowSum_zero hA hconn) y

end SymmWeightedLaplacianLinearOrder

section SpectralGap

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

omit [Nontrivial V] [DecidableEq V] in
private lemma inv_sqrt_smul_mem_unitWeightedSphere (ξ : V → ℝ) {v : V → ℝ}
    (hm : ∑ i, ξ i * v i = 0) (hp : 0 < ∑ i, ξ i * v i ^ 2) :
    let s : ℝ := (Real.sqrt (∑ i, ξ i * v i ^ 2))⁻¹
    (∑ i, ξ i * (s • v) i = 0) ∧ ∑ i, ξ i * (s • v) i ^ 2 = 1 := by
  intro s
  have hs_sq : s ^ 2 * (∑ i, ξ i * v i ^ 2) = 1 := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i, ξ i * (s * v i) = s * ∑ i, ξ i * v i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hm, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [show ∑ i, ξ i * (s ^ 2 * v i ^ 2) = s ^ 2 * ∑ i, ξ i * v i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hs_sq]

/-- **Weighted Rayleigh spectral gap**: on a nontrivial finite strongly connected digraph `A`,
there exists `lam > 0` such that every zero-stationary-mean vector `u` (`∑ i, ξ i * u i = 0`)
satisfies `lam * (∑ i, ξ i * u i ^ 2) ≤ u ⬝ᵥ symmWeightedLaplacian A *ᵥ u`. -/
theorem exists_pos_spectralGap_symmWeightedLaplacian {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    ∃ lam > 0, ∀ u : V → ℝ, ∑ i, stationaryWeights A i * u i = 0 →
      lam * (∑ i, stationaryWeights A i * u i ^ 2) ≤ u ⬝ᵥ symmWeightedLaplacian A *ᵥ u := by
  let ξ := stationaryWeights A
  have hξ_pos : ∀ i, 0 < ξ i := stationaryWeights_pos hA hconn
  have hξ_sum : ∑ i, ξ i = 1 := sum_stationaryWeights_eq_one hA hconn
  let S : Set (V → ℝ) := {u | (∑ i, ξ i * u i = 0) ∧ ∑ i, ξ i * u i ^ 2 = 1}
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne V
  have hS_ne : S.Nonempty := by
    let v : V → ℝ := fun i ↦ if i = i₀ then ξ i₁ else if i = i₁ then -ξ i₀ else 0
    have hv_mean : ∑ i, ξ i * v i = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset V)) (fun i _ hi ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [v, hi.1, hi.2]),
        Finset.sum_pair hne]
      simp [v, Ne.symm hne]; ring
    have hv_pos : 0 < ∑ i, ξ i * v i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hξ_pos i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, by
          simp only [v, ↓reduceIte]; exact mul_pos (hξ_pos i₀) (sq_pos_of_pos (hξ_pos i₁))⟩
    exact ⟨_, inv_sqrt_smul_mem_unitWeightedSphere ξ hv_mean hv_pos⟩
  have hS_comp : IsCompact S := by
    let r : V → ℝ := fun i ↦ Real.sqrt (1 / ξ i)
    have hbox : IsCompact (Set.pi Set.univ fun i ↦ Set.Icc (-r i) (r i)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : S ⊆ Set.pi Set.univ fun i ↦ Set.Icc (-r i) (r i) := fun u hu i _ ↦ by
      have hle : ξ i * u i ^ 2 ≤ 1 := hu.2 ▸ Finset.single_le_sum
        (f := fun j ↦ ξ j * u j ^ 2) (fun j _ ↦ mul_nonneg (hξ_pos j).le (sq_nonneg _))
        (Finset.mem_univ i)
      have hsq : u i ^ 2 ≤ 1 / ξ i := (le_div_iff₀ (hξ_pos i)).mpr (by linarith)
      exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
    have hclosed : IsClosed S :=
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))
        continuous_const).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((continuous_apply i).pow 2)) continuous_const)
    exact hbox.of_isClosed_subset hclosed hsub
  let Q : (V → ℝ) → ℝ := fun u ↦ u ⬝ᵥ symmWeightedLaplacian A *ᵥ u
  have hQ_cont : Continuous Q :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
  obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hQ_cont.continuousOn
  have hQu₀_pos : 0 < Q u₀ := by
    refine lt_of_le_of_ne (dotProduct_symmWeightedLaplacian_nonneg hA hconn u₀) fun h0 ↦ ?_
    obtain ⟨c, hc⟩ := mem_agreementSet_iff_exists_const.mp
      ((dotProduct_symmWeightedLaplacian_eq_zero_iff hA hconn).mp h0.symm)
    have hc0 : c = 0 := by
      have hm := hu₀S.1; rw [hc, ← Finset.sum_mul, hξ_sum, one_mul] at hm; exact hm
    have hn1 := hu₀S.2; simp [hc, hc0] at hn1
  refine ⟨Q u₀, hQu₀_pos, fun u hu_mean ↦ ?_⟩
  let N : ℝ := ∑ i, ξ i * u i ^ 2
  have hN_nn : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hξ_pos i).le (sq_nonneg (u i))
  rcases hN_nn.eq_or_lt with hN0 | hN_pos
  · change Q u₀ * N ≤ Q u
    rw [← hN0, mul_zero]; exact dotProduct_symmWeightedLaplacian_nonneg hA hconn u
  · let s : ℝ := (Real.sqrt N)⁻¹
    have hmin : Q u₀ ≤ Q (s • u) :=
      hu₀_min (inv_sqrt_smul_mem_unitWeightedSphere ξ hu_mean hN_pos)
    have hQ_scale : Q (s • u) = N⁻¹ * Q u := by
      dsimp [Q, s]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hN_pos.le]
    rw [hQ_scale] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin hN_pos.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hN_pos.ne'] at hmul

end SpectralGap

/-! ### 3. Global nonlinear consensus under strictly increasing protocols -/

section NonlinearConsensus

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Dissipation identity along the nonlinear protocol relating the stationary-weighted Lyapunov
pairing to `-((h ∘ y) ⬝ᵥ symmWeightedLaplacian A *ᵥ (h ∘ y))`. -/
theorem sum_stationaryWeights_mul_sub_protocol_eq_neg_quadForm {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) (h : ℝ → ℝ) (c : ℝ)
    (y : V → ℝ) :
    (∑ i, stationaryWeights A i * (h (y i) - h c) * (-(A.outLaplacian *ᵥ (h ∘ y))) i) =
      -((h ∘ y) ⬝ᵥ (symmWeightedLaplacian A *ᵥ (h ∘ y))) := by
  have hshift : ∑ i, stationaryWeights A i * (A.outLaplacian *ᵥ (h ∘ y)) i = 0 := by
    change stationaryWeights A ⬝ᵥ (A.outLaplacian *ᵥ (h ∘ y)) = 0
    rw [Matrix.dotProduct_mulVec, stationaryWeights_vecMul_outLaplacian hA hconn,
      zero_dotProduct]
  have hexp :
      (∑ i, stationaryWeights A i * (h (y i) - h c) * (-(A.outLaplacian *ᵥ (h ∘ y))) i) =
        -((fun i ↦ stationaryWeights A i * (h ∘ y) i) ⬝ᵥ (A.outLaplacian *ᵥ (h ∘ y))) +
          h c * ∑ i, stationaryWeights A i * (A.outLaplacian *ᵥ (h ∘ y)) i := by
    simp only [Pi.neg_apply, dotProduct, Function.comp_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hshift, mul_zero, add_zero,
    dotProduct_symmWeightedLaplacian_eq_dotProduct_diag_outLaplacian]

omit [Nonempty V] in
private lemma norm_protocol_le_of_monotone (A : Matrix V V ℝ) {h : ℝ → ℝ} (hh : Monotone h)
    (R : ℝ) :
    ∃ M ≥ 0, ∀ y : V → ℝ, ‖y‖ ≤ R → ‖-(A.outLaplacian *ᵥ (h ∘ y))‖ ≤ M := by
  let B_h : ℝ := max |h (-R)| |h R|
  let B_L : ℝ := ∑ i : V, ∑ j : V, |A.outLaplacian i j|
  have hBh_nn : 0 ≤ B_h := le_trans (abs_nonneg _) (le_max_left _ _)
  have hBL_nn : 0 ≤ B_L := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨B_L * B_h, mul_nonneg hBL_nn hBh_nn, fun y hy ↦ ?_⟩
  rw [norm_neg]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hBL_nn hBh_nn)).mpr fun i ↦ ?_
  have hy_comp : ∀ j : V, |h (y j)| ≤ B_h := fun j ↦ by
    have hj := abs_le.mp ((norm_le_pi_norm y j).trans hy)
    exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le _).trans (hh hj.1)),
      (hh hj.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j, A.outLaplacian i j * (h ∘ y) j|
      ≤ ∑ j, |A.outLaplacian i j| * |h (y j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ (∑ j, |A.outLaplacian i j|) * B_h :=
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_comp j) (abs_nonneg _)).trans_eq
          (Finset.sum_mul _ _ _).symm
    _ ≤ B_L * B_h := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun k ↦ ∑ j, |A.outLaplacian k j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) hBh_nn

private lemma trajectory_weightedPotential_ac_and_ae_deriv {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {h : ℝ → ℝ} (hh : Monotone h)
    {x : ℝ → V → ℝ}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) (Set.Ici 0) t)
    (c : ℝ) :
    (∀ a b, 0 ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval
        (fun t ↦ weightedPotential (stationaryWeights A) h c (x t)) a b) ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0),
      deriv (fun s ↦ weightedPotential (stationaryWeights A) h c (x s)) t =
        -((h ∘ x t) ⬝ᵥ (symmWeightedLaplacian A *ᵥ (h ∘ x t)))) := by
  have hx_Icc : ∀ {a b : ℝ}, 0 ≤ a → ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) (Set.Icc a b) t :=
    fun ha t ht ↦ (hx t (ha.trans ht.1)).mono fun _ hs ↦ ha.trans hs.1
  have hac : ∀ a b, 0 ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval
        (fun t ↦ weightedPotential (stationaryWeights A) h c (x t)) a b := by
    intro a b ha hab
    have hcont : ContinuousOn x (Set.Icc a b) := fun t ht ↦ (hx_Icc ha t ht).continuousWithinAt
    obtain ⟨R₀, hR₀⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
    obtain ⟨M, _, hM⟩ := norm_protocol_le_of_monotone A hh R₀
    refine absolutelyContinuousOnInterval_weightedPotential_comp hh hab (hx_Icc ha)
      ⟨M, fun t ht ↦ hM (x t) ?_⟩
    have hmem : x t ∈ Metric.closedBall (0 : V → ℝ) R₀ := hR₀ (mem_image_of_mem x ht)
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hae_n : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (n : ℝ)),
      deriv (fun s ↦ weightedPotential (stationaryWeights A) h c (x s)) t =
        -((h ∘ x t) ⬝ᵥ (symmWeightedLaplacian A *ᵥ (h ∘ x t))) := fun n ↦ by
    filter_upwards [ae_deriv_weightedPotential_comp (ξ := stationaryWeights A) (c := c) hh
      (hx_Icc (a := 0) (b := (n : ℝ)) le_rfl)] with t ht
    rwa [sum_stationaryWeights_mul_sub_protocol_eq_neg_quadForm hA hconn h c (x t)] at ht
  refine ⟨hac, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Icc).mp (hae_n n)]
    with t ht ht0
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact ht n ⟨ht0, hn⟩

private lemma strictMono_sq_sub_ge_of_ne {h : ℝ → ℝ} (hh : StrictMono h) {a b : ℝ} (hab : a ≠ b) :
    ∃ δ > 0, ∃ η > 0, ∀ a' b', |a' - a| ≤ δ → |b' - b| ≤ δ → η ^ 2 ≤ (h a' - h b') ^ 2 := by
  wlog hlt : a < b generalizing a b
  · obtain ⟨δ, hδ, η, hη, hsep⟩ := this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    exact ⟨δ, hδ, η, hη, fun a' b' ha' hb' ↦ by simpa [sub_sq_comm] using hsep b' a' hb' ha'⟩
  let δ : ℝ := (b - a) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hm : a + δ < b - δ := by dsimp [δ]; linarith
  let η : ℝ := h (b - δ) - h (a + δ)
  refine ⟨δ, hδ, η, sub_pos.mpr (hh hm), fun a' b' ha' hb' ↦ ?_⟩
  have h1 : h a' ≤ h (a + δ) := hh.monotone (by linarith [(abs_le.mp ha').2])
  have h2 : h (b - δ) ≤ h b' := hh.monotone (by linarith [(abs_le.mp hb').1])
  have hdiff : 0 < η ∧ η ≤ h b' - h a' := ⟨sub_pos.mpr (hh hm), by dsimp [η]; linarith⟩
  have hsq : η ^ 2 ≤ (h b' - h a') ^ 2 := by nlinarith
  simpa [sub_sq_comm] using hsq

private lemma exists_pos_dissipation_ball_of_notMem_agreementSet {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {h : ℝ → ℝ} (hh : StrictMono h)
    {z : V → ℝ} (hz : z ∉ agreementSet V) :
    ∃ δ > 0, ∃ μ > 0, ∀ y : V → ℝ, ‖y - z‖ ≤ δ →
      μ ≤ (h ∘ y) ⬝ᵥ (symmWeightedLaplacian A *ᵥ (h ∘ y)) := by
  have hξ_pos := stationaryWeights_pos hA hconn
  have hex_arc : ∃ u v : V, 0 < A u v ∧ z u ≠ z v := by
    by_contra hno; push Not at hno; apply hz
    rw [mem_agreementSet_iff, ← Matrix.sum_mul_norm_sub_sq_eq_zero_iff (fun i j ↦ hA i j) hconn z]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rcases (hA i j).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [hno i j hpos, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  obtain ⟨u, v, huv_pos, hzuv_ne⟩ := hex_arc
  obtain ⟨δ, hδ_pos, η, hη_pos, hsep⟩ := strictMono_sq_sub_ge_of_ne hh hzuv_ne
  let μ : ℝ := (1 / 2 : ℝ) * stationaryWeights A u * A u v * η ^ 2
  have hμ_pos : 0 < μ := mul_pos (mul_pos (mul_pos (by positivity) (hξ_pos u)) huv_pos)
    (sq_pos_of_pos hη_pos)
  refine ⟨δ, hδ_pos, μ, hμ_pos, fun y hy ↦ ?_⟩
  have hsq := hsep (y u) (y v) ((norm_le_pi_norm (y - z) u).trans hy)
    ((norm_le_pi_norm (y - z) v).trans hy)
  rw [dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet hA hconn]
  have hsingle_v := Finset.single_le_sum
    (f := fun j ↦ stationaryWeights A u * A u j * (h (y u) - h (y j)) ^ 2)
    (fun j _ ↦ mul_nonneg (mul_nonneg (hξ_pos u).le (hA u j)) (sq_nonneg _)) (Finset.mem_univ v)
  have hsingle_u := Finset.single_le_sum
    (f := fun i ↦ ∑ j, stationaryWeights A i * A i j * (h (y i) - h (y j)) ^ 2)
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hξ_pos i).le (hA i j)) (sq_nonneg _)) (Finset.mem_univ u)
  have hmul : stationaryWeights A u * A u v * η ^ 2 ≤
      stationaryWeights A u * A u v * (h (y u) - h (y v)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg (hξ_pos u).le huv_pos.le)
  dsimp [μ, Function.comp_apply] at *; linarith

/-- **Unconditional trajectory consensus for strictly increasing protocols**: for any strongly
connected nonnegative weight matrix `A`, any strictly increasing function `h : ℝ → ℝ` (with no
continuity assumption and no `h 0 = 0` requirement), and any forward solution `x : ℝ → V → ℝ` of
`x' = -(A.outLaplacian *ᵥ (h ∘ x))` on `[0, ∞)`, every agent state `x t i` converges to
`weightedDecision A (x 0)` as `t → ∞`. -/
theorem reachesConsensus_of_strictMono {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {h : ℝ → ℝ} (hh : StrictMono h)
    {x : ℝ → V → ℝ}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) (Set.Ici 0) t) :
    ReachesConsensus x (weightedDecision A (x 0)) := by
  have hξ_pos := stationaryWeights_pos hA hconn
  let c : ℝ := weightedDecision A (x 0)
  let W : ℝ → ℝ := fun t ↦ weightedPotential (stationaryWeights A) h c (x t)
  obtain ⟨hW_ac, hW_ae⟩ := trajectory_weightedPotential_ac_and_ae_deriv hA hconn hh.monotone hx c
  have hW_nn : ∀ t ≥ (0 : ℝ), 0 ≤ W t := fun t _ ↦
    weightedPotential_nonneg (fun i ↦ (hξ_pos i).le) hh.monotone c (x t)
  have hW_anti : AntitoneOn W (Set.Ici 0) :=
    ODE.antitoneOn_of_ae_deriv_le_neg_mul_rpow hW_ac hW_nn le_rfl (q := 1) <| by
      filter_upwards [hW_ae] with t ht
      rw [ht]; simp only [neg_zero, zero_mul, neg_nonpos]
      exact dotProduct_symmWeightedLaplacian_nonneg hA hconn (h ∘ x t)
  let K : Set (V → ℝ) := {y | weightedPotential (stationaryWeights A) h c y ≤ W 0}
  have hK_comp : IsCompact K := isCompact_sublevel_weightedPotential hξ_pos hh c (W 0)
  have hx_K : ∀ t ≥ (0 : ℝ), x t ∈ K := fun t ht ↦ hW_anti le_rfl ht ht
  have hbdd_x : Bornology.IsBounded (x '' Set.Ici 0) :=
    hK_comp.isBounded.subset (by rintro _ ⟨t, ht, rfl⟩; exact hx_K t ht)
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall 0
  obtain ⟨M_v, hMv_nn, hMv⟩ := norm_protocol_le_of_monotone A hh.monotone R₀
  let L : ℝ := M_v + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hx_lip : ∀ {s r : ℝ}, 0 ≤ s → 0 ≤ r → ‖x s - x r‖ ≤ L * |s - r| := by
    let Lnn : ℝ≥0 := ⟨L, hL_pos.le⟩
    have hlip : LipschitzOnWith Lnn x (Set.Ici 0) :=
      (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hx fun t ht ↦ by
        have hmem : x t ∈ Metric.closedBall (0 : V → ℝ) R₀ := hR₀ (hx_K t ht)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact Subtype.mk_le_mk.mpr ((hMv (x t) hmem).trans (by dsimp [L]; linarith))
    intro s r hs hr
    have hd := hlip.dist_le_mul s hs r hr
    rw [dist_eq_norm, Real.dist_eq] at hd
    exact hd
  have hΩ_sub : ∀ z ∈ ODE.omegaLimitSet x, z = fun _ ↦ c := by
    intro z hzΩ; by_contra hzne
    obtain ⟨tseq, htseq_nn, htseq_top, htseq_lim⟩ :=
      (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hzΩ
    have hz_dec : weightedDecision A z = c := by
      have hcont : Continuous (weightedDecision A) :=
        (funext (weightedDecisionCLM_apply A)) ▸ (weightedDecisionCLM A).continuous
      have hlim : Tendsto (fun k ↦ weightedDecision A (x (tseq k))) atTop
          (𝓝 (weightedDecision A z)) := (hcont.tendsto z).comp htseq_lim
      have heq : (fun k ↦ weightedDecision A (x (tseq k))) = fun _ ↦ c :=
        funext fun k ↦ weightedDecision_invariant hA hconn hx (tseq k) (htseq_nn k)
      rw [heq] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hz_not_ag : z ∉ agreementSet V := fun hag ↦ by
      obtain ⟨β, rfl⟩ := mem_agreementSet_iff_exists_const.mp hag
      rw [weightedDecision_const hA hconn β] at hz_dec; exact hzne (by simp [hz_dec])
    obtain ⟨δ, hδ_pos, μ, hμ_pos, hdiss_lb⟩ :=
      exists_pos_dissipation_ball_of_notMem_agreementSet hA hconn hh hz_not_ag
    let w : ℝ := δ / (2 * L)
    have hw_pos : 0 < w := div_pos hδ_pos (by positivity)
    have hex_visit : ∀ T : ℝ, ∃ s : ℝ, max 0 T ≤ s ∧ ‖x s - z‖ ≤ δ / 2 := fun T ↦ by
      obtain ⟨k, hk1, hk2⟩ := ((htseq_top.eventually (eventually_ge_atTop (max 0 T))).and
        (Metric.tendsto_nhds.mp htseq_lim (δ / 2) (half_pos hδ_pos))).exists
      exact ⟨tseq k, hk1, dist_eq_norm (x (tseq k)) z ▸ hk2.le⟩
    choose next hnext_ge hnext_ball using hex_visit
    let τ : ℕ → ℝ := Nat.rec (next 0) (fun _ prev ↦ next (prev + w))
    have hτ_nn : ∀ k, 0 ≤ τ k := fun k ↦ by cases k <;> exact (le_max_left _ _).trans (hnext_ge _)
    have hτ_step : ∀ k, τ k + w ≤ τ (k + 1) := fun k ↦
      (le_max_right 0 (τ k + w)).trans (hnext_ge (τ k + w))
    have hτ_ball : ∀ k, ‖x (τ k) - z‖ ≤ δ / 2 := fun k ↦ by cases k <;> exact hnext_ball _
    have hdrop : ∀ k, W (τ (k + 1)) ≤ W (τ k) - μ * w := fun k ↦ by
      have hab : τ k ≤ τ k + w := by linarith
      have hsub_Ici : Set.Icc (τ k) (τ k + w) ⊆ Set.Ici 0 := fun s hs ↦ (hτ_nn k).trans hs.1
      have hae_seg : ∀ᵐ s ∂volume.restrict (Set.Icc (τ k) (τ k + w)), deriv W s ≤ -μ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ici hW_ae,
          ae_restrict_mem measurableSet_Icc] with s hs hsmem
        have hxs_ball : ‖x s - z‖ ≤ δ := by
          have h1 := hx_lip (hsub_Ici hsmem) (hτ_nn k)
          have h2 : |s - τ k| ≤ w := by
            rw [abs_of_nonneg (sub_nonneg.mpr hsmem.1)]; linarith [hsmem.2]
          have h3 : L * w = δ / 2 := by dsimp [w]; field_simp
          calc ‖x s - z‖ = ‖(x s - x (τ k)) + (x (τ k) - z)‖ := by congr 1; abel
            _ ≤ ‖x s - x (τ k)‖ + ‖x (τ k) - z‖ := norm_add_le _ _
            _ ≤ L * w + δ / 2 :=
                add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hL_pos.le)) (hτ_ball k)
            _ = δ := by rw [h3]; ring
        rw [hs]; linarith [hdiss_lb (x s) hxs_ball]
      have hWac_k := hW_ac (τ k) (τ k + w) (hτ_nn k) hab
      have hint := intervalIntegral.integral_mono_ae_restrict hab
        hWac_k.intervalIntegrable_deriv intervalIntegrable_const hae_seg
      rw [hWac_k.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul,
        add_sub_cancel_left] at hint
      have hanti_step : W (τ (k + 1)) ≤ W (τ k + w) :=
        hW_anti (add_nonneg (hτ_nn k) hw_pos.le) (hτ_nn (k + 1)) (hτ_step k)
      dsimp only [W] at hanti_step ⊢
      linarith
    have hind : ∀ n : ℕ, W (τ n) ≤ W 0 - (n : ℝ) * (μ * w) := fun n ↦ by
      induction n with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        exact hW_anti le_rfl (hτ_nn 0) (hτ_nn 0)
      | succ n ih => push_cast; linarith [hdrop n]
    obtain ⟨N, hN⟩ := exists_nat_gt (W 0 / (μ * w))
    linarith [hind N, hW_nn (τ N) (hτ_nn N), (div_lt_iff₀ (mul_pos hμ_pos hw_pos)).mp hN]
  have hΩ_eq : ODE.omegaLimitSet x = {fun _ ↦ c} := by
    obtain ⟨z₀, hz₀⟩ := ODE.nonempty_omegaLimitSet_of_isBounded hbdd_x
    ext z; simp only [Set.mem_singleton_iff]
    exact ⟨hΩ_sub z, fun hz ↦ hz ▸ (hΩ_sub z₀ hz₀ ▸ hz₀)⟩
  have hdist0 : Tendsto (fun t ↦ dist (x t) (fun _ ↦ c)) atTop (𝓝 0) := by
    simpa only [hΩ_eq, Metric.infDist_singleton] using
      ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd_x
  exact tendsto_pi_nhds.mp (tendsto_iff_dist_tendsto_zero.mpr hdist0)

/-- **Global existence and consensus for continuous strictly increasing protocols**: for any
strongly connected nonnegative weight matrix `A`, any continuous strictly increasing protocol
`h : ℝ → ℝ`, and any initial state `x₀ : V → ℝ`, there exists a global forward solution
`x : ℝ → V → ℝ` on `[0, ∞)` starting at `x₀` that reaches consensus at `weightedDecision A x₀`. -/
theorem exists_globalSolution_and_reachesConsensus {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {h : ℝ → ℝ} (hh : StrictMono h)
    (hc : Continuous h) (x₀ : V → ℝ) :
    ∃ x : ℝ → V → ℝ,
      x 0 = x₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) (Set.Ici 0) t ∧
        (0 < t → HasDerivAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) t)) ∧
      ReachesConsensus x (weightedDecision A x₀) := by
  have hξ_pos := stationaryWeights_pos hA hconn
  let c : ℝ := weightedDecision A x₀
  let v : (V → ℝ) → (V → ℝ) := fun y ↦ -(A.outLaplacian *ᵥ (h ∘ y))
  have hv_cont : Continuous v := Continuous.neg <|
    continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (hc.comp (continuous_apply j))
  let W : (V → ℝ) → ℝ := weightedPotential (stationaryWeights A) h c
  let W' : (V → ℝ) → (V → ℝ) →L[ℝ] ℝ := fun y ↦
    ∑ i : V, (stationaryWeights A i * (h (y i) - h c)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
  have hW_fderiv : ∀ y, HasFDerivAt W (W' y) y :=
    hasFDerivAt_weightedPotential hc (stationaryWeights A) c
  have hWv : ∀ y, W' y (v y) ≤ 0 := fun y ↦ by
    have heval : W' y (v y) = ∑ i, stationaryWeights A i * (h (y i) - h c) * (v y i) := by
      simp [W', sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]
    dsimp only [v] at heval ⊢
    rw [heval, sum_stationaryWeights_mul_sub_protocol_eq_neg_quadForm hA hconn h c y, neg_nonpos]
    exact dotProduct_symmWeightedLaplacian_nonneg hA hconn (h ∘ y)
  let φ := weightedDecisionCLM A
  have hφv : ∀ y, φ (v y) = 0 := fun y ↦
    weightedDecisionCLM_neg_outLaplacian_mulVec hA hconn (h ∘ y)
  have hK : IsCompact {y : V → ℝ | φ y = φ x₀ ∧ W y ≤ W x₀} :=
    (isCompact_sublevel_weightedPotential hξ_pos hh c (W x₀)).of_isClosed_subset
      ((isClosed_eq φ.continuous continuous_const).inter
        (isClosed_le (continuous_weightedPotential hh.monotone (stationaryWeights A) c)
          continuous_const))
      (fun _ hy ↦ hy.2)
  obtain ⟨x, hx0, hx⟩ :=
    ODE.exists_globalForward_of_continuous_lyapunov hv_cont hW_fderiv hWv φ hφv hK
  have hcons : ReachesConsensus x (weightedDecision A x₀) := by
    rw [← hx0]
    exact reachesConsensus_of_strictMono hA hconn hh fun t ht ↦ (hx t ht).2.2.1
  exact ⟨x, hx0, fun t ht ↦ (hx t ht).2.2, hcons⟩

end NonlinearConsensus

/-! ### 4. Exponential consensus under secant lower bounds and linear protocols -/

section ExponentialConsensus

private lemma sq_sub_ge_mul_sq_of_chord_lb {h : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hchord : ∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂)) (w₁ w₂ : ℝ) :
    α ^ 2 * (w₁ - w₂) ^ 2 ≤ (h w₁ - h w₂) ^ 2 := by
  rcases eq_or_ne w₁ w₂ with rfl | hne
  · simp
  · wlog hlt : w₂ < w₁ generalizing w₁ w₂
    · simpa [sub_sq_comm] using this w₂ w₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne)
    have hpos : 0 < w₁ - w₂ := sub_pos.mpr hlt
    have hle : α * (w₁ - w₂) ≤ h w₁ - h w₂ := (le_div_iff₀ hpos).mp (hchord w₁ w₂ hne)
    have hnn : 0 ≤ α * (w₁ - w₂) := mul_nonneg hα hpos.le
    nlinarith

private lemma strictMono_of_chord_lb {h : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hchord : ∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂)) : StrictMono h := by
  intro w₁ w₂ hlt
  have hpos : 0 < w₂ - w₁ := sub_pos.mpr hlt
  linarith [(le_div_iff₀ hpos).mp (hchord w₂ w₁ hlt.ne'), mul_pos hα hpos]

private lemma scalarPotential_le_inv_mul_sq_of_chord_lb {h : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hchord : ∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂)) (c u : ℝ) :
    scalarPotential h c u ≤ α⁻¹ * (h u - h c) ^ 2 := by
  have hh := strictMono_of_chord_lb hα hchord
  have hconv : scalarPotential h c u ≤ (h u - h c) * (u - c) := by
    linarith [scalarPotential_sub_ge_mul hh.monotone c u c, scalarPotential_self h c]
  refine hconv.trans ?_
  rcases lt_trichotomy u c with hlt | rfl | hgt
  · have hpos : 0 < c - u := sub_pos.mpr hlt
    have hle : α * (c - u) ≤ h c - h u := (le_div_iff₀ hpos).mp (hchord c u hlt.ne')
    have hhc_pos : 0 < h c - h u := lt_of_lt_of_le (mul_pos hα hpos) hle
    have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (inv_pos.mpr hα).le hhc_pos.le)
    calc (h u - h c) * (u - c) = (α * (c - u)) * (α⁻¹ * (h c - h u)) := by
          field_simp [hα.ne']; ring
      _ ≤ (h c - h u) * (α⁻¹ * (h c - h u)) := hmul
      _ = α⁻¹ * (h u - h c) ^ 2 := by ring
  · simp
  · have hpos : 0 < u - c := sub_pos.mpr hgt
    have hle : α * (u - c) ≤ h u - h c := (le_div_iff₀ hpos).mp (hchord u c hgt.ne')
    have hhu_pos : 0 < h u - h c := lt_of_lt_of_le (mul_pos hα hpos) hle
    have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (inv_pos.mpr hα).le hhu_pos.le)
    calc (h u - h c) * (u - c) = (α * (u - c)) * (α⁻¹ * (h u - h c)) := by field_simp [hα.ne']
      _ ≤ (h u - h c) * (α⁻¹ * (h u - h c)) := hmul
      _ = α⁻¹ * (h u - h c) ^ 2 := by ring

/-- Quadratic dissipation comparison under the secant condition
`∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂)` (`α ≥ 0`). -/
theorem dissipation_le_alpha_sq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {h : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hchord : ∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂)) (x : V → ℝ) :
    -((h ∘ x) ⬝ᵥ symmWeightedLaplacian A *ᵥ (h ∘ x)) ≤
      α ^ 2 * (-(x ⬝ᵥ symmWeightedLaplacian A *ᵥ x)) := by
  have hξ := stationaryWeights_pos hA hconn
  rw [dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet hA hconn (h ∘ x),
    dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet hA hconn x]
  have hsum :
      α ^ 2 * ∑ i, ∑ j, stationaryWeights A i * A i j * (x i - x j) ^ 2 ≤
        ∑ i, ∑ j, stationaryWeights A i * A i j * (h (x i) - h (x j)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq := sq_sub_ge_mul_sq_of_chord_lb hα hchord (x i) (x j)
    calc α ^ 2 * (stationaryWeights A i * A i j * (x i - x j) ^ 2) =
          stationaryWeights A i * A i j * (α ^ 2 * (x i - x j) ^ 2) := by ring
      _ ≤ stationaryWeights A i * A i j * (h (x i) - h (x j)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (hξ i).le (hA i j))
  simp only [Function.comp_apply]; linarith

/-- Ordered sum-of-squares form of `dissipation_le_alpha_sq` when `V` carries a linear
order. -/
theorem dissipation_sum_gt_le_alpha_sq {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {h : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hchord : ∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂)) (x : V → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.filter (· < i),
      symmWeightedLaplacian A i j * (h (x i) - h (x j)) ^ 2) ≤
      α ^ 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· < i),
        symmWeightedLaplacian A i j * (x i - x j) ^ 2 := by
  have hle := dissipation_le_alpha_sq hA hconn hα hchord x
  rw [dotProduct_symmWeightedLaplacian_eq_neg_sum_gt hA hconn (h ∘ x),
    dotProduct_symmWeightedLaplacian_eq_neg_sum_gt hA hconn x, neg_neg, neg_neg] at hle
  simpa only [Function.comp_apply] using hle

private lemma weighted_variance_ge_of_sign_change {V : Type*} [Fintype V] [Nonempty V]
    {ξ : V → ℝ} (hξ_pos : ∀ i, 0 < ξ i) (hξ_sum : ∑ i, ξ i = 1) {y : V → ℝ}
    (hneg : ∃ k₁, y k₁ ≤ 0) (hpos : ∃ k₂, 0 ≤ y k₂) :
    let ξ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ξ
    let ybar : ℝ := ∑ j, ξ j * y j
    (ξ_min / 2) * (∑ i, ξ i * y i ^ 2) ≤ ∑ i, ξ i * (y i - ybar) ^ 2 := by
  intro ξ_min ybar
  have hvar_eq : ∑ i, ξ i * (y i - ybar) ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ k, ξ i * ξ k * (y i - y k) ^ 2 := by
    have hlhs : ∑ i, ξ i * (y i - ybar) ^ 2 = (∑ i, ξ i * y i ^ 2) - ybar ^ 2 := by
      have hexp : ∀ i, ξ i * (y i - ybar) ^ 2 =
          ξ i * y i ^ 2 - 2 * ybar * (ξ i * y i) + ybar ^ 2 * ξ i := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hξ_sum]; dsimp [ybar]; ring
    have hrhs : ∑ i, ∑ k, ξ i * ξ k * (y i - y k) ^ 2 =
        2 * ((∑ i, ξ i * y i ^ 2) - ybar ^ 2) := by
      have hexp : ∀ i k, ξ i * ξ k * (y i - y k) ^ 2 =
          (ξ i * y i ^ 2) * ξ k - 2 * ((ξ i * y i) * (ξ k * y k)) + ξ i * (ξ k * y k ^ 2) :=
        fun _ _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hξ_sum]; dsimp [ybar]; ring
    rw [hlhs, hrhs]; ring
  rw [hvar_eq]
  obtain ⟨k₁, hk₁⟩ := hneg
  obtain ⟨k₂, hk₂⟩ := hpos
  have hinner : ∀ i : V, ξ_min * y i ^ 2 ≤ ∑ k, ξ k * (y i - y k) ^ 2 := fun i ↦ by
    rcases le_or_gt 0 (y i) with hyi | hyi
    · exact (mul_le_mul (Finset.inf'_le ξ (Finset.mem_univ k₁)) (by nlinarith)
        (sq_nonneg _) (hξ_pos k₁).le).trans
        (Finset.single_le_sum (f := fun k ↦ ξ k * (y i - y k) ^ 2)
          (fun k _ ↦ mul_nonneg (hξ_pos k).le (sq_nonneg _)) (Finset.mem_univ k₁))
    · exact (mul_le_mul (Finset.inf'_le ξ (Finset.mem_univ k₂)) (by nlinarith)
        (sq_nonneg _) (hξ_pos k₂).le).trans
        (Finset.single_le_sum (f := fun k ↦ ξ k * (y i - y k) ^ 2)
          (fun k _ ↦ mul_nonneg (hξ_pos k).le (sq_nonneg _)) (Finset.mem_univ k₂))
  calc (ξ_min / 2) * ∑ i, ξ i * y i ^ 2
      = (1 / 2 : ℝ) * ∑ i, ξ i * (ξ_min * y i ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (1 / 2 : ℝ) * ∑ i, ξ i * ∑ k, ξ k * (y i - y k) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hinner i) (hξ_pos i).le)
          (by positivity)
    _ = (1 / 2 : ℝ) * ∑ i, ∑ k, ξ i * ξ k * (y i - y k) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Unconditional exponential consensus under a secant lower bound**: for any strongly connected
nonnegative weight matrix `A`, any `h : ℝ → ℝ` satisfying `α ≤ (h w₁ - h w₂) / (w₁ - w₂)` (`α > 0`)
for all `w₁ ≠ w₂` (with no continuity assumption and no `h 0 = 0` requirement), and any forward
solution `x : ℝ → V → ℝ` of `x' = -(A.outLaplacian *ᵥ (h ∘ x))` on `[0, ∞)`, `x` reaches consensus
exponentially at `weightedDecision A (x 0)`. -/
theorem reachesConsensusExp_of_chord_lb {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {h : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hchord : ∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂)) {x : ℝ → V → ℝ}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) (Set.Ici 0) t) :
    ReachesConsensusExp x (weightedDecision A (x 0)) := by
  let ξ := stationaryWeights A
  have hξ_pos : ∀ i, 0 < ξ i := stationaryWeights_pos hA hconn
  have hξ_sum : ∑ i, ξ i = 1 := sum_stationaryWeights_eq_one hA hconn
  let c : ℝ := weightedDecision A (x 0)
  have hinv : ∀ t ≥ 0, weightedDecision A (x t) = c := weightedDecision_invariant hA hconn hx
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine ⟨0, le_rfl, 1, zero_lt_one, fun t ht i ↦ ?_⟩
    have hconst : x t = fun _ ↦ x t i := funext fun j ↦ congrArg (x t) (Subsingleton.elim j i)
    have hci : weightedDecision A (x 0) = x t i := by
      have h1 := hinv t ht
      rw [hconst, weightedDecision_const hA hconn (x t i)] at h1
      exact h1.symm
    simp [hci]
  · have hh : StrictMono h := strictMono_of_chord_lb hα hchord
    obtain ⟨lam, hlam_pos, hgap⟩ := exists_pos_spectralGap_symmWeightedLaplacian hA hconn
    let ξ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ξ
    have hξ_min_pos : 0 < ξ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hξ_pos i
    let W : ℝ → ℝ := fun t ↦ weightedPotential ξ h c (x t)
    obtain ⟨hW_ac, hW_ae⟩ := trajectory_weightedPotential_ac_and_ae_deriv hA hconn hh.monotone hx c
    let μ : ℝ := α * lam * ξ_min / 2
    have hμ_pos : 0 < μ := by dsimp [μ]; positivity
    have hW_decay_ae : ∀ᵐ t ∂volume.restrict (Set.Ici 0), deriv W t ≤ -μ * W t := by
      filter_upwards [hW_ae, ae_restrict_mem measurableSet_Ici] with t ht_deriv ht0
      have hmean_x : ∑ i, ξ i * (x t i - c) = 0 := by
        have h1 := weightedDecision_sub_const hA hconn (x t) c
        rw [hinv t ht0, sub_self, weightedDecision_def] at h1; exact h1
      let y : V → ℝ := fun i ↦ h (x t i) - h c
      have hy_neg : ∃ k₁, y k₁ ≤ 0 := by
        by_contra hall; push Not at hall
        have hx_gt : ∀ i, c < x t i := fun i ↦ by
          by_contra hle; exact not_le_of_gt (hall i) (sub_nonpos.mpr (hh.monotone (not_lt.mp hle)))
        linarith [Finset.sum_pos (fun i _ ↦ mul_pos (hξ_pos i) (sub_pos.mpr (hx_gt i)))
          Finset.univ_nonempty]
      have hy_pos : ∃ k₂, 0 ≤ y k₂ := by
        by_contra hall; push Not at hall
        have hx_lt : ∀ i, x t i < c := fun i ↦ by
          by_contra hge; exact not_le_of_gt (hall i) (sub_nonneg.mpr (hh.monotone (not_lt.mp hge)))
        linarith [Finset.sum_neg (fun i _ ↦ mul_neg_of_pos_of_neg (hξ_pos i)
          (sub_neg.mpr (hx_lt i))) Finset.univ_nonempty]
      let ybar : ℝ := ∑ j, ξ j * y j
      let u : V → ℝ := fun i ↦ y i - ybar
      have hu_mean : ∑ i, ξ i * u i = 0 := by
        dsimp [u, ybar]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hξ_sum, one_mul, sub_self]
      have hu_quad : u ⬝ᵥ symmWeightedLaplacian A *ᵥ u =
          (h ∘ x t) ⬝ᵥ symmWeightedLaplacian A *ᵥ (h ∘ x t) := by
        rw [show u = fun i ↦ (h ∘ x t) i - (h c + ybar) by ext; dsimp [u, y]; ring]
        exact dotProduct_symmWeightedLaplacian_sub_const hA hconn (h ∘ x t) (h c + ybar)
      have hW_ub : W t ≤ α⁻¹ * ∑ i, ξ i * y i ^ 2 := by
        dsimp [W]; rw [weightedPotential_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := scalarPotential_le_inv_mul_sq_of_chord_lb hα hchord c (x t i)
        exact (mul_le_mul_of_nonneg_left h1 (hξ_pos i).le).trans_eq (by ring)
      have hαW_le : α * W t ≤ ∑ i, ξ i * y i ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hW_ub hα.le
        rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul
      have hquad_lb : μ * W t ≤ (h ∘ x t) ⬝ᵥ symmWeightedLaplacian A *ᵥ (h ∘ x t) := calc
        μ * W t = (lam * (ξ_min / 2)) * (α * W t) := by dsimp [μ]; ring
        _ ≤ lam * ((ξ_min / 2) * ∑ i, ξ i * y i ^ 2) :=
            (mul_le_mul_of_nonneg_left hαW_le (by positivity)).trans_eq (by ring)
        _ ≤ lam * ∑ i, ξ i * u i ^ 2 :=
            mul_le_mul_of_nonneg_left
              (weighted_variance_ge_of_sign_change hξ_pos hξ_sum hy_neg hy_pos) hlam_pos.le
        _ ≤ (h ∘ x t) ⬝ᵥ symmWeightedLaplacian A *ᵥ (h ∘ x t) := (hgap u hu_mean).trans_eq hu_quad
      rw [ht_deriv]; linarith
    have hW0_nn : 0 ≤ W 0 :=
      weightedPotential_nonneg (fun i ↦ (hξ_pos i).le) hh.monotone c (x 0)
    let C : ℝ := Real.sqrt (2 * W 0 / (α * ξ_min))
    let r : ℝ := μ / 2
    refine ⟨C, Real.sqrt_nonneg _, r, half_pos hμ_pos, fun t ht i ↦ ?_⟩
    have hWt_exp : W t ≤ W 0 * Real.exp (-μ * t) := by
      simpa only [sub_zero] using ODE.le_mul_exp_of_ae_deriv_le_neg_mul hW_ac hW_decay_ae ht
    have hsq_lb : (α * ξ_min / 2) * (x t i - c) ^ 2 ≤ W t := by
      have hsc := scalarPotential_ge_sq_of_chord_lb (c := c) hα.le hchord (x t i)
      have hsingle : ξ i * scalarPotential h c (x t i) ≤ W t := by
        dsimp [W]; rw [weightedPotential_def]
        exact Finset.single_le_sum (f := fun j ↦ ξ j * scalarPotential h c (x t j))
          (fun j _ ↦ mul_nonneg (hξ_pos j).le (scalarPotential_nonneg hh.monotone c (x t j)))
          (Finset.mem_univ i)
      exact (by ring : (α * ξ_min / 2) * (x t i - c) ^ 2 =
        ξ_min * ((α / 2) * (x t i - c) ^ 2)).trans_le
        ((mul_le_mul (Finset.inf'_le ξ (Finset.mem_univ i)) hsc (by positivity)
          (hξ_pos i).le).trans hsingle)
    have hsq_bound : |x t i - c| ^ 2 ≤ (C * Real.exp (-r * t)) ^ 2 := by
      have hden_pos : 0 < α * ξ_min := mul_pos hα hξ_min_pos
      have hdiv : (x t i - c) ^ 2 ≤ (2 * W 0 / (α * ξ_min)) * Real.exp (-μ * t) := by
        have h2 := mul_le_mul_of_nonneg_left (hsq_lb.trans hWt_exp)
          (div_nonneg zero_le_two hden_pos.le)
        calc (x t i - c) ^ 2 = (2 / (α * ξ_min)) * ((α * ξ_min / 2) * (x t i - c) ^ 2) := by
              field_simp [hden_pos.ne']
          _ ≤ (2 / (α * ξ_min)) * (W 0 * Real.exp (-μ * t)) := h2
          _ = (2 * W 0 / (α * ξ_min)) * Real.exp (-μ * t) := by ring
      have hexp_sq : (Real.exp (-r * t)) ^ 2 = Real.exp (-μ * t) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp [r]; ring
      rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) hden_pos.le), hexp_sq]
      exact hdiv
    exact le_of_sq_le_sq hsq_bound (by positivity)

/-- **Global Peano existence and exponential consensus under a secant lower bound**: when `h` is
continuous and satisfies `α ≤ (h w₁ - h w₂) / (w₁ - w₂)` (`α > 0`) for all `w₁ ≠ w₂`, every
initial state `x₀ : V → ℝ` admits a global forward solution on `[0, ∞)` reaching consensus
exponentially at `weightedDecision A x₀`. -/
theorem exists_globalSolution_and_reachesConsensusExp
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {h : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hchord : ∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂))
    (hc : Continuous h) (x₀ : V → ℝ) :
    ∃ x : ℝ → V → ℝ,
      x 0 = x₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) (Set.Ici 0) t ∧
        (0 < t → HasDerivAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) t)) ∧
      ReachesConsensusExp x (weightedDecision A x₀) := by
  obtain ⟨x, hx0, hx, -⟩ :=
    exists_globalSolution_and_reachesConsensus hA hconn (strictMono_of_chord_lb hα hchord) hc x₀
  refine ⟨x, hx0, hx, ?_⟩
  rw [← hx0]
  exact reachesConsensusExp_of_chord_lb hA hconn hα hchord fun t ht ↦ (hx t ht).1

/-- **Global existence, uniqueness, and exponential consensus for linear protocols**: for
`h(w) = α * w` with `α > 0` on a strongly connected nonnegative weight matrix `A`, every initial
state `x₀ : V → ℝ` admits a unique global forward solution on `[0, ∞)`, differentiable on all of
`[0, ∞)` and converging exponentially to `weightedDecision A x₀`. -/
theorem linear_consensus_unique_exp
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {α : ℝ} (hα : 0 < α) (x₀ : V → ℝ) :
    ∃ x : ℝ → V → ℝ,
      x 0 = x₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt x (-(A.outLaplacian *ᵥ ((fun w ↦ α * w) ∘ x t))) t) ∧
      ReachesConsensusExp x (weightedDecision A x₀) ∧
      ∀ y : ℝ → V → ℝ, y 0 = x₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y (-(A.outLaplacian *ᵥ ((fun w ↦ α * w) ∘ y t))) (Set.Ici 0) t) →
        Set.EqOn y x (Set.Ici 0) := by
  let h : ℝ → ℝ := fun w ↦ α * w
  let v : (V → ℝ) → (V → ℝ) := fun y ↦ -(A.outLaplacian *ᵥ (h ∘ y))
  have hchord : ∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂) := fun w₁ w₂ hne ↦ by
    dsimp [h]
    rw [show α * w₁ - α * w₂ = α * (w₁ - w₂) by ring,
      mul_div_cancel_right₀ α (sub_ne_zero.mpr hne)]
  obtain ⟨x₁, hx₁0, hx₁, hexp₁⟩ := exists_globalSolution_and_reachesConsensusExp hA hconn hα hchord
    (continuous_const.mul continuous_id) x₀
  let x : ℝ → V → ℝ := fun t ↦ if t < 0 then x₀ + t • v x₀ else x₁ t
  have hx_eq_Ici : Set.EqOn x x₁ (Set.Ici 0) := fun t (ht : 0 ≤ t) ↦ by simp [x, not_lt.mpr ht]
  have hx0 : x 0 = x₀ := (hx_eq_Ici le_rfl).trans hx₁0
  have hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (v (x t)) t := by
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht_pos
    · have hleft : HasDerivWithinAt x (v x₀) (Set.Iic 0) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • v x₀) (v x₀) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v x₀)).const_add x₀
        refine hlin.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) (by simp [hx0])
        rcases hs.lt_or_eq with hlt | rfl
        · simp [x, hlt]
        · simp [hx0]
      have hright : HasDerivWithinAt x (v x₀) (Set.Ici 0) 0 := by
        have hr := (hx₁ 0 le_rfl).1
        rw [hx₁0] at hr
        exact hr.congr hx_eq_Ici (hx_eq_Ici le_rfl)
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ, ← hx0] at hunion
    · have hev : x =ᶠ[𝓝 t] x₁ :=
        mem_of_superset (Ioi_mem_nhds ht_pos) fun s (hs : 0 < s) ↦ hx_eq_Ici hs.le
      rw [hx_eq_Ici ht_pos.le]
      exact ((hx₁ t ht_pos.le).2 ht_pos).congr_of_eventuallyEq hev
  have hexp : ReachesConsensusExp x (weightedDecision A x₀) := by
    obtain ⟨C, hC, r, hr, hb⟩ := hexp₁
    exact ⟨C, hC, r, hr, fun t ht i ↦ by rw [hx_eq_Ici ht]; exact hb t ht i⟩
  let vCLM : (V → ℝ) →L[ℝ] (V → ℝ) :=
    -(ContinuousLinearMap.pi fun i : V ↦
      ∑ j : V, (A.outLaplacian i j * α) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)
  have hv_eq : (vCLM : (V → ℝ) → (V → ℝ)) = v := by
    ext y i
    simp [vCLM, v, h, Matrix.mulVec, dotProduct, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]
  have hv_c1 : ContDiffOn ℝ 1 v Set.univ := hv_eq ▸ vCLM.contDiff.contDiffOn
  exact ⟨x, hx0, hx_deriv, hexp, fun y hy0 hy ↦
    ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv_c1
      (fun t ht ↦ ⟨Set.mem_univ _, hy t ht⟩)
      (fun t ht ↦ ⟨Set.mem_univ _, (hx_deriv t ht).hasDerivWithinAt⟩)
      (hy0.trans hx0.symm)⟩

end ExponentialConsensus

/-! ### 5. Sharpness counterexamples and formalization witnesses -/

section Counterexamples

/-- **Discontinuous strictly increasing protocol without a global classical solution**: on `Fin 2`,
the loopless strongly connected symmetric digraph `A = ![![0, 1], ![1, 0]]` and the discontinuous
protocol `h(s) = if s < 1 then s else s + 1` satisfy `A.IsNonnegWeightMatrix`, `∀ i, A i i = 0`,
`A.IsStronglyConnected`, `StrictMono h`, `h 0 = 0`, and chord slope `≥ 1`, yet from `x₀ = ![2, 0]`
no classical forward trajectory `x : ℝ → Fin 2 → ℝ` exists on `[0, ∞)`. -/
theorem not_exists_globalSolution_discontinuous_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let h : ℝ → ℝ := fun s ↦ if s < 1 then s else s + 1
    let x₀ : Fin 2 → ℝ := ![2, 0]
    A.IsNonnegWeightMatrix ∧ (∀ i, A i i = 0) ∧ A.IsStronglyConnected ∧
      StrictMono h ∧ h 0 = 0 ∧ (∀ w₁ w₂, w₁ ≠ w₂ → 1 ≤ (h w₁ - h w₂) / (w₁ - w₂)) ∧
      ¬ ∃ x : ℝ → Fin 2 → ℝ,
        x 0 = x₀ ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) (Set.Ici 0) t := by
  intro A h x₀
  have hA : A.IsNonnegWeightMatrix := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hconn : A.IsStronglyConnected := fun i j ↦ by
    have h01 : A.supportDigraph.Adj 0 1 := by simp [A]
    have h10 : A.supportDigraph.Adj 1 0 := by simp [A]
    fin_cases i <;> fin_cases j
    exacts [.refl, .single h01, .single h10, .refl]
  have hchord : ∀ w₁ w₂, w₁ ≠ w₂ → 1 ≤ (h w₁ - h w₂) / (w₁ - w₂) := by
    intro w₁ w₂ hne
    wlog hlt : w₂ < w₁ generalizing w₁ w₂
    · have h1 := this w₂ w₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne)
      have heq : (h w₂ - h w₁) / (w₂ - w₁) = (h w₁ - h w₂) / (w₁ - w₂) := by
        have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
        have hsub2 : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hne.symm
        field_simp; ring
      rwa [heq] at h1
    rw [le_div_iff₀ (sub_pos.mpr hlt), one_mul]
    dsimp [h]; split_ifs <;> linarith
  have hh : StrictMono h := strictMono_of_chord_lb zero_lt_one hchord
  refine ⟨hA, hdiag, hconn, hh, by simp [h], hchord, ?_⟩
  rintro ⟨x, hx0, hx⟩
  have hrhs0 : ∀ y : Fin 2 → ℝ, (-(A.outLaplacian *ᵥ (h ∘ y))) 0 = h (y 1) - h (y 0) := fun y ↦ by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.outWeight_def]; ring
  have hu0_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ x s 0) (h (x t 1) - h (x t 0)) (Set.Ici 0) t := fun t ht ↦ by
    have hd := (hasFDerivWithinAt_pi'.mp (hx t ht).hasFDerivWithinAt 0).hasDerivWithinAt
    simpa [hrhs0 (x t)] using hd
  have hsum_eq : ∀ t ≥ (0 : ℝ), x t 0 + x t 1 = 2 := fun t ht ↦ by
    have hstat : stationaryWeights A = ![(1 : ℝ) / 2, 1 / 2] := by
      symm; refine stationaryWeights_eq_of_vecMul_eq_zero_of_sum_eq_one hA hconn ?_ ?_
      · ext j; fin_cases j <;>
          simp [A, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.outWeight_def]
      · simp [Fin.sum_univ_two]; norm_num
    have hinv := weightedDecision_invariant hA hconn hx t ht
    rw [weightedDecision_def, weightedDecision_def, hstat, hx0] at hinv
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, x₀] at hinv
    linarith
  let u : ℝ → ℝ := fun t ↦ x t 0
  have hu0 : u 0 = 2 := by simp [u, hx0, x₀]
  have hu_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt u (h (2 - u t) - h (u t)) (Set.Ici 0) t := fun t ht ↦ by
    have heq1 : x t 1 = 2 - u t := by dsimp [u]; linarith [hsum_eq t ht]
    simpa only [u, heq1] using hu0_deriv t ht
  have hg_gt_one : ∀ w : ℝ, 1 < w → h (2 - w) - h w = 1 - 2 * w := fun w hw ↦ by
    simp only [h, show 2 - w < 1 by linarith, not_lt.mpr hw.le, ↓reduceIte]; ring
  have hanti_aux : ∀ T : ℝ, 0 < T → (∀ t ∈ Set.Ioo 0 T, 1 < u t) →
      AntitoneOn (fun t ↦ u t + t) (Set.Icc 0 T) := fun T _ hall ↦
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t ↦ (h (2 - u t) - h (u t)) + 1)
      (fun t ht ↦ ((hu_d t ht.1).continuousWithinAt.mono Icc_subset_Ici_self).add
        continuousWithinAt_id)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (((hu_d t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).add
          (hasDerivAt_id t)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hgt := hall t ht
        rw [hg_gt_one (u t) hgt]; linarith)
  have hex_le_one : ∃ T ∈ Set.Icc (0 : ℝ) 2, u T ≤ 1 := by
    by_contra hno; push Not at hno
    have hle := hanti_aux 2 zero_lt_two (fun t ht ↦ hno t (Ioo_subset_Icc_self ht))
      ⟨le_rfl, zero_le_two⟩ ⟨zero_le_two, le_rfl⟩ zero_le_two
    linarith [hu0, hno 2 ⟨zero_le_two, le_rfl⟩]
  obtain ⟨T₀, hT₀_mem, hT₀_le⟩ := hex_le_one
  let S : Set ℝ := {t ∈ Set.Icc 0 2 | u t ≤ 1}
  have hu_cont : ContinuousOn u (Set.Icc 0 2) := fun t ht ↦
    (hu_d t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S :=
    (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
      ⟨T₀, hT₀_mem, hT₀_le⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by linarith [h0 ▸ htstar_mem.2, hu0]
  have hbefore : ∀ t ∈ Set.Ico 0 tstar, 1 < u t := fun t ht ↦ by
    by_contra hle
    exact (not_le_of_gt ht.2)
      (csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩ ⟨⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩, not_lt.mp hle⟩)
  have hutstar_eq : u tstar = 1 := le_antisymm htstar_mem.2 <|
    ge_of_tendsto (((hu_d tstar htstar_pos.le).continuousWithinAt).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT htstar_pos) fun _ hs ↦ hs.1.le)))
      (mem_of_superset (Ioo_mem_nhdsLT htstar_pos) fun s hs ↦ (hbefore s ⟨hs.1.le, hs.2⟩).le)
  have hderiv_at : HasDerivAt u 0 tstar := by
    have hd := (hu_d tstar htstar_pos.le).hasDerivAt (Ici_mem_nhds htstar_pos)
    have hval : h (2 - u tstar) - h (u tstar) = 0 := by rw [hutstar_eq]; norm_num
    rwa [hval] at hd
  have hanti_star := hanti_aux tstar htstar_pos fun t ht ↦ hbefore t ⟨ht.1.le, ht.2⟩
  have hslope_lim : Tendsto (slope u tstar) (𝓝[<] tstar) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv_at).mono_left
      (nhdsWithin_mono tstar fun _ (hs : _ < tstar) ↦ ne_of_lt hs)
  have hslope_le : ∀ᶠ s in 𝓝[<] tstar, slope u tstar s ≤ -1 := by
    filter_upwards [Ioo_mem_nhdsLT htstar_pos] with s hs
    have hle := hanti_star ⟨hs.1.le, hs.2.le⟩ ⟨htstar_pos.le, le_rfl⟩ hs.2.le
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hs.2)]
    linarith
  linarith [le_of_tendsto hslope_lim hslope_le]

/-- **Non-annihilation of the adjacency matrix by `stationaryWeights`**: on the 3-agent loopless
strongly connected digraph `A = ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]]`, `stationaryWeights A`
annihilates `A.outLaplacian` on the left (`(stationaryWeights A ᵥ* A.outLaplacian) 0 = 0`) while
`(stationaryWeights A ᵥ* A) 0 = 1 / 2 ≠ 0`. -/
theorem stationaryWeights_vecMul_adj_ne_zero_sectionFour :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]]
    A.IsNonnegWeightMatrix ∧ (∀ i, A i i = 0) ∧ A.IsStronglyConnected ∧
      (stationaryWeights A ᵥ* A.outLaplacian) 0 = 0 ∧
      (stationaryWeights A ᵥ* A) 0 = 1 / 2 ∧
      (stationaryWeights A ᵥ* A) 0 ≠ 0 := by
  intro A
  obtain ⟨hA, hconn, -, -, hstat⟩ := witness_sectionFour_threeByThree
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hlap0 : (stationaryWeights A ᵥ* A.outLaplacian) 0 = 0 :=
    congrFun (stationaryWeights_vecMul_outLaplacian hA hconn) 0
  have hadj0 : (stationaryWeights A ᵥ* A) 0 = 1 / 2 := by
    rw [hstat]; simp [A, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  exact ⟨hA, hdiag, hconn, hlap0, hadj0, by rw [hadj0]; norm_num⟩

/-- **Neighbor-restricted Laplacian sum vs quadratic form**: on the 3-agent loopless strongly
connected digraph `A = ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]]` with `x = fun _ ↦ 1` and `h = id`,
restricting the inner sum in `-∑ i, ξ_i h(x_i) ∑_{j ∈ N_i} l_{ij} h(x_j)` to `neighborFinset A i`
evaluates to `5 / 4 ≠ 0`, whereas `-((h ∘ x) ⬝ᵥ symmWeightedLaplacian A *ᵥ (h ∘ x))` vanishes. -/
theorem neighborSum_dissipation_ne_quadForm_sectionFour :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]]
    let x : Fin 3 → ℝ := fun _ ↦ 1
    A.IsNonnegWeightMatrix ∧ (∀ i, A i i = 0) ∧ A.IsStronglyConnected ∧
      (-∑ i, stationaryWeights A i * x i *
        ∑ j ∈ neighborFinset A i, A.outLaplacian i j * x j) = 5 / 4 ∧
      -(x ⬝ᵥ (symmWeightedLaplacian A *ᵥ x)) = 0 ∧
      (-∑ i, stationaryWeights A i * x i *
        ∑ j ∈ neighborFinset A i, A.outLaplacian i j * x j) ≠
        -(x ⬝ᵥ (symmWeightedLaplacian A *ᵥ x)) := by
  intro A x
  obtain ⟨hA, hconn, -, -, hstat⟩ := witness_sectionFour_threeByThree
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have h01 : (1 : Fin 3) ∈ neighborFinset A 0 := by simp [A]
  have h02 : (2 : Fin 3) ∈ neighborFinset A 0 := by simp [A]
  have h00 : (0 : Fin 3) ∉ neighborFinset A 0 := by simp [A]
  have h12 : (2 : Fin 3) ∈ neighborFinset A 1 := by simp [A]
  have h10 : (0 : Fin 3) ∉ neighborFinset A 1 := by simp [A]
  have h11 : (1 : Fin 3) ∉ neighborFinset A 1 := by simp [A]
  have h20 : (0 : Fin 3) ∈ neighborFinset A 2 := by simp [A]
  have h21 : (1 : Fin 3) ∉ neighborFinset A 2 := by simp [A]
  have h22 : (2 : Fin 3) ∉ neighborFinset A 2 := by simp [A]
  have hn0 : neighborFinset A 0 = {1, 2} := by
    ext j; fin_cases j <;> simp [h00, h01, h02]
  have hn1 : neighborFinset A 1 = {2} := by
    ext j; fin_cases j <;> simp [h10, h11, h12]
  have hn2 : neighborFinset A 2 = {0} := by
    ext j; fin_cases j <;> simp [h20, h21, h22]
  have hval :
      (-∑ i, stationaryWeights A i * x i *
        ∑ j ∈ neighborFinset A i, A.outLaplacian i j * x j) = 5 / 4 := by
    rw [hstat]
    simp only [Fin.sum_univ_three, hn0, hn1, hn2, x, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    simp [A]
    norm_num
  have hquad : -(x ⬝ᵥ (symmWeightedLaplacian A *ᵥ x)) = 0 := by
    have hzero : x ⬝ᵥ (symmWeightedLaplacian A *ᵥ x) = 0 :=
      (dotProduct_symmWeightedLaplacian_eq_zero_iff hA hconn).mpr fun _ _ ↦ rfl
    rw [hzero, neg_zero]
  exact ⟨hA, hdiag, hconn, hval, hquad, by rw [hval, hquad]; norm_num⟩

end Counterexamples

end Papers.arxiv_0804_3628
