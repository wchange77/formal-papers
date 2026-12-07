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
public import Papers.arxiv_2108_10411.KernelPyramid
public import PaperLib.Probability.CoveringHittingTimes.CouponCollector

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# End-to-End StreaMRAK Assembly and DCT Coupon-Collector Analysis

This module formalizes Section 4 (end-to-end StreaMRAK multi-resolution predictor assembly and
Algorithm A.2) and Section 5.1 (coupon-collector expected-trial analysis of Damped Cover Tree
node and level filling, Problem 1, Assumption 1, and Equations (5.1)–(5.2)) of Andreas
Oslandsbotn, Željko Kereta, Valeriya Naumova, Yoav Freund, and Alexander Cloninger, *StreaMRAK a
Streaming Multi-Resolution Adaptive Kernel Algorithm* (`arXiv:2108.10411v1`), under standard Lean
axioms:

1. **End-to-end `StreaMRAKPyramid` assembly**: `StreaMRAKPyramid D` couples a well-formed Damped
   Cover Tree `tree : DampedCoverTree D`, level-wise training batches `(trainX l, trainY l)`,
   DCT-extracted landmark sets `landmarksFinset l ⊆ tree.candidateLandmarks l` with injective
   vector enumerations `landmarkVec l`, and positive ridge regularization `regParam > 0`. We define
   the recursive predictor `StreaMRAKPyramid.predict`, level residuals `levelResidual`, and level
   corrections `levelCorrection`, establish telescoping partial-sum identities and exact agreement
   with `falkonLpApprox` when training samples are shared across levels, prove strict separation
   of landmarks and strict positive definiteness of both landmark Gram matrices and FALKON normal
   system matrices at all trained levels, and instantiate `witnessPyramid : StreaMRAKPyramid 2` on
   an explicit 2-level, 5-node well-formed Damped Cover Tree on $\mathbb{R}^2$.
2. **Coupon-collector analysis of DCT damping**: We prove the sharp trapezoid lower bound
   $\ln n + \tfrac{1}{2} \le H_n$ (`log_add_half_le_harmonic`), connect the uniform coupon-collector
   Markov chain `Kernel.const S (uniformOn Set.univ)` to $n H_n$
   (`couponCollector_expected_trials_eq`), derive both the single-node expected trial bounds
   `dct_node_trials_bounds` / `dct_node_couponCollector_bounds` and the level-wide expected trial
   bounds `dct_level_trials_bounds` / `dct_level_couponCollector_bounds`, prove the unconditional
   ambient geometric sandwich `dct_node_trials_ambient_bounds` across all dimensions $D$ together
   with the 1D doubling-dimension sandwich `dct_node_trials_bounds_of_separated_dim_one`, and
   establish the $\mathcal{F}(p) = 1$ counterexample `lemma_c1_coveringFraction_counterexample`.

## Main declarations

- **StreaMRAK pyramid assembly and witness**:
  - `Papers.arxiv_2108_10411.StreaMRAKPyramid`
  - `StreaMRAKPyramid.predict`, `StreaMRAKPyramid.levelResidual`,
    `StreaMRAKPyramid.levelCorrection`, `StreaMRAKPyramid.predict_zero`,
    `StreaMRAKPyramid.predict_succ`, `StreaMRAKPyramid.predict_eq_sum`,
    `StreaMRAKPyramid.predict_eq_falkonLpApprox`, `StreaMRAKPyramid.landmarks_separated`,
    `StreaMRAKPyramid.landmarkKernelMatrix_posDef`, `StreaMRAKPyramid.falkonSystemMatrix_posDef`,
    `StreaMRAKPyramid.falkonSystemMatrix_mulVec_levelCoeffs`
  - `Papers.arxiv_2108_10411.witnessPyramidTree`, `Papers.arxiv_2108_10411.witnessPyramid`,
    `Papers.arxiv_2108_10411.witnessPyramid_wellFormed_and_posDef`
- **Coupon-collector DCT analysis**:
  - `Papers.arxiv_2108_10411.log_add_half_le_harmonic`,
    `Papers.arxiv_2108_10411.couponCollector_expected_trials_eq`,
    `Papers.arxiv_2108_10411.dct_node_trials_bounds`,
    `Papers.arxiv_2108_10411.dct_node_couponCollector_bounds`,
  - `Papers.arxiv_2108_10411.dct_level_trials_bounds`,
    `Papers.arxiv_2108_10411.dct_level_couponCollector_bounds`,
    `Papers.arxiv_2108_10411.dct_node_trials_ambient_bounds`,
    `Papers.arxiv_2108_10411.dct_node_trials_bounds_of_separated_dim_one`,
    `Papers.arxiv_2108_10411.lemma_c1_coveringFraction_counterexample`

## Source correspondence

`arXiv:2108.10411` (`manuscript.tex` and `Appendix.tex`, `arXiv:2108.10411v1`):
- Section 4 (`\label{section:TheStreaMRAKalgo}`, `manuscript.tex:407-443`) & `Appendix A`,
  Algorithm A.2 (`\label{alg:PseudoCode_StreaMRAK}`, `Appendix.tex:47-67`): `StreaMRAKPyramid`,
  `StreaMRAKPyramid.predict`, `StreaMRAKPyramid.levelResidual`, `StreaMRAKPyramid.levelCorrection`,
  `StreaMRAKPyramid.predict_eq_falkonLpApprox`, `StreaMRAKPyramid.landmarks_separated`,
  `StreaMRAKPyramid.landmarkKernelMatrix_posDef`, `StreaMRAKPyramid.falkonSystemMatrix_posDef`,
  `StreaMRAKPyramid.falkonSystemMatrix_mulVec_levelCoeffs`, `witnessPyramid`,
  `witnessPyramid_wellFormed_and_posDef`.
- Section 5.1 (`\label{section:analysis_of_the_DCT}`, `manuscript.tex:454-511`), Problem 1,
  Assumption 1, Equation (5.1), and
  Equation (5.2): `log_add_half_le_harmonic`,
  `couponCollector_expected_trials_eq`, `dct_node_trials_bounds`,
  `dct_node_couponCollector_bounds`, `dct_level_trials_bounds`, `dct_level_couponCollector_bounds`,
  `dct_node_trials_ambient_bounds`, `dct_node_trials_bounds_of_separated_dim_one`,
  `lemma_c1_coveringFraction_counterexample`.

## Formalization Notes

In Section 5.1, Equation (5.1) (`\label{eq:bound_T_p}`, `manuscript.tex:501`) substitutes Lemma C.1
(`c_d ≤ 5^dd`) into $c_d H_{c_d}$; because Lemma C.1's proof yields the ambient bound $c_d \le 5^D$
rather than $5^{\mathrm{ddim}(S, r)}$ (see `README.md#formalization-notes`, item 4),
`lemma_c1_coveringFraction_counterexample` shows that at $D = 1$, $S = \{-1/2, 1/2\} \subset
B(0, 1)$ with `coveringFraction 1 1 0 S = 1`, $|S| H_{|S|} = 3 > 1 = 5^0 (0 \cdot \ln 5 + 1)$, while
`dct_node_trials_ambient_bounds` proves the unconditional sandwich with upper bound
$5^D (D \ln 5 + 1)$ across all dimensions $D$ (and `dct_node_trials_bounds_of_separated_dim_one`
proves the $5^{\mathrm{dd}}$ sandwich for $D = 1$ under strict open-ball covering).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2108_10411

/-! ### 1. End-to-End `StreaMRAKPyramid` Assembly -/

section StreaMRAKAssembly

/-- End-to-end StreaMRAK multi-resolution predictor assembly on `EuclideanSpace ℝ (Fin D)`,
bundling a well-formed Damped Cover Tree, per-level training batches, DCT-extracted landmark
sets and their injective vector enumerations up to `maxTrainedLevel`, and positive ridge
regularization `regParam`. -/
structure StreaMRAKPyramid (D : ℕ) where
  /-- Underlying Damped Cover Tree organizing the input domain. -/
  tree : DampedCoverTree D
  /-- Well-formedness of `tree` (covering, separation, and damping invariants). -/
  tree_wellFormed : tree.IsWellFormed
  /-- Highest resolution level trained so far in the pyramid. -/
  maxTrainedLevel : ℕ
  /-- Number of training samples collected at each level. -/
  numSamples : ℕ → ℕ
  /-- Every trained level `l ≤ maxTrainedLevel` has at least one training sample. -/
  numSamples_pos : ∀ l ≤ maxTrainedLevel, 0 < numSamples l
  /-- Training input vectors at level `l`. -/
  trainX : (l : ℕ) → Fin (numSamples l) → EuclideanSpace ℝ (Fin D)
  /-- Training target values at level `l`. -/
  trainY : (l : ℕ) → Fin (numSamples l) → ℝ
  /-- Number of landmarks selected at each level. -/
  numLandmarks : ℕ → ℕ
  /-- Every trained level `l ≤ maxTrainedLevel` selects at least one landmark. -/
  numLandmarks_pos : ∀ l ≤ maxTrainedLevel, 0 < numLandmarks l
  /-- Finite set of landmarks extracted at each level. -/
  landmarksFinset : ℕ → Finset (EuclideanSpace ℝ (Fin D))
  /-- At every trained level `l ≤ maxTrainedLevel`, `landmarksFinset l` is a valid landmark subset
  of `tree.candidateLandmarks l` of cardinality `numLandmarks l`. -/
  landmarks_isLandmarkSet :
    ∀ l ≤ maxTrainedLevel, tree.IsLandmarkSet l (numLandmarks l) (landmarksFinset l)
  /-- Ordered tuple enumerating the landmarks at level `l`. -/
  landmarkVec : (l : ℕ) → Fin (numLandmarks l) → EuclideanSpace ℝ (Fin D)
  /-- Distinct indices in `landmarkVec l` map to distinct landmarks for `l ≤ maxTrainedLevel`. -/
  landmarkVec_injective : ∀ l ≤ maxTrainedLevel, Function.Injective (landmarkVec l)
  /-- The image of `landmarkVec l` coincides with `landmarksFinset l` for `l ≤ maxTrainedLevel`. -/
  landmarkVec_range :
    ∀ l ≤ maxTrainedLevel, Finset.univ.image (landmarkVec l) = landmarksFinset l
  /-- Positive ridge regularization parameter $\lambda > 0$. -/
  regParam : ℝ
  /-- Strict positivity of `regParam`. -/
  regParam_pos : 0 < regParam

namespace StreaMRAKPyramid

variable {D : ℕ}

/-- Recursive StreaMRAK Laplacian pyramid predictor $\widehat{f}^{(L)}(z)$ at level
$L \in \mathbb{N}$ with per-level FALKON Nyström estimators fitted on the training residuals. -/
noncomputable def predict (P : StreaMRAKPyramid D) :
    ℕ → EuclideanSpace ℝ (Fin D) → ℝ
  | 0, z =>
      falkonEval (gaussianLevelKernel P.tree.rootRadius 0)
        (P.trainX 0) (P.landmarkVec 0) (P.trainY 0) P.regParam z
  | l + 1, z =>
      P.predict l z +
        falkonEval (gaussianLevelKernel P.tree.rootRadius (l + 1))
          (P.trainX (l + 1)) (P.landmarkVec (l + 1))
          (fun i ↦ P.trainY (l + 1) i - P.predict l (P.trainX (l + 1) i)) P.regParam z

/-- Definitional unfolding of `StreaMRAKPyramid.predict` at level `0`. -/
theorem predict_def_zero (P : StreaMRAKPyramid D) (z : EuclideanSpace ℝ (Fin D)) :
    P.predict 0 z =
      falkonEval (gaussianLevelKernel P.tree.rootRadius 0)
        (P.trainX 0) (P.landmarkVec 0) (P.trainY 0) P.regParam z := by
  rfl

/-- Definitional unfolding of `StreaMRAKPyramid.predict` at level `l + 1`. -/
theorem predict_def_succ (P : StreaMRAKPyramid D) (l : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    P.predict (l + 1) z =
      P.predict l z +
        falkonEval (gaussianLevelKernel P.tree.rootRadius (l + 1))
          (P.trainX (l + 1)) (P.landmarkVec (l + 1))
          (fun i ↦ P.trainY (l + 1) i - P.predict l (P.trainX (l + 1) i)) P.regParam z := by
  rfl

/-- Level-$l$ residual vector $\mathbf{d}^{(l)}$ of `P`: `P.trainY 0` at `l = 0` and
$y^{(l+1)}_i - \widehat{f}^{(l)}(x^{(l+1)}_i)$ at `l + 1`. -/
noncomputable def levelResidual (P : StreaMRAKPyramid D) :
    (l : ℕ) → Fin (P.numSamples l) → ℝ
  | 0 => P.trainY 0
  | l + 1 => fun i ↦ P.trainY (l + 1) i - P.predict l (P.trainX (l + 1) i)

/-- Definitional unfolding of `StreaMRAKPyramid.levelResidual` at level `0`. -/
@[simp, grind =]
theorem levelResidual_zero (P : StreaMRAKPyramid D) :
    P.levelResidual 0 = P.trainY 0 := by
  rfl

/-- Definitional unfolding of `StreaMRAKPyramid.levelResidual` at level `l + 1`. -/
@[simp, grind =]
theorem levelResidual_succ (P : StreaMRAKPyramid D) (l : ℕ)
    (i : Fin (P.numSamples (l + 1))) :
    P.levelResidual (l + 1) i = P.trainY (l + 1) i - P.predict l (P.trainX (l + 1) i) := by
  rfl

/-- Per-level FALKON correction term $s^{(l)}(z)$ fitted on the level-$l$ training batch and
residual `P.levelResidual l` using the DCT landmarks `P.landmarkVec l`. -/
noncomputable def levelCorrection (P : StreaMRAKPyramid D) (l : ℕ)
    (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  falkonEval (gaussianLevelKernel P.tree.rootRadius l)
    (P.trainX l) (P.landmarkVec l) (P.levelResidual l) P.regParam z

/-- Definitional unfolding of `StreaMRAKPyramid.levelCorrection`. -/
theorem levelCorrection_def (P : StreaMRAKPyramid D) (l : ℕ)
    (z : EuclideanSpace ℝ (Fin D)) :
    P.levelCorrection l z =
      falkonEval (gaussianLevelKernel P.tree.rootRadius l)
        (P.trainX l) (P.landmarkVec l) (P.levelResidual l) P.regParam z := by
  rfl

/-- Base-level identity $\widehat{f}^{(0)}(z) = s^{(0)}(z)$ for `StreaMRAKPyramid.predict`. -/
@[simp, grind =]
theorem predict_zero (P : StreaMRAKPyramid D) (z : EuclideanSpace ℝ (Fin D)) :
    P.predict 0 z = P.levelCorrection 0 z := by
  rfl

/-- Recursive step $\widehat{f}^{(l+1)}(z) = \widehat{f}^{(l)}(z) + s^{(l+1)}(z)$ for
`StreaMRAKPyramid.predict`. -/
@[simp, grind =]
theorem predict_succ (P : StreaMRAKPyramid D) (l : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    P.predict (l + 1) z = P.predict l z + P.levelCorrection (l + 1) z := by
  rfl

/-- Telescoping partial-sum identity $\widehat{f}^{(L)}(z) = \sum_{l=0}^L s^{(l)}(z)$ for
`StreaMRAKPyramid.predict`. -/
theorem predict_eq_sum (P : StreaMRAKPyramid D) (L : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    P.predict L z = ∑ l ∈ Finset.range (L + 1), P.levelCorrection l z := by
  induction L with
  | zero => simp [predict_zero]
  | succ l ih =>
    rw [predict_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]

private lemma falkonEval_congr_sample {X : Type*} {n₁ n₂ m : ℕ} (hn : n₁ = n₂)
    (k : X → X → ℝ) (x₁ : Fin n₁ → X) (x₂ : Fin n₂ → X)
    (hx : ∀ i : Fin n₁, x₁ i = x₂ (Fin.cast hn i))
    (xTilde : Fin m → X) (y₁ : Fin n₁ → ℝ) (y₂ : Fin n₂ → ℝ)
    (hy : ∀ i : Fin n₁, y₁ i = y₂ (Fin.cast hn i)) (lam : ℝ) (z : X) :
    falkonEval k x₁ xTilde y₁ lam z = falkonEval k x₂ xTilde y₂ lam z := by
  subst hn
  have hx' : x₁ = x₂ := funext fun i ↦ by simpa using hx i
  have hy' : y₁ = y₂ := funext fun i ↦ by simpa using hy i
  rw [hx', hy']

/-- When the training sample count, inputs, and targets are shared across all levels,
`P.predict L z` coincides with `falkonLpApprox` using the multi-scale Gaussian level kernel
and the DCT landmark families `P.landmarkVec`. -/
theorem predict_eq_falkonLpApprox (P : StreaMRAKPyramid D) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ)
    (hN : ∀ l : ℕ, P.numSamples l = n)
    (hX : ∀ l : ℕ, ∀ i : Fin (P.numSamples l), P.trainX l i = x (Fin.cast (hN l) i))
    (hY : ∀ l : ℕ, ∀ i : Fin (P.numSamples l), P.trainY l i = y (Fin.cast (hN l) i))
    (L : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    P.predict L z =
      falkonLpApprox (gaussianLevelKernel P.tree.rootRadius) x y P.landmarkVec P.regParam L z := by
  induction L generalizing z with
  | zero =>
    rw [predict_def_zero]
    exact falkonEval_congr_sample (hN 0) _ (P.trainX 0) x (hX 0) (P.landmarkVec 0)
      (P.trainY 0) y (hY 0) P.regParam z
  | succ l ih =>
    rw [predict_def_succ]
    change P.predict l z +
        falkonEval (gaussianLevelKernel P.tree.rootRadius (l + 1))
          (P.trainX (l + 1)) (P.landmarkVec (l + 1))
          (fun i ↦ P.trainY (l + 1) i - P.predict l (P.trainX (l + 1) i)) P.regParam z =
      falkonLpApprox (gaussianLevelKernel P.tree.rootRadius) x y P.landmarkVec P.regParam l z +
        falkonEval (gaussianLevelKernel P.tree.rootRadius (l + 1)) x (P.landmarkVec (l + 1))
          (fun i ↦ y i - falkonLpApprox (gaussianLevelKernel P.tree.rootRadius)
            x y P.landmarkVec P.regParam l (x i)) P.regParam z
    rw [ih z]
    congr 1
    refine falkonEval_congr_sample (hN (l + 1)) _ (P.trainX (l + 1)) x (hX (l + 1))
      (P.landmarkVec (l + 1)) _ _ (fun i ↦ ?_) P.regParam z
    rw [hY (l + 1) i, hX (l + 1) i, ih]

/-- Distinct landmarks in `P.landmarksFinset l` at any trained level `l ≤ P.maxTrainedLevel`
satisfy the dyadic separation bound `levelRadius P.tree.rootRadius l < ‖p - q‖`. -/
theorem landmarks_separated (P : StreaMRAKPyramid D) {l : ℕ} (hl : l ≤ P.maxTrainedLevel)
    {p q : EuclideanSpace ℝ (Fin D)} (hp : p ∈ P.landmarksFinset l)
    (hq : q ∈ P.landmarksFinset l) (hpq : p ≠ q) :
    levelRadius P.tree.rootRadius l < ‖p - q‖ :=
  P.tree.landmarks_separated P.tree_wellFormed.2.1 (P.landmarks_isLandmarkSet l hl) hp hq hpq

/-- At every trained level `l ≤ P.maxTrainedLevel`, the landmark Gaussian Gram matrix
`krrKernelMatrix (gaussianLevelKernel P.tree.rootRadius l) (P.landmarkVec l)` is strictly
positive definite. -/
theorem landmarkKernelMatrix_posDef (P : StreaMRAKPyramid D) {l : ℕ}
    (hl : l ≤ P.maxTrainedLevel) :
    (krrKernelMatrix (gaussianLevelKernel P.tree.rootRadius l) (P.landmarkVec l)).PosDef :=
  posDef_krrKernelMatrix_gaussianLevelKernel P.tree.rootRadius_pos l
    (P.landmarkVec_injective l hl)

/-- At every trained level `l ≤ P.maxTrainedLevel`, the FALKON Nyström linear-system matrix
at level `l` is strictly positive definite. -/
theorem falkonSystemMatrix_posDef (P : StreaMRAKPyramid D) {l : ℕ}
    (hl : l ≤ P.maxTrainedLevel) :
    (falkonSystemMatrix (gaussianLevelKernel P.tree.rootRadius l)
      (P.trainX l) (P.landmarkVec l) P.regParam).PosDef :=
  posDef_falkonSystemMatrix (gaussianLevelKernel P.tree.rootRadius l)
    (P.trainX l) (P.landmarkVec l) P.regParam
    (P.landmarkKernelMatrix_posDef hl)
    (mul_pos P.regParam_pos (Nat.cast_pos.mpr (P.numSamples_pos l hl)))

/-- At every trained level `l ≤ P.maxTrainedLevel`, the FALKON coefficients solve the level-$l$
Nyström normal equations on the residual `P.levelResidual l`. -/
theorem falkonSystemMatrix_mulVec_levelCoeffs (P : StreaMRAKPyramid D) {l : ℕ}
    (hl : l ≤ P.maxTrainedLevel) :
    falkonSystemMatrix (gaussianLevelKernel P.tree.rootRadius l)
      (P.trainX l) (P.landmarkVec l) P.regParam *ᵥ
      falkonCoeffs (gaussianLevelKernel P.tree.rootRadius l)
        (P.trainX l) (P.landmarkVec l) (P.levelResidual l) P.regParam =
      falkonRhs (gaussianLevelKernel P.tree.rootRadius l)
        (P.trainX l) (P.landmarkVec l) (P.levelResidual l) :=
  falkonSystemMatrix_mulVec_falkonCoeffs (gaussianLevelKernel P.tree.rootRadius l)
    (P.trainX l) (P.landmarkVec l) (P.levelResidual l) P.regParam
    (P.landmarkKernelMatrix_posDef hl)
    (mul_pos P.regParam_pos (Nat.cast_pos.mpr (P.numSamples_pos l hl)))

end StreaMRAKPyramid

/-! #### Concrete Intended-Domain Non-Vacuity Witness on `ℝ²` -/

/-- Level-2 child `(2, 1)` under `witnessRight = (2, 0)` used to promote both level-1 nodes of
`witnessTree` to candidate landmarks in `witnessPyramid`. -/
noncomputable def witnessRightChild : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]

/-- Level-wise cover sets of `witnessPyramidTree`. -/
noncomputable def witnessPyramidCoverSet : ℕ → Finset (EuclideanSpace ℝ (Fin 2))
  | 0 => witnessTree.coverSet 0
  | 1 => witnessTree.coverSet 1
  | 2 => insert witnessRightChild (witnessTree.coverSet 2)
  | _ + 3 => ∅

/-- Level-wise parent map of `witnessPyramidTree`. -/
noncomputable def witnessPyramidParent :
    ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, q => witnessTree.parent 0 q
  | 1, q => if q = witnessRightChild then witnessRight else witnessTree.parent 1 q
  | l + 2, q => witnessTree.parent (l + 2) q

/-- Well-formed 2-level, 5-node Damped Cover Tree in `EuclideanSpace ℝ (Fin 2)` extending
`witnessTree` by attaching `witnessRightChild = (2, 1)` under `witnessRight = (2, 0)` at level 2
so that both `witnessLeft` and `witnessRight` are level-1 candidate landmarks. -/
noncomputable def witnessPyramidTree : DampedCoverTree 2 where
  rootRadius := witnessTree.rootRadius
  rootRadius_pos := witnessTree.rootRadius_pos
  dampingThreshold := witnessTree.dampingThreshold
  dampingThreshold_pos := witnessTree.dampingThreshold_pos
  dampingThreshold_lt_one := witnessTree.dampingThreshold_lt_one
  maxLevel := 2
  coverSet := witnessPyramidCoverSet
  coverSet_root_card := witnessTree.coverSet_root_card
  coverSet_eq_empty_of_gt := fun l hl ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
    rfl
  parent := witnessPyramidParent

private lemma witnessRoot_eq : witnessRoot = (0 : EuclideanSpace ℝ (Fin 2)) := rfl
private lemma witnessLeft_eq : witnessLeft = !₂[-1, 0] := rfl
private lemma witnessRight_eq : witnessRight = !₂[2, 0] := rfl
private lemma witnessGrandchild_eq : witnessGrandchild = !₂[-1, 1] := rfl
private lemma witnessPyramidTree_coverSet_zero :
    witnessPyramidTree.coverSet 0 = {witnessRoot} := rfl
private lemma witnessPyramidTree_coverSet_one :
    witnessPyramidTree.coverSet 1 = {witnessLeft, witnessRight} := rfl
private lemma witnessPyramidTree_coverSet_two :
    witnessPyramidTree.coverSet 2 = {witnessRightChild, witnessGrandchild} := rfl
private lemma witnessPyramidTree_coverSet_add_three (k : ℕ) :
    witnessPyramidTree.coverSet (k + 3) = ∅ := rfl
private lemma witnessPyramidTree_parent_zero (q : EuclideanSpace ℝ (Fin 2)) :
    witnessPyramidTree.parent 0 q = witnessRoot := rfl
private lemma witnessPyramidTree_parent_one (q : EuclideanSpace ℝ (Fin 2)) :
    witnessPyramidTree.parent 1 q =
      if q = witnessRightChild then witnessRight else witnessLeft := rfl
private lemma witnessPyramidTree_dampingThreshold :
    witnessPyramidTree.dampingThreshold = 1 / 8 := rfl

private lemma witnessRightChild_ne_witnessGrandchild :
    witnessRightChild ≠ witnessGrandchild := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [witnessRightChild, witnessGrandchild_eq] at h0; simp at h0; norm_num at h0

private lemma witnessLeft_ne_witnessRight' : witnessLeft ≠ witnessRight := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [witnessLeft_eq, witnessRight_eq] at h0; simp at h0; norm_num at h0

private lemma norm_witnessRight_sub_witnessRightChild :
    ‖witnessRight - witnessRightChild‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    witnessRight_eq, witnessRightChild]; simp

private lemma norm_witnessLeft_sub_witnessGrandchild :
    ‖witnessLeft - witnessGrandchild‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    witnessLeft_eq, witnessGrandchild_eq]; simp

private lemma levelRadius_witnessPyramidTree_zero :
    levelRadius witnessPyramidTree.rootRadius 0 = 4 := levelRadius_zero 4
private lemma levelRadius_witnessPyramidTree_one :
    levelRadius witnessPyramidTree.rootRadius 1 = 2 := by
  rw [levelRadius_succ, levelRadius_witnessPyramidTree_zero]; norm_num
private lemma levelRadius_witnessPyramidTree_two :
    levelRadius witnessPyramidTree.rootRadius 2 = 1 := by
  rw [levelRadius_succ, levelRadius_witnessPyramidTree_one]; norm_num

private lemma witnessPyramidTree_root_cf_ge_quarter :
    (1 / 4 : ℝ) ≤ witnessPyramidTree.nodeCoveringFraction 0 witnessRoot := by
  have hmem : witnessLeft ∈ witnessPyramidTree.children 0 witnessRoot := by
    rw [DampedCoverTree.mem_children_iff, witnessPyramidTree_coverSet_one,
      witnessPyramidTree_parent_zero]
    exact ⟨Finset.mem_insert_self _ _, rfl⟩
  have hsub : Metric.ball witnessLeft (levelRadius witnessPyramidTree.rootRadius 0 / 2) ⊆
      Metric.ball witnessRoot (levelRadius witnessPyramidTree.rootRadius 0) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm, levelRadius_witnessPyramidTree_zero] at hy ⊢
    have hwl : ‖witnessLeft - witnessRoot‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, witnessLeft_eq, witnessRoot_eq]
      simp
    calc ‖y - witnessRoot‖
      _ = ‖(y - witnessLeft) + (witnessLeft - witnessRoot)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - witnessLeft‖ + ‖witnessLeft - witnessRoot‖ := norm_add_le _ _
      _ < 4 / 2 + 1 := add_lt_add_of_lt_of_le hy hwl.le
      _ < 4 := by norm_num
  calc (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 := by norm_num
    _ ≤ witnessPyramidTree.nodeCoveringFraction 0 witnessRoot :=
      coveringFraction_ge_two_pow_neg_of_ball_subset
        (levelRadius_pos witnessPyramidTree.rootRadius_pos 0) hmem hsub

/-- The extended 2-level, 5-node witness tree `witnessPyramidTree` satisfies all three DCT
invariants (`IsWellFormed`). -/
theorem witnessPyramidTree_isWellFormed : witnessPyramidTree.IsWellFormed := by
  obtain ⟨hcov₀, hsep₀, _⟩ := witnessTree_isWellFormed
  refine ⟨?_, ?_, ?_⟩
  · intro l q hq
    match l with
    | 0 =>
      exact hcov₀ 0 q hq
    | 1 =>
      rw [witnessPyramidTree_coverSet_two, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · rw [witnessPyramidTree_parent_one, witnessPyramidTree_coverSet_one,
          levelRadius_witnessPyramidTree_one]
        simp only [↓reduceIte]
        rw [norm_witnessRight_sub_witnessRightChild]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by norm_num⟩
      · rw [witnessPyramidTree_parent_one, witnessPyramidTree_coverSet_one,
          levelRadius_witnessPyramidTree_one]
        simp only [witnessRightChild_ne_witnessGrandchild.symm, ↓reduceIte]
        rw [norm_witnessLeft_sub_witnessGrandchild]
        exact ⟨Finset.mem_insert_self _ _, by norm_num⟩
    | l + 2 =>
      rw [witnessPyramidTree_coverSet_add_three] at hq
      exact False.elim (Finset.notMem_empty q hq)
  · intro l p hp q hq hpq
    match l with
    | 0 =>
      exact hsep₀ 0 p hp q hq hpq
    | 1 =>
      exact hsep₀ 1 p hp q hq hpq
    | 2 =>
      rw [witnessPyramidTree_coverSet_two, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rw [levelRadius_witnessPyramidTree_two]
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact False.elim (hpq rfl)
      · rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, witnessRightChild, witnessGrandchild_eq]
        simp
        norm_num
      · rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, witnessRightChild, witnessGrandchild_eq]
        simp
        norm_num
      · exact False.elim (hpq rfl)
    | l + 3 =>
      rw [witnessPyramidTree_coverSet_add_three] at hp
      exact False.elim (Finset.notMem_empty p hp)
  · intro l p hp q hq hlt
    match l with
    | 0 =>
      rw [witnessPyramidTree_coverSet_zero, Finset.mem_singleton] at hp
      subst hp
      rw [witnessPyramidTree_dampingThreshold] at hlt
      linarith [witnessPyramidTree_root_cf_ge_quarter]
    | 1 =>
      ext x
      rw [DampedCoverTree.mem_children_iff, witnessPyramidTree_coverSet_add_three 0]
      simp
    | l + 2 =>
      ext x
      rw [DampedCoverTree.mem_children_iff, witnessPyramidTree_coverSet_add_three (l + 1)]
      simp

/-- The root singleton `{witnessRoot}` is a valid level-`0` landmark set of size `1` in
`witnessPyramidTree`. -/
theorem witnessPyramidTree_isLandmarkSet_zero :
    witnessPyramidTree.IsLandmarkSet 0 1 {witnessRoot} := by
  refine ⟨?_, Finset.card_singleton witnessRoot⟩
  intro p hp
  rw [Finset.mem_singleton.mp hp, DampedCoverTree.mem_candidateLandmarks_iff,
    witnessPyramidTree_coverSet_zero, witnessPyramidTree_dampingThreshold]
  exact ⟨Finset.mem_singleton_self _, by linarith [witnessPyramidTree_root_cf_ge_quarter]⟩

/-- The 2-element pair `{witnessLeft, witnessRight}` is a valid level-`1` landmark set of size `2`
in `witnessPyramidTree`. -/
theorem witnessPyramidTree_isLandmarkSet_one :
    witnessPyramidTree.IsLandmarkSet 1 2 {witnessLeft, witnessRight} := by
  refine ⟨?_, Finset.card_pair witnessLeft_ne_witnessRight'⟩
  intro p hp
  rw [Finset.mem_insert, Finset.mem_singleton] at hp
  rw [DampedCoverTree.mem_candidateLandmarks_iff, witnessPyramidTree_coverSet_one,
    witnessPyramidTree_dampingThreshold]
  have hr1 : levelRadius witnessPyramidTree.rootRadius 1 = 2 :=
    levelRadius_witnessPyramidTree_one
  rcases hp with rfl | rfl
  · refine ⟨Finset.mem_insert_self _ _, ?_⟩
    have hmem : witnessGrandchild ∈ witnessPyramidTree.children 1 witnessLeft := by
      rw [DampedCoverTree.mem_children_iff, witnessPyramidTree_coverSet_two,
        witnessPyramidTree_parent_one]
      simp only [witnessRightChild_ne_witnessGrandchild.symm, ↓reduceIte]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), trivial⟩
    have hsub : Metric.ball witnessGrandchild (levelRadius witnessPyramidTree.rootRadius 1 / 2) ⊆
        Metric.ball witnessLeft (levelRadius witnessPyramidTree.rootRadius 1) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm, hr1] at hy ⊢
      calc ‖y - witnessLeft‖
        _ = ‖(y - witnessGrandchild) + (witnessGrandchild - witnessLeft)‖ := by
          rw [sub_add_sub_cancel]
        _ ≤ ‖y - witnessGrandchild‖ + ‖witnessGrandchild - witnessLeft‖ := norm_add_le _ _
        _ = ‖y - witnessGrandchild‖ + 1 := by
          rw [norm_sub_rev witnessGrandchild witnessLeft, norm_witnessLeft_sub_witnessGrandchild]
        _ < 2 / 2 + 1 := by linarith
        _ = 2 := by norm_num
    have hcf : (1 / 4 : ℝ) ≤ witnessPyramidTree.nodeCoveringFraction 1 witnessLeft := by
      calc (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 := by norm_num
        _ ≤ witnessPyramidTree.nodeCoveringFraction 1 witnessLeft :=
          coveringFraction_ge_two_pow_neg_of_ball_subset
            (levelRadius_pos witnessPyramidTree.rootRadius_pos 1) hmem hsub
    linarith
  · refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
    have hmem : witnessRightChild ∈ witnessPyramidTree.children 1 witnessRight := by
      rw [DampedCoverTree.mem_children_iff, witnessPyramidTree_coverSet_two,
        witnessPyramidTree_parent_one]
      simp only [↓reduceIte]
      exact ⟨Finset.mem_insert_self _ _, trivial⟩
    have hsub : Metric.ball witnessRightChild (levelRadius witnessPyramidTree.rootRadius 1 / 2) ⊆
        Metric.ball witnessRight (levelRadius witnessPyramidTree.rootRadius 1) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm, hr1] at hy ⊢
      calc ‖y - witnessRight‖
        _ = ‖(y - witnessRightChild) + (witnessRightChild - witnessRight)‖ := by
          rw [sub_add_sub_cancel]
        _ ≤ ‖y - witnessRightChild‖ + ‖witnessRightChild - witnessRight‖ := norm_add_le _ _
        _ = ‖y - witnessRightChild‖ + 1 := by
          rw [norm_sub_rev witnessRightChild witnessRight, norm_witnessRight_sub_witnessRightChild]
        _ < 2 / 2 + 1 := by linarith
        _ = 2 := by norm_num
    have hcf : (1 / 4 : ℝ) ≤ witnessPyramidTree.nodeCoveringFraction 1 witnessRight := by
      calc (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 := by norm_num
        _ ≤ witnessPyramidTree.nodeCoveringFraction 1 witnessRight :=
          coveringFraction_ge_two_pow_neg_of_ball_subset
            (levelRadius_pos witnessPyramidTree.rootRadius_pos 1) hmem hsub
    linarith

/-- Per-level landmark counts of `witnessPyramid`. -/
def witnessNumLandmarks : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 2

/-- Per-level landmark finsets of `witnessPyramid`. -/
noncomputable def witnessLandmarksFinset :
    ℕ → Finset (EuclideanSpace ℝ (Fin 2))
  | 0 => {witnessRoot}
  | _ + 1 => {witnessLeft, witnessRight}

/-- Per-level ordered landmark tuples of `witnessPyramid`. -/
noncomputable def witnessLandmarkVec :
    (l : ℕ) → Fin (witnessNumLandmarks l) → EuclideanSpace ℝ (Fin 2)
  | 0 => ![witnessRoot]
  | _ + 1 => ![witnessLeft, witnessRight]

/-- Concrete intended-domain non-vacuity witness `StreaMRAKPyramid 2` built on `witnessPyramidTree`
(augmenting `witnessTree` from `DampedCoverTree` with a level-2 child under `witnessRight`) with
`maxTrainedLevel = 1`, `numLandmarks 0 = 1`, `numLandmarks 1 = 2`, 2 training samples per level,
and ridge parameter `regParam = 1`. -/
noncomputable def witnessPyramid : StreaMRAKPyramid 2 where
  tree := witnessPyramidTree
  tree_wellFormed := witnessPyramidTree_isWellFormed
  maxTrainedLevel := 1
  numSamples := fun _ ↦ 2
  numSamples_pos := fun _ _ ↦ zero_lt_two
  trainX := fun _ ↦ ![witnessLeft, witnessRight]
  trainY := fun _ ↦ ![1, 1]
  numLandmarks := witnessNumLandmarks
  numLandmarks_pos := fun l _ ↦ by
    cases l with | zero => exact zero_lt_one | succ _ => exact zero_lt_two
  landmarksFinset := witnessLandmarksFinset
  landmarks_isLandmarkSet := fun l hl ↦ by
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · exact witnessPyramidTree_isLandmarkSet_zero
    · exact witnessPyramidTree_isLandmarkSet_one
  landmarkVec := witnessLandmarkVec
  landmarkVec_injective := fun l hl i j hij ↦ by
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · fin_cases i; fin_cases j; rfl
    · fin_cases i <;> fin_cases j
      exacts [rfl, False.elim (witnessLeft_ne_witnessRight' hij),
        False.elim (witnessLeft_ne_witnessRight' hij.symm), rfl]
  landmarkVec_range := fun l hl ↦ by
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · ext x; rw [Finset.mem_image]
      simp only [witnessLandmarkVec, witnessLandmarksFinset, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ by fin_cases a; exact ha.symm, fun h ↦ ⟨⟨0, zero_lt_one⟩, h.symm⟩⟩
    · ext x; rw [Finset.mem_image]
      simp only [witnessLandmarkVec, witnessLandmarksFinset, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ by fin_cases a; exacts [Or.inl ha.symm, Or.inr ha.symm],
        fun h ↦ h.elim (fun h₀ ↦ ⟨⟨0, zero_lt_two⟩, h₀.symm⟩) (fun h₁ ↦ ⟨⟨1, one_lt_two⟩, h₁.symm⟩)⟩
  regParam := 1
  regParam_pos := zero_lt_one

/-- Verification that `witnessPyramid` has a well-formed Damped Cover Tree, `maxTrainedLevel = 1`,
`numLandmarks 0 = 1`, `numLandmarks 1 = 2`, and strictly positive-definite landmark Gram and
FALKON normal-system matrices at every trained level. -/
theorem witnessPyramid_wellFormed_and_posDef :
    witnessPyramid.tree.IsWellFormed ∧
      witnessPyramid.maxTrainedLevel = 1 ∧
      witnessPyramid.numLandmarks 0 = 1 ∧
      witnessPyramid.numLandmarks 1 = 2 ∧
      (∀ l ≤ witnessPyramid.maxTrainedLevel,
        (krrKernelMatrix (gaussianLevelKernel witnessPyramid.tree.rootRadius l)
          (witnessPyramid.landmarkVec l)).PosDef) ∧
      (∀ l ≤ witnessPyramid.maxTrainedLevel,
        (falkonSystemMatrix (gaussianLevelKernel witnessPyramid.tree.rootRadius l)
          (witnessPyramid.trainX l) (witnessPyramid.landmarkVec l)
          witnessPyramid.regParam).PosDef) :=
  ⟨witnessPyramid.tree_wellFormed, rfl, rfl, rfl,
    fun _ hl ↦ witnessPyramid.landmarkKernelMatrix_posDef hl,
    fun _ hl ↦ witnessPyramid.falkonSystemMatrix_posDef hl⟩

end StreaMRAKAssembly

/-! ### 2. Coupon-Collector Analysis of DCT Damping -/

section CouponCollectorDCT

private lemma integral_trapezoid_linear (a : ℝ) (ha : 0 < a) :
    ∫ x in a..(a + 1), ((2 * a + 1) / (a * (a + 1)) - (a * (a + 1))⁻¹ * x) =
      1 / (2 * a) + 1 / (2 * (a + 1)) := by
  have ha1 : 0 < a + 1 := by linarith
  have hsub := intervalIntegral.integral_sub
    (a := a) (b := a + 1) (μ := MeasureTheory.volume)
    (f := fun _ : ℝ ↦ (2 * a + 1) / (a * (a + 1)))
    (g := fun x : ℝ ↦ (a * (a + 1))⁻¹ * x)
    intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) a (a + 1))
  rw [hsub, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id, smul_eq_mul]
  field_simp [ha.ne', ha1.ne']
  ring

private lemma log_add_half_add_inv_le_harmonic (m : ℕ) :
    Real.log ((m + 1 : ℕ) : ℝ) + 1 / 2 + 1 / (2 * ((m + 1 : ℕ) : ℝ)) ≤
      (harmonic (m + 1) : ℝ) := by
  induction m with
  | zero =>
    rw [harmonic_succ, harmonic_zero]
    norm_num
  | succ m ih =>
    set k : ℕ := m + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hab : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hint_inv : ∫ x in (k : ℝ)..((k : ℝ) + 1), x⁻¹ =
        Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      rw [integral_inv_of_pos hk_pos hk1_pos, Real.log_div hk1_pos.ne' hk_pos.ne']
    have hint_le : ∫ x in (k : ℝ)..((k : ℝ) + 1), x⁻¹ ≤
        ∫ x in (k : ℝ)..((k : ℝ) + 1),
          ((2 * (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1)) -
            ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * x) := by
      refine intervalIntegral.integral_mono_on hab ?_ ?_ fun x hx ↦ ?_
      · refine intervalIntegral.intervalIntegrable_inv (fun x hx ↦ ?_) continuousOn_id
        rw [Set.uIcc_of_le hab] at hx
        linarith [hx.1]
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · have hx_pos : 0 < x := by linarith [hx.1]
        have hden_pos : 0 < (k : ℝ) * ((k : ℝ) + 1) * x := by positivity
        have hquad : (k : ℝ) * ((k : ℝ) + 1) ≤ (2 * (k : ℝ) + 1 - x) * x := by
          nlinarith [hx.1, hx.2]
        calc x⁻¹
          _ = (k : ℝ) * ((k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1) * x) := by
            field_simp [hk_pos.ne', hk1_pos.ne', hx_pos.ne']
          _ ≤ (2 * (k : ℝ) + 1 - x) * x / ((k : ℝ) * ((k : ℝ) + 1) * x) :=
            div_le_div_of_nonneg_right hquad hden_pos.le
          _ = (2 * (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1)) -
              ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * x := by
            field_simp [hk_pos.ne', hk1_pos.ne', hx_pos.ne']
    have hlog_step : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤
        1 / (2 * (k : ℝ)) + 1 / (2 * ((k : ℝ) + 1)) := by
      rw [← hint_inv]
      exact hint_le.trans_eq (integral_trapezoid_linear (k : ℝ) hk_pos)
    have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      simp [k, Nat.cast_add]
    rw [hcast, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, hcast]
    have htwo : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = ((k : ℝ) + 1)⁻¹ := by
      field_simp [hk1_pos.ne']
      norm_num
    linarith

/-- Sharp trapezoid lower bound $\ln n + \tfrac{1}{2} \le H_n$ on the $n$-th harmonic number
for all $n \ge 1$. -/
theorem log_add_half_le_harmonic {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) + 1 / 2 ≤ (harmonic n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have h := log_add_half_add_inv_le_harmonic m
  have hpos : (0 : ℝ) ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
  linarith

/-- Expected total number of uniform i.i.d. trials to collect all elements of a finite nonempty
measurable space `S` equals $|S| H_{|S|}$. -/
theorem couponCollector_expected_trials_eq {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (x : S) :
    1 + ((ProbabilityTheory.Kernel.const S
      (ProbabilityTheory.uniformOn (Set.univ : Set S))).meanCoverTime x).toReal =
      (Fintype.card S : ℝ) * (harmonic (Fintype.card S) : ℝ) :=
  ProbabilityTheory.Kernel.one_add_toReal_const_uniformOn_meanCoverTime x

private lemma trials_lower_of_two_pow_le {k n : ℕ} (hlow : 2 ^ k ≤ n) :
    (2 : ℝ) ^ k * ((k : ℝ) * Real.log 2 + 1 / 2) ≤ (n : ℝ) * (harmonic n : ℝ) := by
  have hn1 : 1 ≤ n := Nat.one_le_two_pow.trans hlow
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h2pow_le : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hlow
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow 2 k]
    exact Real.log_le_log (by positivity) h2pow_le
  have hharm : (k : ℝ) * Real.log 2 + 1 / 2 ≤ (harmonic n : ℝ) := by
    linarith [log_add_half_le_harmonic hn1]
  have hfac : 0 ≤ (k : ℝ) * Real.log 2 + 1 / 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  exact mul_le_mul h2pow_le hharm hfac hn_pos.le

private lemma trials_upper_of_le_five_pow {k n : ℕ} (hn1 : 1 ≤ n) (hhigh : n ≤ 5 ^ k) :
    (n : ℝ) * (harmonic n : ℝ) ≤ (5 : ℝ) ^ k * ((k : ℝ) * Real.log 5 + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h5pow_ge : (n : ℝ) ≤ (5 : ℝ) ^ k := by exact_mod_cast hhigh
  have hlog : Real.log (n : ℝ) ≤ (k : ℝ) * Real.log 5 := by
    calc Real.log (n : ℝ)
      _ ≤ Real.log ((5 : ℝ) ^ k) := Real.log_le_log hn_pos h5pow_ge
      _ = (k : ℝ) * Real.log 5 := Real.log_pow 5 k
  have hharm : (harmonic n : ℝ) ≤ (k : ℝ) * Real.log 5 + 1 := by
    linarith [harmonic_le_one_add_log n]
  have hharm_nonneg : (0 : ℝ) ≤ (harmonic n : ℝ) := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    linarith [log_add_half_le_harmonic hn1]
  exact mul_le_mul h5pow_ge hharm hharm_nonneg (by positivity)

/-- Single-node coupon-collector trial bounds in terms of the local doubling dimension `dd`:
when $1 \le \mathrm{dd}$ and $2^{\mathrm{dd} - 1} \le c_d \le 5^{\mathrm{dd}}$,
$$2^{\mathrm{dd} - 1}\bigl((\mathrm{dd} - 1)\ln 2 + \tfrac{1}{2}\bigr) \le c_d H_{c_d} \le
5^{\mathrm{dd}}(\mathrm{dd} \ln 5 + 1).$$ -/
theorem dct_node_trials_bounds (dd c_d : ℕ) (hdd : 1 ≤ dd)
    (hlow : 2 ^ (dd - 1) ≤ c_d) (hhigh : c_d ≤ 5 ^ dd) :
    (2 : ℝ) ^ (dd - 1) * (((dd : ℝ) - 1) * Real.log 2 + 1 / 2) ≤
      (c_d : ℝ) * (harmonic c_d : ℝ) ∧
    (c_d : ℝ) * (harmonic c_d : ℝ) ≤
      (5 : ℝ) ^ dd * ((dd : ℝ) * Real.log 5 + 1) := by
  have hsub : ((dd - 1 : ℕ) : ℝ) = (dd : ℝ) - 1 := by rw [Nat.cast_sub hdd, Nat.cast_one]
  exact ⟨hsub ▸ trials_lower_of_two_pow_le hlow,
    trials_upper_of_le_five_pow (Nat.one_le_two_pow.trans hlow) hhigh⟩

/-- Single-node coupon-collector expected trial bounds expressed directly in terms of the uniform
Markov chain `Kernel.const (Fin c_d) (uniformOn Set.univ)` on `Fin c_d`. -/
theorem dct_node_couponCollector_bounds (dd c_d : ℕ) [NeZero c_d] (hdd : 1 ≤ dd)
    (hlow : 2 ^ (dd - 1) ≤ c_d) (hhigh : c_d ≤ 5 ^ dd) (x : Fin c_d) :
    (2 : ℝ) ^ (dd - 1) * (((dd : ℝ) - 1) * Real.log 2 + 1 / 2) ≤
      1 + ((ProbabilityTheory.Kernel.const (Fin c_d)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin c_d)))).meanCoverTime x).toReal ∧
    1 + ((ProbabilityTheory.Kernel.const (Fin c_d)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin c_d)))).meanCoverTime x).toReal ≤
      (5 : ℝ) ^ dd * ((dd : ℝ) * Real.log 5 + 1) := by
  rw [couponCollector_expected_trials_eq x, Fintype.card_fin]
  exact dct_node_trials_bounds dd c_d hdd hlow hhigh

/-- Level-`l` coupon-collector trial bounds in terms of level `l` and doubling dimension `dd`:
when $1 \le \mathrm{dd}$ and $2^{l(\mathrm{dd} - 1)} \le N_l \le 5^{l\,\mathrm{dd}}$,
$$2^{l(\mathrm{dd} - 1)}\bigl(l(\mathrm{dd} - 1)\ln 2 + \tfrac{1}{2}\bigr) \le N_l H_{N_l} \le
5^{l\,\mathrm{dd}}(l\,\mathrm{dd} \ln 5 + 1).$$ -/
theorem dct_level_trials_bounds (l dd N_l : ℕ) (hdd : 1 ≤ dd)
    (hlow : 2 ^ (l * (dd - 1)) ≤ N_l) (hhigh : N_l ≤ 5 ^ (l * dd)) :
    (2 : ℝ) ^ (l * (dd - 1)) * (((l : ℝ) * ((dd : ℝ) - 1)) * Real.log 2 + 1 / 2) ≤
      (N_l : ℝ) * (harmonic N_l : ℝ) ∧
    (N_l : ℝ) * (harmonic N_l : ℝ) ≤
      (5 : ℝ) ^ (l * dd) * (((l : ℝ) * (dd : ℝ)) * Real.log 5 + 1) := by
  have h1 : ((l * (dd - 1) : ℕ) : ℝ) = (l : ℝ) * ((dd : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hdd, Nat.cast_one]
  have h2 : ((l * dd : ℕ) : ℝ) = (l : ℝ) * (dd : ℝ) := Nat.cast_mul l dd
  exact ⟨h1 ▸ trials_lower_of_two_pow_le hlow,
    h2 ▸ trials_upper_of_le_five_pow (Nat.one_le_two_pow.trans hlow) hhigh⟩

/-- Level-`l` coupon-collector expected trial bounds expressed directly in terms of the uniform
Markov chain on `Fin N_l`. -/
theorem dct_level_couponCollector_bounds (l dd N_l : ℕ) [NeZero N_l] (hdd : 1 ≤ dd)
    (hlow : 2 ^ (l * (dd - 1)) ≤ N_l) (hhigh : N_l ≤ 5 ^ (l * dd)) (x : Fin N_l) :
    (2 : ℝ) ^ (l * (dd - 1)) * (((l : ℝ) * ((dd : ℝ) - 1)) * Real.log 2 + 1 / 2) ≤
      1 + ((ProbabilityTheory.Kernel.const (Fin N_l)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N_l)))).meanCoverTime x).toReal ∧
    1 + ((ProbabilityTheory.Kernel.const (Fin N_l)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N_l)))).meanCoverTime x).toReal ≤
      (5 : ℝ) ^ (l * dd) * (((l : ℝ) * (dd : ℝ)) * Real.log 5 + 1) := by
  rw [couponCollector_expected_trials_eq x, Fintype.card_fin]
  exact dct_level_trials_bounds l dd N_l hdd hlow hhigh

/-- Unconditional single-node geometric coupon-collector sandwich across all dimensions `D`: for
any nonempty `(r / 2)`-separated subset `S` of `Metric.ball x_p r` (`r > 0`) in
`EuclideanSpace ℝ (Fin D)` with `dd = pointDoublingDim S r`,
$$2^{\mathrm{dd} - 1}\bigl((\mathrm{dd} - 1)\ln 2 + \tfrac{1}{2}\bigr) \le |S| H_{|S|} \le
5^D(D \ln 5 + 1).$$ -/
theorem dct_node_trials_ambient_bounds (D : ℕ) (x_p : EuclideanSpace ℝ (Fin D)) {r : ℝ}
    (hr : 0 < r) {S : Finset (EuclideanSpace ℝ (Fin D))} (hS : S.Nonempty)
    (hball : ∀ y ∈ S, y ∈ Metric.ball x_p r)
    (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → r / 2 ≤ ‖y - z‖) :
    let dd := pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin D))) r
    (2 : ℝ) ^ ((dd : ℝ) - 1) * (((dd : ℝ) - 1) * Real.log 2 + 1 / 2) ≤
      (S.card : ℝ) * (harmonic S.card : ℝ) ∧
    (S.card : ℝ) * (harmonic S.card : ℝ) ≤
      (5 : ℝ) ^ D * ((D : ℝ) * Real.log 5 + 1) := by
  intro dd
  have hdd_nonneg : 0 ≤ dd := pointDoublingDim_nonneg (Finset.coe_nonempty.mpr hS) hr
    (fun x _ ↦ exists_isBallCover_euclidean D _ x hr)
  refine ⟨?_, trials_upper_of_le_five_pow hS.card_pos
    (card_le_five_pow_dim_of_half_separated_in_ball D x_p hr hball hsep)⟩
  rcases eq_or_lt_of_le hdd_nonneg with hdd0 | hdd_pos
  · rw [← hdd0, Int.cast_zero]
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le zero_lt_two]
      have hexp := Real.add_one_le_exp (-1 / 2 : ℝ)
      have hmul := Real.exp_add (1 / 2 : ℝ) (-1 / 2)
      norm_num at hexp hmul
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlhs : (2 : ℝ) ^ ((0 : ℝ) - 1) * (((0 : ℝ) - 1) * Real.log 2 + 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hharm_pos : (0 : ℝ) ≤ (harmonic S.card : ℝ) := by
      have : 0 ≤ Real.log (S.card : ℝ) := Real.log_nonneg (by exact_mod_cast hS.card_pos)
      linarith [log_add_half_le_harmonic hS.card_pos]
    exact hlhs.trans (mul_nonneg (Nat.cast_nonneg _) hharm_pos)
  · have htoNat : 1 ≤ dd.toNat := by omega
    have hcast : ((dd.toNat : ℤ) : ℝ) = (dd : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdd_nonneg
    have heq : ((dd.toNat - 1 : ℕ) : ℝ) = (dd : ℝ) - 1 := by
      rw [Nat.cast_sub htoNat, Nat.cast_one, ← hcast, Int.cast_natCast]
    rw [← heq, Real.rpow_natCast]
    exact trials_lower_of_two_pow_le (two_pow_pointDoublingDim_sub_one_le_card D hS hr).2

/-- End-to-end 1-dimensional geometric coupon-collector bound: for an `(r / 2)`-separated full
open-ball cover `S` of `Metric.ball x_p r` in `EuclideanSpace ℝ (Fin 1)`, `S.card * harmonic S.card`
satisfies the single-node coupon-collector sandwich with `dd = (pointDoublingDim S r).toNat`. -/
theorem dct_node_trials_bounds_of_separated_dim_one (x_p : EuclideanSpace ℝ (Fin 1)) {r : ℝ}
    (hr : 0 < r) {S : Finset (EuclideanSpace ℝ (Fin 1))}
    (hball : ∀ y ∈ S, y ∈ Metric.ball x_p r)
    (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → r / 2 ≤ ‖y - z‖)
    (hcov : Metric.ball x_p r ⊆ ⋃ y ∈ S, Metric.ball y (r / 2)) :
    let dd := (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) r).toNat
    (2 : ℝ) ^ (dd - 1) * (((dd : ℝ) - 1) * Real.log 2 + 1 / 2) ≤
      (S.card : ℝ) * (harmonic S.card : ℝ) ∧
    (S.card : ℝ) * (harmonic S.card : ℝ) ≤
      (5 : ℝ) ^ dd * ((dd : ℝ) * Real.log 5 + 1) := by
  have hS_ne : S.Nonempty := by
    obtain ⟨y₀, hy₀, _⟩ := Set.mem_iUnion₂.mp (hcov (Metric.mem_ball_self hr))
    exact ⟨y₀, hy₀⟩
  obtain ⟨hdd, h5⟩ := card_le_five_pow_doublingDim_dim_one x_p hr hball hsep hcov
  exact dct_node_trials_bounds _ S.card hdd
    (two_pow_pointDoublingDim_sub_one_le_card 1 hS_ne hr).2 h5

/-- **Counterexample to the `5^dd` cardinality and coupon-collector upper bounds under unit
covering fraction**: for `D = 1`, `x_p = 0`, `r = 1`, and `S = {-1/2, 1/2} ⊂ B(0, 1)`, `S` is
strictly `(r / 2)`-separated and achieves exact volume covering fraction
`coveringFraction 1 1 x_p S = 1`, yet `pointDoublingDim S 1 = 0`, `5 ^ 0 < S.card`, and
`5 ^ 0 * (0 * ln 5 + 1) = 1 < 3 = |S| H_{|S|}`. -/
theorem lemma_c1_coveringFraction_counterexample :
    let x_p : EuclideanSpace ℝ (Fin 1) := 0
    let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ))
    let p₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let S : Finset (EuclideanSpace ℝ (Fin 1)) := {p₁, p₂}
    (∀ y ∈ S, y ∈ Metric.ball x_p 1) ∧
    (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (1 : ℝ) / 2 < ‖y - z‖) ∧
    coveringFraction 1 1 x_p S = 1 ∧
    pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) 1 = 0 ∧
    5 ^ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) 1).toNat < S.card ∧
    (5 : ℝ) ^ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) 1).toNat *
      (((pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) 1).toNat : ℝ) * Real.log 5 + 1) <
      (S.card : ℝ) * (harmonic S.card : ℝ) := by
  intro x_p p₁ p₂ S
  obtain ⟨hball, hsep, hvol_zero, _, _, hddim, hlt_card⟩ := lemma_c1_counterexample_dim_one
  have hp12_ne : p₁ ≠ p₂ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    dsimp only [p₁, p₂] at h0; norm_num at h0
  have hcard : S.card = 2 := by simp [S, hp12_ne]
  have hcf : coveringFraction 1 1 x_p S = 1 := by
    rw [coveringFraction_def]
    let A := Metric.ball x_p 1 ∩ ⋃ c ∈ S, Metric.ball c ((1 : ℝ) / 2)
    let B := Metric.ball x_p 1 \ ⋃ c ∈ S, Metric.ball c ((1 : ℝ) / 2)
    have hmeq : MeasureTheory.volume A = MeasureTheory.volume (Metric.ball x_p 1) := by
      refine le_antisymm (MeasureTheory.measure_mono Set.inter_subset_left) ?_
      calc MeasureTheory.volume (Metric.ball x_p 1)
        _ = MeasureTheory.volume (A ∪ B) := by rw [Set.inter_union_sdiff]
        _ ≤ MeasureTheory.volume A + MeasureTheory.volume B := MeasureTheory.measure_union_le A B
        _ = MeasureTheory.volume A := by rw [hvol_zero, add_zero]
    have hv_pos : 0 < (MeasureTheory.volume (Metric.ball x_p 1)).toReal :=
      ENNReal.toReal_pos
        (Metric.isOpen_ball.measure_pos MeasureTheory.volume
          (Metric.nonempty_ball.mpr zero_lt_one)).ne'
        MeasureTheory.measure_ball_lt_top.ne
    change (MeasureTheory.volume A).toReal /
      (MeasureTheory.volume (Metric.ball x_p 1)).toReal = 1
    rw [hmeq]; exact div_self hv_pos.ne'
  refine ⟨hball, hsep, hcf, hddim, hlt_card, ?_⟩
  rw [hddim, hcard]; norm_num [harmonic_succ, harmonic_zero]

end CouponCollectorDCT

end Papers.arxiv_2108_10411
