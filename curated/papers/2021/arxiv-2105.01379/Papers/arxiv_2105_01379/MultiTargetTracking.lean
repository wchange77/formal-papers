module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiqi Liu, Xiaojing Shen, Zhiguo Wang,
   Fanqin Meng, Junfeng Wang, Pramod, Varshney, "Randomized Multiple Model Multiple Hypothesis
   Tracking", arXiv:2105.01379 (v1), https://arxiv.org/abs/2105.01379. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import Papers.arxiv_2105_01379.RandomCoeffKalman

/-!
# Multi-Target Randomized Filtering, Block-Diagonal Decoupling, and Kinematic Models

This module formalizes the multi-target randomized measurement and dynamic state equations
(Sections 3.2–3.4), the block-diagonal innovation covariance pseudoinverse decoupling and cubic
inversion complexity bounds for unshared and shared measurements (Corollary 1 and Appendix D), the
four-dimensional constant-velocity (CV) and coordinated-turn (CT) kinematic tracking models and IMM
Markov mode transition matrices (Section 4), and concrete intended-domain benchmark instantiations
from *Randomized Multiple Model Multiple Hypothesis Tracking* (`arXiv:2105.01379v1`).

## Main declarations

- `Papers.arxiv_2105_01379.singleTargetMeasRealization`,
  `Papers.arxiv_2105_01379.targetMeasMatrixOption`,
  `Papers.arxiv_2105_01379.meanTargetMeasMatrix`,
  `Papers.arxiv_2105_01379.meanStackedMeasMatrix`,
  `Papers.arxiv_2105_01379.targetEffectiveMeasCov`,
  `Papers.arxiv_2105_01379.multiTargetEffectiveMeasCov`,
  `Papers.arxiv_2105_01379.meanMultiTargetStateMatrix`,
  `Papers.arxiv_2105_01379.multiTargetEffectiveProcessCov`,
  `Papers.arxiv_2105_01379.blockDiagRect_transition_spread_eq`,
  `Papers.arxiv_2105_01379.rcmkfPredCov_blockDiagRect`: multi-target randomized measurement
  and dynamic state equations and block-diagonal predicted covariance propagation.
- `Papers.arxiv_2105_01379.pinv_fromBlocks_zero`,
  `Papers.arxiv_2105_01379.pinv_blockDiagRect`,
  `Papers.arxiv_2105_01379.rcmkfInnovCov_partitioned_eq`,
  `Papers.arxiv_2105_01379.pinv_partitionedInnovCov`,
  `Papers.arxiv_2105_01379.blockInversionComplexity_le_fullInversionComplexity`,
  `Papers.arxiv_2105_01379.blockInversionComplexity_lt_fullInversionComplexity`: Corollary 1 and
  Appendix D block-diagonal innovation covariance pseudoinverse decoupling and complexity bounds.
- `Papers.arxiv_2105_01379.kinematicMeasMatrix`,
  `Papers.arxiv_2105_01379.cvTransitionMatrix`,
  `Papers.arxiv_2105_01379.ctTransitionMatrix`,
  `Papers.arxiv_2105_01379.processNoiseCov`,
  `Papers.arxiv_2105_01379.processNoiseCovPrinted`,
  `Papers.arxiv_2105_01379.immTransitionP1`, `Papers.arxiv_2105_01379.immTransitionP2`,
  `Papers.arxiv_2105_01379.immTransitionP3`,
  `Papers.arxiv_2105_01379.immTransitionP1_mem_rowStochastic`,
  `Papers.arxiv_2105_01379.immTransitionP2_mem_rowStochastic`,
  `Papers.arxiv_2105_01379.immTransitionP3_mem_rowStochastic`: 4D CV/CT kinematic models and IMM
  Markov mode transition matrices.
- `Papers.arxiv_2105_01379.benchmark_proposition1_optimality`,
  `Papers.arxiv_2105_01379.benchmark_corollary1_two_target_decoupling`: concrete intended-domain
  4D CV/CT multi-target benchmark instantiations.

## Source correspondence

- Sections 3.2–3.4 (``–``), Corollary 1 (``), and
  Appendix D (``).
- Section 4 (``, ``).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_01379

open Matrix BigOperators

/-! ### Sections 3.2–3.4: Multi-Target Randomized Measurement and Dynamic Model Equations -/

section MultiTargetRandomized

variable {T R1 S1 n m : Type*}

/-- Elementary block-column measurement matrix realization `\mathbf{E}_{R_1, r_1} ⊗ \mathbf{H}`. -/
def singleTargetMeasRealization [DecidableEq R1] (H : Matrix m n ℝ) (r1 : R1) :
    Matrix (R1 × m) n ℝ := Matrix.of fun rm j ↦ if rm.1 = r1 then H rm.2 j else 0
/-- Definitional expansion of `singleTargetMeasRealization`. -/
theorem singleTargetMeasRealization_def [DecidableEq R1] (H : Matrix m n ℝ) (r1 : R1) :
    singleTargetMeasRealization H r1 =
      Matrix.of (fun rm j ↦ if rm.1 = r1 then H rm.2 j else 0) := rfl
/-- Entrywise evaluation of `singleTargetMeasRealization`. -/
@[simp, grind =] theorem singleTargetMeasRealization_apply [DecidableEq R1]
    (H : Matrix m n ℝ) (r1 r : R1) (i : m) (j : n) :
    singleTargetMeasRealization H r1 (r, i) j = if r = r1 then H i j else 0 := rfl

/-- Option-indexed measurement matrix realization `\mathbf{h}_{k+1}^{\tau, r_1}` for target `τ`. -/
def targetMeasMatrixOption [DecidableEq R1] (H : Matrix m n ℝ) :
    Option R1 → Matrix (R1 × m) n ℝ
  | none => 0
  | some r1 => singleTargetMeasRealization H r1
/-- Evaluation of `targetMeasMatrixOption` at `none`. -/
@[simp, grind =] theorem targetMeasMatrixOption_none [DecidableEq R1] (H : Matrix m n ℝ) :
    targetMeasMatrixOption H (none : Option R1) = 0 := rfl
/-- Evaluation of `targetMeasMatrixOption` at `some r1`. -/
@[simp, grind =] theorem targetMeasMatrixOption_some [DecidableEq R1]
    (H : Matrix m n ℝ) (r1 : R1) :
    targetMeasMatrixOption H (some r1) = singleTargetMeasRealization H r1 := rfl

/-- Mean measurement matrix `\bar{\mathbf{h}}_{k+1}^\tau` for target `τ`. -/
def meanTargetMeasMatrix [Fintype R1] [DecidableEq R1]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (τ : T) : Matrix (R1 × m) n ℝ :=
  ∑ rOpt : Option R1, Ph τ rOpt • targetMeasMatrixOption H rOpt
/-- Definitional expansion of `meanTargetMeasMatrix`. -/
@[simp, grind =] theorem meanTargetMeasMatrix_def [Fintype R1] [DecidableEq R1]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (τ : T) :
    meanTargetMeasMatrix H Ph τ =
      ∑ rOpt : Option R1, Ph τ rOpt • targetMeasMatrixOption H rOpt := rfl

/-- Analytical mean measurement matrix formula for target `τ` summing over valid measurements. -/
theorem meanTargetMeasMatrix_eq_sum_valid [Fintype R1] [DecidableEq R1]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (τ : T) :
    meanTargetMeasMatrix H Ph τ =
      ∑ r1 : R1, Ph τ (some r1) • singleTargetMeasRealization H r1 := by
  simp [meanTargetMeasMatrix_def, Fintype.sum_option]

/-- Entrywise evaluation of `meanTargetMeasMatrix`. -/
@[simp, grind =] theorem meanTargetMeasMatrix_apply [Fintype R1] [DecidableEq R1]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (τ : T) (r1 : R1) (i : m) (j : n) :
    meanTargetMeasMatrix H Ph τ (r1, i) j = Ph τ (some r1) * H i j := by
  rw [meanTargetMeasMatrix_eq_sum_valid]
  simp [Matrix.sum_apply, singleTargetMeasRealization_apply]

/-- Stacked multi-target measurement matrix `\mathbf{h}_{k+1} = [\mathbf{h}_{k+1}^1, \dots]`. -/
def stackedMeasMatrix (hTarget : T → Matrix (R1 × m) n ℝ) : Matrix (R1 × m) (T × n) ℝ :=
  Matrix.of fun rm τj ↦ hTarget τj.1 rm τj.2
/-- Definitional expansion of `stackedMeasMatrix`. -/
theorem stackedMeasMatrix_def (hTarget : T → Matrix (R1 × m) n ℝ) :
    stackedMeasMatrix hTarget = Matrix.of (fun rm τj ↦ hTarget τj.1 rm τj.2) := rfl
/-- Entrywise evaluation of `stackedMeasMatrix`. -/
@[simp, grind =] theorem stackedMeasMatrix_apply
    (hTarget : T → Matrix (R1 × m) n ℝ) (r1 : R1) (i : m) (τ : T) (j : n) :
    stackedMeasMatrix hTarget (r1, i) (τ, j) = hTarget τ (r1, i) j := rfl

/-- Mean stacked multi-target measurement matrix `\bar{\mathbf{h}}_{k+1}`. -/
def meanStackedMeasMatrix [Fintype R1] [DecidableEq R1]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) : Matrix (R1 × m) (T × n) ℝ :=
  stackedMeasMatrix (meanTargetMeasMatrix H Ph)
/-- Definitional expansion of `meanStackedMeasMatrix`. -/
@[simp, grind =] theorem meanStackedMeasMatrix_def [Fintype R1] [DecidableEq R1]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) :
    meanStackedMeasMatrix H Ph = stackedMeasMatrix (meanTargetMeasMatrix H Ph) := rfl
/-- Entrywise evaluation of `meanStackedMeasMatrix`. -/
@[simp, grind =] theorem meanStackedMeasMatrix_apply [Fintype R1] [DecidableEq R1]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (r1 : R1) (i : m) (τ : T) (j : n) :
    meanStackedMeasMatrix H Ph (r1, i) (τ, j) = Ph τ (some r1) * H i j := by
  simp [meanStackedMeasMatrix_def]

/-- Elementary measurement noise block for option-indexed measurement `rOpt : Option R1`. -/
def measNoiseBlock [DecidableEq R1] (Rk : R1 → Matrix m m ℝ) :
    Option R1 → Matrix (R1 × m) (R1 × m) ℝ
  | none => 0
  | some r1 => Matrix.of fun rm rm' ↦
      if rm.1 = r1 ∧ rm'.1 = r1 then Rk r1 rm.2 rm'.2 else 0
/-- Evaluation of `measNoiseBlock` at `none`. -/
@[simp, grind =] theorem measNoiseBlock_none [DecidableEq R1] (Rk : R1 → Matrix m m ℝ) :
    measNoiseBlock Rk (none : Option R1) = 0 := rfl
/-- Evaluation of `measNoiseBlock` at `some r1`. -/
@[simp, grind =] theorem measNoiseBlock_some_apply [DecidableEq R1]
    (Rk : R1 → Matrix m m ℝ) (r1 r r' : R1) (i j : m) :
    measNoiseBlock Rk (some r1) (r, i) (r', j) =
      if r = r1 ∧ r' = r1 then Rk r1 i j else 0 := rfl

/-- Analytical per-target effective measurement noise covariance contribution. -/
def targetEffectiveMeasCov [Fintype R1] [DecidableEq R1] [Fintype n]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (Rk : R1 → Matrix m m ℝ)
    (ExxTarget : T → Matrix n n ℝ) (τ : T) : Matrix (R1 × m) (R1 × m) ℝ :=
  ∑ rOpt : Option R1, Ph τ rOpt •
    ((targetMeasMatrixOption H rOpt - meanTargetMeasMatrix H Ph τ) * ExxTarget τ *
        (targetMeasMatrixOption H rOpt - meanTargetMeasMatrix H Ph τ)ᵀ +
      measNoiseBlock Rk rOpt)
/-- Definitional expansion of `targetEffectiveMeasCov`. -/
@[simp, grind =] theorem targetEffectiveMeasCov_def [Fintype R1] [DecidableEq R1] [Fintype n]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (Rk : R1 → Matrix m m ℝ)
    (ExxTarget : T → Matrix n n ℝ) (τ : T) :
    targetEffectiveMeasCov H Ph Rk ExxTarget τ =
      ∑ rOpt : Option R1, Ph τ rOpt •
        ((targetMeasMatrixOption H rOpt - meanTargetMeasMatrix H Ph τ) * ExxTarget τ *
            (targetMeasMatrixOption H rOpt - meanTargetMeasMatrix H Ph τ)ᵀ +
          measNoiseBlock Rk rOpt) := rfl

/-- Analytical multi-target effective measurement noise covariance decomposition
`\widetilde{\mathbf{R}}_{k+1} = ∑_{\tau=1}^T (\widetilde{\mathbf{R}}_{k+1})_{(\tau)}`. -/
def multiTargetEffectiveMeasCov [Fintype T] [Fintype R1] [DecidableEq R1] [Fintype n]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (Rk : R1 → Matrix m m ℝ)
    (ExxTarget : T → Matrix n n ℝ) : Matrix (R1 × m) (R1 × m) ℝ :=
  ∑ τ : T, targetEffectiveMeasCov H Ph Rk ExxTarget τ
/-- Definitional expansion of `multiTargetEffectiveMeasCov`. -/
@[simp, grind =] theorem multiTargetEffectiveMeasCov_def
    [Fintype T] [Fintype R1] [DecidableEq R1] [Fintype n]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (Rk : R1 → Matrix m m ℝ)
    (ExxTarget : T → Matrix n n ℝ) :
    multiTargetEffectiveMeasCov H Ph Rk ExxTarget =
      ∑ τ : T, targetEffectiveMeasCov H Ph Rk ExxTarget τ := rfl

/-- Under deterministic association `Ph τ (some r1) = 1`, `meanTargetMeasMatrix` equals
`singleTargetMeasRealization H r1`. -/
theorem meanTargetMeasMatrix_of_deterministic [Fintype R1] [DecidableEq R1]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (τ : T) (r1 : R1)
    (h1 : Ph τ (some r1) = 1) (h0 : ∀ rOpt, rOpt ≠ some r1 → Ph τ rOpt = 0) :
    meanTargetMeasMatrix H Ph τ = singleTargetMeasRealization H r1 := by
  rw [meanTargetMeasMatrix_def, Finset.sum_eq_single (some r1)]
  · rw [h1, one_smul, targetMeasMatrixOption_some]
  · intro rOpt _ hr; rw [h0 rOpt hr, zero_smul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Under deterministic association `Ph τ (some r1) = 1`, the random measurement spread vanishes
and `targetEffectiveMeasCov` reduces to `measNoiseBlock Rk (some r1)`. -/
theorem targetEffectiveMeasCov_of_deterministic [Fintype R1] [DecidableEq R1] [Fintype n]
    (H : Matrix m n ℝ) (Ph : T → Option R1 → ℝ) (Rk : R1 → Matrix m m ℝ)
    (ExxTarget : T → Matrix n n ℝ) (τ : T) (r1 : R1)
    (h1 : Ph τ (some r1) = 1) (h0 : ∀ rOpt, rOpt ≠ some r1 → Ph τ rOpt = 0) :
    targetEffectiveMeasCov H Ph Rk ExxTarget τ = measNoiseBlock Rk (some r1) := by
  rw [targetEffectiveMeasCov_def, Finset.sum_eq_single (some r1)]
  · rw [meanTargetMeasMatrix_of_deterministic H Ph τ r1 h1 h0, targetMeasMatrixOption_some,
      sub_self, Matrix.zero_mul, Matrix.zero_mul, zero_add, h1, one_smul]
  · intro rOpt _ hr; rw [h0 rOpt hr, zero_smul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Mean state transition matrix `\bar{\mathbf{f}}_k^\tau` for target `τ`. -/
def meanTargetStateMatrix [Fintype S1] (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) (τ : T) :
    Matrix n n ℝ := meanStateMatrix (Pf τ) Fk
/-- Definitional expansion of `meanTargetStateMatrix`. -/
@[simp, grind =] theorem meanTargetStateMatrix_def [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) (τ : T) :
    meanTargetStateMatrix Pf Fk τ = ∑ s1 : S1, Pf τ s1 • Fk s1 := rfl

/-- Multi-target block-diagonal mean state transition matrix `\overline{\mathbf{F}}_k`. -/
def meanMultiTargetStateMatrix [DecidableEq T] [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) : Matrix (T × n) (T × n) ℝ :=
  Matrix.blockDiagRect (meanTargetStateMatrix Pf Fk)
/-- Definitional expansion of `meanMultiTargetStateMatrix`. -/
@[simp, grind =] theorem meanMultiTargetStateMatrix_def [DecidableEq T] [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) :
    meanMultiTargetStateMatrix Pf Fk = Matrix.blockDiagRect (meanTargetStateMatrix Pf Fk) := rfl

/-- Per-target effective process noise covariance `\widetilde{\mathbf{Q}}_k^\tau` for target `τ`. -/
def targetEffectiveProcessCov [Fintype n] [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) (Qk : S1 → Matrix n n ℝ)
    (ExxTarget : T → Matrix n n ℝ) (τ : T) : Matrix n n ℝ :=
  ∑ s1 : S1, Pf τ s1 •
    ((Fk s1 - meanTargetStateMatrix Pf Fk τ) * ExxTarget τ *
        (Fk s1 - meanTargetStateMatrix Pf Fk τ)ᵀ + Qk s1)
/-- Definitional expansion of `targetEffectiveProcessCov`. -/
@[simp, grind =] theorem targetEffectiveProcessCov_def [Fintype n] [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) (Qk : S1 → Matrix n n ℝ)
    (ExxTarget : T → Matrix n n ℝ) (τ : T) :
    targetEffectiveProcessCov Pf Fk Qk ExxTarget τ =
      ∑ s1 : S1, Pf τ s1 •
        ((Fk s1 - meanTargetStateMatrix Pf Fk τ) * ExxTarget τ *
            (Fk s1 - meanTargetStateMatrix Pf Fk τ)ᵀ + Qk s1) := rfl

/-- `targetEffectiveProcessCov` for target `τ` coincides with `effectiveProcessCov`. -/
theorem targetEffectiveProcessCov_eq_effectiveProcessCov [Fintype n] [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) (Qk : S1 → Matrix n n ℝ)
    (ExxTarget : T → Matrix n n ℝ) (τ : T) :
    targetEffectiveProcessCov Pf Fk Qk ExxTarget τ =
      effectiveProcessCov (Pf τ) Fk Qk (ExxTarget τ) := by
  simp only [targetEffectiveProcessCov_def, effectiveProcessCov_def, tildeStateMatrix_def,
    meanTargetStateMatrix_def, meanStateMatrix_def, add_comm]

/-- Block-diagonal multi-target effective process noise covariance `\widetilde{\mathbf{Q}}_k`. -/
def multiTargetEffectiveProcessCov [DecidableEq T] [Fintype n] [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) (Qk : S1 → Matrix n n ℝ)
    (ExxTarget : T → Matrix n n ℝ) : Matrix (T × n) (T × n) ℝ :=
  Matrix.blockDiagRect (targetEffectiveProcessCov Pf Fk Qk ExxTarget)
/-- Definitional expansion of `multiTargetEffectiveProcessCov`. -/
@[simp, grind =] theorem multiTargetEffectiveProcessCov_def
    [DecidableEq T] [Fintype n] [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) (Qk : S1 → Matrix n n ℝ)
    (ExxTarget : T → Matrix n n ℝ) :
    multiTargetEffectiveProcessCov Pf Fk Qk ExxTarget =
      Matrix.blockDiagRect (targetEffectiveProcessCov Pf Fk Qk ExxTarget) := rfl

/-- Block-diagonal decoupling of the multi-target transition spread for any `sTuple : T → S1`. -/
theorem blockDiagRect_transition_spread_eq [Fintype T] [DecidableEq T] [Fintype n] [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) (ExxTarget : T → Matrix n n ℝ)
    (sTuple : T → S1) :
    (Matrix.blockDiagRect (fun τ ↦ Fk (sTuple τ)) - meanMultiTargetStateMatrix Pf Fk) *
        Matrix.blockDiagRect ExxTarget *
        (Matrix.blockDiagRect (fun τ ↦ Fk (sTuple τ)) - meanMultiTargetStateMatrix Pf Fk)ᵀ =
      Matrix.blockDiagRect (fun τ ↦
        (Fk (sTuple τ) - meanTargetStateMatrix Pf Fk τ) * ExxTarget τ *
          (Fk (sTuple τ) - meanTargetStateMatrix Pf Fk τ)ᵀ) := by
  rw [meanMultiTargetStateMatrix_def, ← Matrix.blockDiagRect_sub, Matrix.blockDiagRect_transpose,
    Matrix.blockDiagRect_mul, Matrix.blockDiagRect_mul]

/-- Block-diagonal propagation of the multi-target predicted error covariance `\mathbf{P}_{k+1|k}`.
-/
theorem rcmkfPredCov_blockDiagRect [Fintype T] [DecidableEq T] [Fintype n] [Fintype S1]
    (Pf : T → S1 → ℝ) (Fk : S1 → Matrix n n ℝ) (Qk : S1 → Matrix n n ℝ)
    (PTarget ExxTarget : T → Matrix n n ℝ) :
    rcmkfPredCov (meanMultiTargetStateMatrix Pf Fk) (Matrix.blockDiagRect PTarget)
        (multiTargetEffectiveProcessCov Pf Fk Qk ExxTarget) =
      Matrix.blockDiagRect (fun τ ↦
        rcmkfPredCov (meanTargetStateMatrix Pf Fk τ) (PTarget τ)
          (targetEffectiveProcessCov Pf Fk Qk ExxTarget τ)) := by
  simp only [rcmkfPredCov_def, meanMultiTargetStateMatrix_def, multiTargetEffectiveProcessCov_def,
    Matrix.blockDiagRect_transpose, Matrix.blockDiagRect_mul, ← Matrix.blockDiagRect_add]

end MultiTargetRandomized

/-! ### Section 3.4 & Appendix D: Corollary 1 Block-Diagonal Decoupling & Complexity -/

section Corollary1Decoupling

variable {U Sh n m : Type*}

/-- The Moore–Penrose pseudoinverse of `fromBlocks D 0 0 B` is `fromBlocks D.pinv 0 0 B.pinv`. -/
theorem pinv_fromBlocks_zero {α β : Type*} [Fintype α] [Fintype β]
    (D : Matrix α α ℝ) (B : Matrix β β ℝ) :
    (fromBlocks D 0 0 B).pinv = fromBlocks D.pinv 0 0 B.pinv := by
  refine (pinv_eq_iff_isMoorePenroseInverse).mpr ?_
  rw [isMoorePenroseInverse_iff]
  have h1 : fromBlocks D 0 0 B * fromBlocks D.pinv 0 0 B.pinv =
      fromBlocks (D * D.pinv) 0 0 (B * B.pinv) := by simp [fromBlocks_multiply]
  have h2 : fromBlocks D.pinv 0 0 B.pinv * fromBlocks D 0 0 B =
      fromBlocks (D.pinv * D) 0 0 (B.pinv * B) := by simp [fromBlocks_multiply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; simp [fromBlocks_multiply, Matrix.mul_pinv_mul_self]
  · rw [h2]; simp [fromBlocks_multiply, Matrix.pinv_mul_self_mul_pinv]
  · simp only [h1, IsHermitian, fromBlocks_conjTranspose, (isHermitian_mul_pinv D).eq,
      (isHermitian_mul_pinv B).eq, conjTranspose_zero]
  · simp only [h2, IsHermitian, fromBlocks_conjTranspose, (isHermitian_pinv_mul D).eq,
      (isHermitian_pinv_mul B).eq, conjTranspose_zero]

/-- The Moore–Penrose pseudoinverse of `Matrix.blockDiagRect A` decomposes blockwise. -/
theorem pinv_blockDiagRect [Fintype U] [DecidableEq U] [Fintype m]
    (A : U → Matrix m m ℝ) :
    (Matrix.blockDiagRect A).pinv = Matrix.blockDiagRect (fun i ↦ (A i).pinv) := by
  refine (pinv_eq_iff_isMoorePenroseInverse).mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.blockDiagRect_mul, Matrix.mul_pinv_mul_self]
  · simp [Matrix.blockDiagRect_mul, Matrix.pinv_mul_self_mul_pinv]
  · rw [Matrix.blockDiagRect_mul, IsHermitian, Matrix.blockDiagRect_conjTranspose]
    exact congrArg Matrix.blockDiagRect (funext fun i ↦ (isHermitian_mul_pinv (A i)).eq)
  · rw [Matrix.blockDiagRect_mul, IsHermitian, Matrix.blockDiagRect_conjTranspose]
    exact congrArg Matrix.blockDiagRect (funext fun i ↦ (isHermitian_pinv_mul (A i)).eq)

/-- Unshared measurement `m × m` innovation covariance block `\mathbf{A}_i`. -/
def unsharedTargetInnovBlock [Fintype n]
    (H : Matrix m n ℝ) (Ppred : U → Matrix n n ℝ) (R : U → Matrix m m ℝ) (i : U) :
    Matrix m m ℝ := H * Ppred i * Hᵀ + R i
/-- Definitional expansion of `unsharedTargetInnovBlock`. -/
@[simp, grind =] theorem unsharedTargetInnovBlock_def [Fintype n]
    (H : Matrix m n ℝ) (Ppred : U → Matrix n n ℝ) (R : U → Matrix m m ℝ) (i : U) :
    unsharedTargetInnovBlock H Ppred R i = H * Ppred i * Hᵀ + R i := rfl

/-- Partitioned multi-target mean measurement matrix
`\bar{\mathbf{h}}_{k+1} = \mathrm{diag}(H, \dots, H, \bar{\mathbf{h}}_{\mathrm{sh}})`. -/
def partitionedMeanMeasMatrix {Tsh : Type*} [DecidableEq U]
    (H : Matrix m n ℝ) (HbarSh : Matrix (Sh × m) (Tsh × n) ℝ) :
    Matrix ((U × m) ⊕ (Sh × m)) ((U × n) ⊕ (Tsh × n)) ℝ :=
  fromBlocks (Matrix.blockDiagRect (fun _ : U ↦ H)) 0 0 HbarSh
/-- Definitional expansion of `partitionedMeanMeasMatrix`. -/
@[simp, grind =] theorem partitionedMeanMeasMatrix_def {Tsh : Type*} [DecidableEq U]
    (H : Matrix m n ℝ) (HbarSh : Matrix (Sh × m) (Tsh × n) ℝ) :
    partitionedMeanMeasMatrix H HbarSh =
      fromBlocks (Matrix.blockDiagRect (fun _ : U ↦ H)) 0 0 HbarSh := rfl

/-- Block-diagonal innovation covariance matrix
`\mathbf{S}_{k+1} = \mathrm{diag}(\mathbf{A}_1, \dots, \mathbf{A}_{R_1 - \hat{R}_1}, \mathbf{B})`.
-/
def partitionedInnovCov [DecidableEq U]
    (A : U → Matrix m m ℝ) (B : Matrix (Sh × m) (Sh × m) ℝ) :
    Matrix ((U × m) ⊕ (Sh × m)) ((U × m) ⊕ (Sh × m)) ℝ :=
  fromBlocks (Matrix.blockDiagRect A) 0 0 B
/-- Definitional expansion of `partitionedInnovCov`. -/
@[simp, grind =] theorem partitionedInnovCov_def [DecidableEq U]
    (A : U → Matrix m m ℝ) (B : Matrix (Sh × m) (Sh × m) ℝ) :
    partitionedInnovCov A B = fromBlocks (Matrix.blockDiagRect A) 0 0 B := rfl

/-- **Block-Diagonal Decomposition of the Multi-Target Innovation Covariance.** -/
theorem rcmkfInnovCov_partitioned_eq {Tsh : Type*}
    [Fintype U] [DecidableEq U] [Fintype Tsh] [Fintype n]
    (H : Matrix m n ℝ) (HbarSh : Matrix (Sh × m) (Tsh × n) ℝ)
    (PpredUnsh : U → Matrix n n ℝ) (PpredSh : Matrix (Tsh × n) (Tsh × n) ℝ)
    (RUnsh : U → Matrix m m ℝ) (RtildeSh : Matrix (Sh × m) (Sh × m) ℝ) :
    rcmkfInnovCov (partitionedMeanMeasMatrix H HbarSh)
        (fromBlocks (Matrix.blockDiagRect PpredUnsh) 0 0 PpredSh)
        (fromBlocks (Matrix.blockDiagRect RUnsh) 0 0 RtildeSh) =
      partitionedInnovCov (unsharedTargetInnovBlock H PpredUnsh RUnsh)
        (rcmkfInnovCov HbarSh PpredSh RtildeSh) := by
  simp only [rcmkfInnovCov_def, partitionedMeanMeasMatrix_def, partitionedInnovCov_def,
    fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, transpose_zero, fromBlocks_add, Matrix.blockDiagRect_transpose,
    Matrix.blockDiagRect_mul, ← Matrix.blockDiagRect_add]
  rfl

/-- **Block-Diagonal Decomposition of the Innovation Covariance Pseudoinverse.** -/
theorem pinv_partitionedInnovCov [Fintype U] [DecidableEq U] [Fintype Sh] [Fintype m]
    (A : U → Matrix m m ℝ) (B : Matrix (Sh × m) (Sh × m) ℝ) :
    (partitionedInnovCov A B).pinv =
      partitionedInnovCov (fun i ↦ (A i).pinv) B.pinv := by
  rw [partitionedInnovCov_def, partitionedInnovCov_def, pinv_fromBlocks_zero,
    pinv_blockDiagRect]

/-- Full cubic matrix-inversion operation count `(R_1 m)^3`. -/
def fullInversionComplexity (R1 m : ℕ) : ℕ := (R1 * m) ^ 3
/-- Definitional expansion of `fullInversionComplexity`. -/
theorem fullInversionComplexity_def (R1 m : ℕ) :
    fullInversionComplexity R1 m = (R1 * m) ^ 3 := rfl

/-- Block-decomposed cubic matrix-inversion operation count
`(R_1 - \hat{R}_1) m^3 + (\hat{R}_1 m)^3`. -/
def blockInversionComplexity (R1 R1hat m : ℕ) : ℕ := (R1 - R1hat) * m ^ 3 + (R1hat * m) ^ 3
/-- Definitional expansion of `blockInversionComplexity`. -/
theorem blockInversionComplexity_def (R1 R1hat m : ℕ) :
    blockInversionComplexity R1 R1hat m = (R1 - R1hat) * m ^ 3 + (R1hat * m) ^ 3 := rfl

/-- Standard Kalman filter unshared matrix-inversion complexity `R_1 m^3` when `\hat{R}_1 = 0`. -/
def unsharedKFInversionComplexity (R1 m : ℕ) : ℕ := R1 * m ^ 3
/-- Definitional expansion of `unsharedKFInversionComplexity`. -/
theorem unsharedKFInversionComplexity_def (R1 m : ℕ) :
    unsharedKFInversionComplexity R1 m = R1 * m ^ 3 := rfl

/-- When no measurements are shared (`\hat{R}_1 = 0`), the RCMKF inversion complexity reduces to
`R_1 m^3`. -/
@[simp] theorem blockInversionComplexity_zero_shared (R1 m : ℕ) :
    blockInversionComplexity R1 0 m = unsharedKFInversionComplexity R1 m := by
  simp [blockInversionComplexity_def, unsharedKFInversionComplexity_def]

/-- When all `R_1` measurements are shared (`\hat{R}_1 = R_1`), `blockInversionComplexity` equals
`fullInversionComplexity`. -/
@[simp] theorem blockInversionComplexity_all_shared (R1 m : ℕ) :
    blockInversionComplexity R1 R1 m = fullInversionComplexity R1 m := by
  simp [blockInversionComplexity_def, fullInversionComplexity_def]

/-- For `R1hat ≤ R1`, `(R_1 - \hat{R}_1) m^3 + (\hat{R}_1 m)^3 ≤ (R_1 m)^3`. -/
theorem blockInversionComplexity_le_fullInversionComplexity
    {R1 R1hat : ℕ} (hR : R1hat ≤ R1) (m : ℕ) :
    blockInversionComplexity R1 R1hat m ≤ fullInversionComplexity R1 m := by
  rw [blockInversionComplexity_def, fullInversionComplexity_def]
  set a := R1 - R1hat
  have hsum : R1 = a + R1hat := (Nat.sub_add_cancel hR).symm
  rw [hsum]
  have ha : a ≤ a ^ 3 := by
    rcases eq_or_ne a 0 with ha0 | ha0
    · rw [ha0]; decide
    · calc a = a * 1 := (Nat.mul_one a).symm
        _ ≤ a * a ^ 2 := Nat.mul_le_mul_left a (Nat.one_le_pow 2 a (Nat.pos_of_ne_zero ha0))
        _ = a ^ 3 := by ring
  have hcube : a + R1hat ^ 3 ≤ (a + R1hat) ^ 3 := by
    calc a + R1hat ^ 3 ≤ a ^ 3 + R1hat ^ 3 := Nat.add_le_add_right ha _
      _ ≤ a ^ 3 + R1hat ^ 3 + (3 * a ^ 2 * R1hat + 3 * a * R1hat ^ 2) := Nat.le_add_right _ _
      _ = (a + R1hat) ^ 3 := by ring
  calc a * m ^ 3 + (R1hat * m) ^ 3
      = (a + R1hat ^ 3) * m ^ 3 := by ring
    _ ≤ (a + R1hat) ^ 3 * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) hcube
    _ = ((a + R1hat) * m) ^ 3 := by ring

/-- Strict complexity reduction `(R_1 - \hat{R}_1) m^3 + (\hat{R}_1 m)^3 < (R_1 m)^3` whenever
`R1hat < R1`, `2 ≤ R1`, and `1 ≤ m`. -/
theorem blockInversionComplexity_lt_fullInversionComplexity
    {R1 R1hat m : ℕ} (hR : R1hat < R1) (hR2 : 2 ≤ R1) (hm : 1 ≤ m) :
    blockInversionComplexity R1 R1hat m < fullInversionComplexity R1 m := by
  rw [blockInversionComplexity_def, fullInversionComplexity_def]
  set a := R1 - R1hat
  have ha1 : 1 ≤ a := Nat.le_sub_of_add_le (by omega)
  have hsum : R1 = a + R1hat := (Nat.sub_add_cancel (Nat.le_of_lt hR)).symm
  rw [hsum]
  have hcube : a + R1hat ^ 3 < (a + R1hat) ^ 3 := by
    rcases eq_or_ne R1hat 0 with h0 | hpos
    · have ha2 : 2 ≤ a := by omega
      rw [h0]
      have hlt : a < a ^ 3 := by
        calc a = a * 1 := (Nat.mul_one a).symm
          _ < a * a ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
          _ = a ^ 3 := by ring
      simpa using hlt
    · have hb1 : 1 ≤ R1hat := Nat.pos_of_ne_zero hpos
      have ha_le : a ≤ a ^ 3 := by
        calc a = a * 1 := (Nat.mul_one a).symm
          _ ≤ a * a ^ 2 := Nat.mul_le_mul_left a (Nat.one_le_pow 2 a ha1)
          _ = a ^ 3 := by ring
      have hcross : 0 < 3 * a ^ 2 * R1hat + 3 * a * R1hat ^ 2 := by positivity
      calc a + R1hat ^ 3 ≤ a ^ 3 + R1hat ^ 3 := Nat.add_le_add_right ha_le _
        _ < a ^ 3 + R1hat ^ 3 + (3 * a ^ 2 * R1hat + 3 * a * R1hat ^ 2) :=
            Nat.lt_add_of_pos_right hcross
        _ = (a + R1hat) ^ 3 := by ring
  have hm3 : 0 < m ^ 3 := by positivity
  calc a * m ^ 3 + (R1hat * m) ^ 3
      = (a + R1hat ^ 3) * m ^ 3 := by ring
    _ < (a + R1hat) ^ 3 * m ^ 3 := Nat.mul_lt_mul_of_pos_right hcube hm3
    _ = ((a + R1hat) * m) ^ 3 := by ring

end Corollary1Decoupling

/-! ### Section 4: Concrete Kinematic Models (CV & CT), Process Noise, and Markov Matrices -/

section KinematicModels

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have h00' : (0 : Fin 3).succAbove 0 = 1 := rfl
  have h01' : (0 : Fin 3).succAbove 1 = 2 := rfl
  have h10' : (1 : Fin 3).succAbove 0 = 0 := rfl
  have h11' : (1 : Fin 3).succAbove 1 = 2 := rfl
  have h20' : (2 : Fin 3).succAbove 0 = 0 := rfl
  have h21' : (2 : Fin 3).succAbove 1 = 1 := rfl
  have h00'' : (0 : Fin 2).succAbove 0 = 1 := rfl
  have h10'' : (1 : Fin 2).succAbove 0 = 0 := rfl
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs0' : (0 : Fin 2).succ = 1 := rfl
  have hs1' : (1 : Fin 3).succ = 2 := rfl
  have hs2' : (Fin.succ (0 : Fin 1)).succ.succ = (3 : Fin 4) := rfl
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Matrix.submatrix_apply, Matrix.det_unique, Fin.default_eq_zero,
    Fin.isValue, Fin.coe_ofNat_eq_mod, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31,
    h32, h00', h01', h10', h11', h20', h21', h00'', h10'', hs2', hs0, hs0', hs1']
  ring

/-- Two-dimensional position measurement matrix `\mathbf{H}` on `Fin 2 × Fin 4`. -/
def kinematicMeasMatrix : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]]
/-- Definitional expansion of `kinematicMeasMatrix`. -/
theorem kinematicMeasMatrix_def :
    kinematicMeasMatrix = Matrix.of ![![(1 : ℝ), 0, 0, 0], ![0, 0, 1, 0]] := rfl

/-- `kinematicMeasMatrix` extracts planar position `![x, y]` from `![x, vx, y, vy]`. -/
@[simp] theorem kinematicMeasMatrix_mulVec (x vx y vy : ℝ) :
    kinematicMeasMatrix *ᵥ ![x, vx, y, vy] = ![x, y] := by
  ext i; fin_cases i <;> simp [kinematicMeasMatrix, mulVec, dotProduct, Fin.sum_univ_four]

/-- `kinematicMeasMatrix` has orthonormal rows: `\mathbf{H} \mathbf{H}' = \mathbf{I}_2`. -/
@[simp] theorem kinematicMeasMatrix_mul_transpose :
    kinematicMeasMatrix * kinematicMeasMatrixᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kinematicMeasMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Constant Velocity (CV) state transition matrix `\mathbf{F}_{CV}(\Delta t)` on `Fin 4`. -/
def cvTransitionMatrix (dt : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, dt, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, dt], ![0, 0, 0, 1]]
/-- Definitional expansion of `cvTransitionMatrix`. -/
theorem cvTransitionMatrix_def (dt : ℝ) :
    cvTransitionMatrix dt =
      Matrix.of ![![1, dt, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, dt], ![0, 0, 0, 1]] := rfl

/-- Action of `cvTransitionMatrix dt` on a 4D kinematic state `![x, vx, y, vy]`. -/
@[simp] theorem cvTransitionMatrix_mulVec (dt x vx y vy : ℝ) :
    cvTransitionMatrix dt *ᵥ ![x, vx, y, vy] = ![x + dt * vx, vx, y + dt * vy, vy] := by
  ext i; fin_cases i <;> simp [cvTransitionMatrix, mulVec, dotProduct, Fin.sum_univ_four]

/-- At `\Delta t = 0`, `cvTransitionMatrix 0` is the `4 × 4` identity matrix. -/
@[simp] theorem cvTransitionMatrix_zero : cvTransitionMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- One-parameter semigroup law for the Constant Velocity transition matrix. -/
theorem cvTransitionMatrix_add (dt1 dt2 : ℝ) :
    cvTransitionMatrix (dt1 + dt2) = cvTransitionMatrix dt1 * cvTransitionMatrix dt2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cvTransitionMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Inverse relation `\mathbf{F}_{CV}(\Delta t) \mathbf{F}_{CV}(-\Delta t) = \mathbf{I}_4`. -/
@[simp] theorem cvTransitionMatrix_mul_neg (dt : ℝ) :
    cvTransitionMatrix dt * cvTransitionMatrix (-dt) = 1 := by
  rw [← cvTransitionMatrix_add, add_neg_cancel, cvTransitionMatrix_zero]

/-- Determinant of the Constant Velocity state transition matrix is `1`. -/
@[simp] theorem det_cvTransitionMatrix (dt : ℝ) : (cvTransitionMatrix dt).det = 1 := by
  rw [det_fin_four]; simp [cvTransitionMatrix]

/-- Coordinated Turn (CT) state transition matrix `\mathbf{F}_{CT}(\Delta t, \omega)` on `Fin 4`. -/
noncomputable def ctTransitionMatrix (dt ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, Real.sin (ω * dt) / ω, 0, -(1 - Real.cos (ω * dt)) / ω],
      ![0, Real.cos (ω * dt), 0, -Real.sin (ω * dt)],
      ![0, (1 - Real.cos (ω * dt)) / ω, 1, Real.sin (ω * dt) / ω],
      ![0, Real.sin (ω * dt), 0, Real.cos (ω * dt)]]
/-- Definitional expansion of `ctTransitionMatrix`. -/
theorem ctTransitionMatrix_def (dt ω : ℝ) :
    ctTransitionMatrix dt ω =
      Matrix.of
        ![![1, Real.sin (ω * dt) / ω, 0, -(1 - Real.cos (ω * dt)) / ω],
          ![0, Real.cos (ω * dt), 0, -Real.sin (ω * dt)],
          ![0, (1 - Real.cos (ω * dt)) / ω, 1, Real.sin (ω * dt) / ω],
          ![0, Real.sin (ω * dt), 0, Real.cos (ω * dt)]] := rfl

/-- At `\Delta t = 0`, `ctTransitionMatrix 0 ω` is the `4 × 4` identity matrix. -/
@[simp] theorem ctTransitionMatrix_zero_dt (ω : ℝ) : ctTransitionMatrix 0 ω = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ctTransitionMatrix]

/-- Determinant of the Coordinated Turn state transition matrix is `1`. -/
@[simp] theorem det_ctTransitionMatrix (dt ω : ℝ) : (ctTransitionMatrix dt ω).det = 1 := by
  rw [det_fin_four]
  simp only [ctTransitionMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have htrig : Real.cos (ω * dt) ^ 2 + Real.sin (ω * dt) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (ω * dt)
  linear_combination htrig

/-- `ctTransitionMatrix dt ω` is an invertible matrix (`IsUnit`) for all `dt` and `ω`. -/
theorem isUnit_ctTransitionMatrix (dt ω : ℝ) : IsUnit (ctTransitionMatrix dt ω) := by
  rw [isUnit_iff_isUnit_det, det_ctTransitionMatrix]; exact isUnit_one

/-- Coordinated Turn transitions preserve horizontal speed squared `\dot{x}^2 + \dot{y}^2`. -/
theorem ctTransitionMatrix_preserves_speed_sq (dt ω x vx y vy : ℝ) :
    let x' := ctTransitionMatrix dt ω *ᵥ ![x, vx, y, vy]
    (x' 1) ^ 2 + (x' 3) ^ 2 = vx ^ 2 + vy ^ 2 := by
  intro x'
  have h1 : x' 1 = Real.cos (ω * dt) * vx - Real.sin (ω * dt) * vy := by
    simp [x', ctTransitionMatrix]; ring
  have h3 : x' 3 = Real.sin (ω * dt) * vx + Real.cos (ω * dt) * vy := by
    simp [x', ctTransitionMatrix]; ring
  rw [h1, h3]
  have htrig : Real.cos (ω * dt) ^ 2 + Real.sin (ω * dt) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (ω * dt)
  linear_combination (vx ^ 2 + vy ^ 2) * htrig

/-- Balanced continuous white-noise acceleration process noise covariance `\mathbf{Q}(\Delta t, q)`.
-/
noncomputable def processNoiseCov (dt q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  q • Matrix.of
    ![![dt ^ 3 / 3, dt ^ 2 / 2, 0, 0],
      ![dt ^ 2 / 2, dt, 0, 0],
      ![0, 0, dt ^ 3 / 3, dt ^ 2 / 2],
      ![0, 0, dt ^ 2 / 2, dt]]
/-- Definitional expansion of `processNoiseCov`. -/
@[simp, grind =] theorem processNoiseCov_def (dt q : ℝ) :
    processNoiseCov dt q =
      q • Matrix.of
        ![![dt ^ 3 / 3, dt ^ 2 / 2, 0, 0],
          ![dt ^ 2 / 2, dt, 0, 0],
          ![0, 0, dt ^ 3 / 3, dt ^ 2 / 2],
          ![0, 0, dt ^ 2 / 2, dt]] := rfl

/-- Printed process noise matrix from Section 4 with `\Delta T^3` in entry `(0, 0)`. -/
noncomputable def processNoiseCovPrinted (dt q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  q • Matrix.of
    ![![dt ^ 3, dt ^ 2 / 2, 0, 0],
      ![dt ^ 2 / 2, dt, 0, 0],
      ![0, 0, dt ^ 3 / 3, dt ^ 2 / 2],
      ![0, 0, dt ^ 2 / 2, dt]]
/-- Definitional expansion of `processNoiseCovPrinted`. -/
@[simp, grind =] theorem processNoiseCovPrinted_def (dt q : ℝ) :
    processNoiseCovPrinted dt q =
      q • Matrix.of
        ![![dt ^ 3, dt ^ 2 / 2, 0, 0],
          ![dt ^ 2 / 2, dt, 0, 0],
          ![0, 0, dt ^ 3 / 3, dt ^ 2 / 2],
          ![0, 0, dt ^ 2 / 2, dt]] := rfl

/-- Symmetry of `processNoiseCov dt q`. -/
theorem isSymm_processNoiseCov (dt q : ℝ) : (processNoiseCov dt q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [processNoiseCov]

/-- Symmetry of `processNoiseCovPrinted dt q`. -/
theorem isSymm_processNoiseCovPrinted (dt q : ℝ) : (processNoiseCovPrinted dt q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [processNoiseCovPrinted]

/-- Closed-form determinant `\det \mathbf{Q}(\Delta t, q) = (q^2 \Delta t^4 / 12)^2`. -/
theorem det_processNoiseCov (dt q : ℝ) :
    (processNoiseCov dt q).det = (q ^ 2 * dt ^ 4 / 12) ^ 2 := by
  rw [det_fin_four]
  simp only [processNoiseCov, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- For `\Delta t > 0` and `q > 0`, `processNoiseCov dt q` has strictly positive determinant. -/
theorem det_processNoiseCov_pos {dt q : ℝ} (hdt : 0 < dt) (hq : 0 < q) :
    0 < (processNoiseCov dt q).det := by rw [det_processNoiseCov]; positivity

/-- Trace of `processNoiseCov dt q`. -/
theorem trace_processNoiseCov (dt q : ℝ) :
    (processNoiseCov dt q).trace = q * (2 * dt ^ 3 / 3 + 2 * dt) := by
  simp only [processNoiseCov, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Exact sum-of-squares decomposition of the quadratic form `x' \mathbf{Q}(\Delta t, q) x`. -/
theorem dotProduct_processNoiseCov_mulVec (dt q : ℝ) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ (processNoiseCov dt q *ᵥ x) =
      q * dt * ((dt / 2 * x 0 + x 1) ^ 2 + dt ^ 2 / 12 * (x 0) ^ 2 +
        (dt / 2 * x 2 + x 3) ^ 2 + dt ^ 2 / 12 * (x 2) ^ 2) := by
  simp only [star_trivial, processNoiseCov, dotProduct, mulVec, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `processNoiseCov dt q` is positive semidefinite for all `\Delta t ≥ 0` and `q ≥ 0`. -/
theorem posSemidef_processNoiseCov {dt q : ℝ} (hdt : 0 ≤ dt) (hq : 0 ≤ q) :
    (processNoiseCov dt q).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_processNoiseCov dt q) fun x ↦ ?_
  rw [dotProduct_processNoiseCov_mulVec]; positivity

/-- `processNoiseCov dt q` is strictly positive definite for all `\Delta t > 0` and `q > 0`. -/
theorem posDef_processNoiseCov {dt q : ℝ} (hdt : 0 < dt) (hq : 0 < q) :
    (processNoiseCov dt q).PosDef := by
  have hpsd : (processNoiseCov dt q).PosSemidef :=
    posSemidef_processNoiseCov (le_of_lt hdt) (le_of_lt hq)
  rw [hpsd.posDef_iff_det_ne_zero]
  exact ne_of_gt (det_processNoiseCov_pos hdt hq)

/-- First IMM mode transition probability matrix `P^{(1)}` (`0.95 / 0.05` and `0.1 / 0.9`). -/
noncomputable def immTransitionP1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(95 : ℝ) / 100, 5 / 100], ![1 / 10, 9 / 10]]
/-- Definitional expansion of `immTransitionP1`. -/
@[simp, grind =] theorem immTransitionP1_def :
    immTransitionP1 = Matrix.of ![![(95 : ℝ) / 100, 5 / 100], ![1 / 10, 9 / 10]] := rfl

/-- Second IMM mode transition probability matrix `P^{(2)}` (`0.95 / 0.05` and `0.2 / 0.8`). -/
noncomputable def immTransitionP2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(95 : ℝ) / 100, 5 / 100], ![2 / 10, 8 / 10]]
/-- Definitional expansion of `immTransitionP2`. -/
@[simp, grind =] theorem immTransitionP2_def :
    immTransitionP2 = Matrix.of ![![(95 : ℝ) / 100, 5 / 100], ![2 / 10, 8 / 10]] := rfl

/-- Third IMM mode transition probability matrix `P^{(3)}` (`0.95 / 0.05` and `0.3 / 0.7`). -/
noncomputable def immTransitionP3 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(95 : ℝ) / 100, 5 / 100], ![3 / 10, 7 / 10]]
/-- Definitional expansion of `immTransitionP3`. -/
@[simp, grind =] theorem immTransitionP3_def :
    immTransitionP3 = Matrix.of ![![(95 : ℝ) / 100, 5 / 100], ![3 / 10, 7 / 10]] := rfl

/-- `immTransitionP1` is row-stochastic. -/
theorem immTransitionP1_mem_rowStochastic :
    immTransitionP1 ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [immTransitionP1],
    fun i ↦ by fin_cases i <;> norm_num [immTransitionP1, Fin.sum_univ_two]⟩

/-- `immTransitionP2` is row-stochastic. -/
theorem immTransitionP2_mem_rowStochastic :
    immTransitionP2 ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [immTransitionP2],
    fun i ↦ by fin_cases i <;> norm_num [immTransitionP2, Fin.sum_univ_two]⟩

/-- `immTransitionP3` is row-stochastic. -/
theorem immTransitionP3_mem_rowStochastic :
    immTransitionP3 ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [immTransitionP3],
    fun i ↦ by fin_cases i <;> norm_num [immTransitionP3, Fin.sum_univ_two]⟩

end KinematicModels

/-! ### Concrete 2-Target 4D CV/CT Benchmark Instantiation of Proposition 1 and Corollary 1 -/

section ConcreteBenchmark

/-- Two-model kinematic state transition ensemble on `Fin 4` with `\Delta t = 1`. -/
noncomputable def benchmarkModelMatrices : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => cvTransitionMatrix 1
  | 1 => ctTransitionMatrix 1 1

/-- Two-model process noise covariance ensemble on `Fin 4` with `q_1 = 0.01` and `q_2 = 4`. -/
noncomputable def benchmarkProcessCovs : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => processNoiseCov 1 (1 / 100)
  | 1 => processNoiseCov 1 4

/-- Target mode probability distribution `(0.8, 0.2)` on `Fin 2`. -/
noncomputable def benchmarkModeProbs : Fin 2 → ℝ
  | 0 => 4 / 5
  | 1 => 1 / 5

/-- `benchmarkModeProbs` sums to `1`. -/
theorem sum_benchmarkModeProbs : ∑ s : Fin 2, benchmarkModeProbs s = 1 := by
  norm_num [Fin.sum_univ_two, benchmarkModeProbs]

/-- Nonnegativity of `benchmarkModeProbs`. -/
theorem benchmarkModeProbs_nonneg (s : Fin 2) : 0 ≤ benchmarkModeProbs s := by
  fin_cases s <;> norm_num [benchmarkModeProbs]

/-- Each process noise covariance in `benchmarkProcessCovs` is positive definite. -/
theorem posDef_benchmarkProcessCovs (s : Fin 2) : (benchmarkProcessCovs s).PosDef := by
  fin_cases s
  · exact posDef_processNoiseCov zero_lt_one (by norm_num)
  · exact posDef_processNoiseCov zero_lt_one (by norm_num)

/-- Each process noise covariance in `benchmarkProcessCovs` is positive semidefinite. -/
theorem posSemidef_benchmarkProcessCovs (s : Fin 2) : (benchmarkProcessCovs s).PosSemidef :=
  (posDef_benchmarkProcessCovs s).posSemidef

/-- Concrete 2D measurement noise covariance `\mathbf{R} = \mathrm{I}_2` on `Fin 2`. -/
def benchmarkMeasNoiseCov : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

/-- `benchmarkMeasNoiseCov 0` is positive definite. -/
theorem posDef_benchmarkMeasNoiseCov (r : Fin 1) : (benchmarkMeasNoiseCov r).PosDef := by
  simpa [benchmarkMeasNoiseCov] using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)

/-- Concrete initial 4D kinematic state estimate `[100, -10, 200, 0]'` and covariance. -/
def benchmarkInitState : RCMKFState (Fin 4) := rcmkfInitState ![100, -10, 200, 0] 1

/-- Initial error covariance of `benchmarkInitState` is positive semidefinite. -/
theorem posSemidef_benchmarkInitState_errCov : benchmarkInitState.errCov.PosSemidef := by
  simpa [benchmarkInitState] using (PosSemidef.one : (1 : Matrix (Fin 4) (Fin 4) ℝ).PosSemidef)

/-- Initial state second moment of `benchmarkInitState` is positive semidefinite. -/
theorem posSemidef_benchmarkInitState_secondMoment :
    benchmarkInitState.secondMoment.PosSemidef := by
  simp only [benchmarkInitState, rcmkfInitState_secondMoment, initialStateSecondMoment_def]
  exact (Matrix.posSemidef_vecMulVec_self_star _).add PosSemidef.one

/-- Concrete one-step RCMKF predicted error covariance for the 4D CV/CT benchmark target. -/
noncomputable def benchmarkPredCov : Matrix (Fin 4) (Fin 4) ℝ :=
  rcmkfPredCov (meanStateMatrix benchmarkModeProbs benchmarkModelMatrices)
    benchmarkInitState.errCov
    (effectiveProcessCov benchmarkModeProbs benchmarkModelMatrices benchmarkProcessCovs
      benchmarkInitState.secondMoment)

/-- The concrete 4D CV/CT benchmark predicted error covariance is positive semidefinite. -/
theorem posSemidef_benchmarkPredCov : benchmarkPredCov.PosSemidef := by
  refine posSemidef_rcmkfPredCov _ _ _ posSemidef_benchmarkInitState_errCov ?_
  exact posSemidef_effectiveProcessCov benchmarkModeProbs benchmarkModelMatrices
    benchmarkProcessCovs benchmarkInitState.secondMoment benchmarkModeProbs_nonneg
    posSemidef_benchmarkProcessCovs posSemidef_benchmarkInitState_secondMoment

/-- Non-vacuous instantiation of Loewner positive-semidefinite optimality and trace mean-squared
error optimality on the concrete 4D CV/CT kinematic tracking benchmark. -/
theorem benchmark_proposition1_optimality (G : Matrix (Fin 4) (Fin 2) ℝ) :
    (josephPosteriorCov kinematicMeasMatrix benchmarkPredCov 1 G -
        rcmkfUpdateCov kinematicMeasMatrix benchmarkPredCov 1).PosSemidef ∧
      (rcmkfUpdateCov kinematicMeasMatrix benchmarkPredCov 1).trace ≤
        (josephPosteriorCov kinematicMeasMatrix benchmarkPredCov 1 G).trace :=
  ⟨posSemidef_josephPosteriorCov_sub_updateCov kinematicMeasMatrix benchmarkPredCov 1 G
      posSemidef_benchmarkPredCov PosSemidef.one,
    trace_rcmkfUpdateCov_le_josephPosteriorCov kinematicMeasMatrix benchmarkPredCov 1 G
      posSemidef_benchmarkPredCov PosSemidef.one⟩

/-- Concrete 2-target (`R_1 = 2`), 2D measurement (`m = 2`), unshared (`\hat{R}_1 = 0`) verification
of block-diagonal innovation pseudoinverse decoupling and strict complexity reduction (`16 < 64`).
-/
theorem benchmark_corollary1_two_target_decoupling :
    blockInversionComplexity 2 0 2 = 16 ∧
      fullInversionComplexity 2 2 = 64 ∧
      blockInversionComplexity 2 0 2 < fullInversionComplexity 2 2 ∧
      (Matrix.blockDiagRect (fun _ : Fin 2 ↦
          rcmkfInnovCov kinematicMeasMatrix benchmarkPredCov
            (1 : Matrix (Fin 2) (Fin 2) ℝ))).pinv =
        Matrix.blockDiagRect (fun _ : Fin 2 ↦
          (rcmkfInnovCov kinematicMeasMatrix benchmarkPredCov
            (1 : Matrix (Fin 2) (Fin 2) ℝ)).pinv) :=
  ⟨by decide, by decide, by decide, pinv_blockDiagRect _⟩

end ConcreteBenchmark

end Papers.arxiv_2105_01379
