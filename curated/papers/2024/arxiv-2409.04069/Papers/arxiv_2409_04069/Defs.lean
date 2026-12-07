module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Vlachos, Anastasios Tsiamis,
   Aren Karapetyan, Efe C. Balta, John Lygeros, "Online Residual Learning from Offline Experts
   for Pedestrian Tracking", arXiv:2409.04069 (v1), https://arxiv.org/abs/2409.04069. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedFrobenius
public import PaperLib.Optimization.FirstOrder.ExpConcaveHedge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Online Residual Learning (ORL): Core Definitions and Problem Formulation

This module defines the mathematical objects of Vlachos, Tsiamis, Karapetyan, Balta, and Lygeros
(*Online Residual Learning from Offline Experts for Pedestrian Tracking*, `arXiv:2409.04069v1`):

- **Norms and matrix-vector actions** (`Section 1`, Notation): Euclidean norm on
  `EuclideanSpace ℝ (Fin n)`, spectral norm `spectralNorm`, Frobenius norm `frobeniusNorm`, and
  right-weighted Frobenius norm `weightedFrobeniusNorm`.
- **Autoregressive target dynamics, squared loss, cumulative loss, regret, and Assumption 1**
  (`Section 2`, Equations `(1)`–`(3)` and Assumption `1`): `stackPast`,
  `AutoregressiveDynamics`, `sqLoss`, `cumulativeLoss`, `policyRegret`, `BoundedResiduals`, and
  `UniformlyBoundedResiduals`.
- **Residual error learning, constraint set `𝒮`, discounted regularized least-squares cost, and
  Algorithm 1** (`Section 3.1`, Equations `(4)`–`(7)` and Algorithm `1`): `residualError`,
  `augmentedPred`, `residualRegressor`, `predictorConstraintSet`, `discountedRLSCost`,
  `regDiscountedRLSCost`, `rlsGramMatrix`, `rlsUnconstrainedStep`, `IsWeightedFrobeniusProj`,
  `IsRLSIterateSeq`, `rlsResidualPred`, and `orlExpertPred`.
- **Meta-algorithm with expert advice** (`Section 3.2`, Equations `(8)`–`(9)` and Algorithm `2`):
  `expertLossSeq`, `orlExpertWeights`, `orlAggregatePred`, and `orlCumulativeLoss`.
- **Dynamic regret comparators, path length, ADE, and `k`-step-ahead delayed-feedback RLS**
  (`Section 4`, Equations `(10)`–`(11)`, `Section 5.3`, and `Appendix B`): `comparatorPred`,
  `comparatorCumulativeLoss`, `pathLength`, `IsAdmissibleComparator`,
  `averageDisplacementError`, `kStepRLSCost`, `regKStepRLSCost`, `kStepGramMatrix`,
  `kStepRLSUnconstrainedStep`, `IsKStepRLSIterateSeq`, `kStepRLSResidualPred`, and
  `kStepPathLength`.
-/

public section

namespace Papers.arxiv_2409_04069

/-! ### Norms and Matrix-Vector Action (`Section 1`, Notation) -/

/-- Action of a real `n × m` matrix `M` on a Euclidean vector `x ∈ EuclideanSpace ℝ (Fin m)`. -/
noncomputable def matMulVecEuc {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (M.mulVec x.ofLp)

/-- Definitional unfolding of `matMulVecEuc`. -/
theorem matMulVecEuc_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matMulVecEuc M x = WithLp.toLp 2 (M.mulVec x.ofLp) := by
  unfold matMulVecEuc
  rfl

/-- Coordinate evaluation of `matMulVecEuc`. -/
@[simp]
theorem matMulVecEuc_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    matMulVecEuc M x i = M.mulVec x.ofLp i := by
  unfold matMulVecEuc
  rfl

/-- Agreement between `matMulVecEuc M` and `Matrix.toEuclideanLin M`. -/
theorem matMulVecEuc_eq_toEuclideanLin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matMulVecEuc M x = Matrix.toEuclideanLin M x := by
  ext i
  simp [matMulVecEuc_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply,
    Pi.single_apply]
  rfl

/-- Zero matrix acts trivially under `matMulVecEuc`. -/
@[simp]
theorem matMulVecEuc_zero_left {n m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    matMulVecEuc (0 : Matrix (Fin n) (Fin m) ℝ) x = 0 := by
  rw [matMulVecEuc_eq_toEuclideanLin, map_zero, LinearMap.zero_apply]

/-- Left additivity of `matMulVecEuc`. -/
theorem matMulVecEuc_add_left {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matMulVecEuc (A + B) x = matMulVecEuc A x + matMulVecEuc B x := by
  simp only [matMulVecEuc_eq_toEuclideanLin, map_add, LinearMap.add_apply]

/-- Left subtractivity of `matMulVecEuc`. -/
theorem matMulVecEuc_sub_left {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matMulVecEuc (A - B) x = matMulVecEuc A x - matMulVecEuc B x := by
  simp only [matMulVecEuc_eq_toEuclideanLin, map_sub, LinearMap.sub_apply]

/-- Spectral norm `‖M‖` of a real `n × m` matrix `M` induced by the Euclidean norms on
`EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def spectralNorm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

/-- Definitional unfolding of `spectralNorm`. -/
theorem spectralNorm_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    spectralNorm M = ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ := by
  unfold spectralNorm
  rfl

/-- `spectralNorm` is always nonnegative. -/
theorem spectralNorm_nonneg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ spectralNorm M :=
  norm_nonneg _

/-- The zero matrix has spectral norm `0`. -/
@[simp]
theorem spectralNorm_zero (n m : ℕ) :
    spectralNorm (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  unfold spectralNorm
  simp

/-- Operator-norm bound `‖M x‖ ≤ ‖M‖ * ‖x‖` in Euclidean norm. -/
theorem norm_matMulVecEuc_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖matMulVecEuc M x‖ ≤ spectralNorm M * ‖x‖ := by
  rw [matMulVecEuc_eq_toEuclideanLin, spectralNorm_def]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap x

/-- Squared Frobenius norm `‖M‖_F ^ 2 = tr(M Mᵀ)` of a real `n × m` matrix. -/
def frobeniusNormSq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  Matrix.colWeightedFrobeniusNormSq (1 : Matrix (Fin m) (Fin m) ℝ) M

/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNormSq M = Matrix.colWeightedFrobeniusNormSq (1 : Matrix (Fin m) (Fin m) ℝ) M := by
  unfold frobeniusNormSq
  rfl

/-- Frobenius norm `‖M‖_F = √(tr(M Mᵀ))` of a real `n × m` matrix. -/
noncomputable def frobeniusNorm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  Matrix.colWeightedFrobeniusNorm (1 : Matrix (Fin m) (Fin m) ℝ) M

/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNorm M = Matrix.colWeightedFrobeniusNorm (1 : Matrix (Fin m) (Fin m) ℝ) M := by
  unfold frobeniusNorm
  rfl

/-- Squared `P`-weighted Frobenius norm `‖M‖_{F, P} ^ 2 = tr(M P Mᵀ)` for
`P : Matrix (Fin m) (Fin m) ℝ`. -/
def weightedFrobeniusNormSq {n m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  Matrix.colWeightedFrobeniusNormSq P M

/-- Definitional unfolding of `weightedFrobeniusNormSq`. -/
theorem weightedFrobeniusNormSq_def {n m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    weightedFrobeniusNormSq P M = Matrix.colWeightedFrobeniusNormSq P M := by
  unfold weightedFrobeniusNormSq
  rfl

/-- `P`-weighted Frobenius norm `‖M‖_{F, P} = √(tr(M P Mᵀ))`. -/
noncomputable def weightedFrobeniusNorm {n m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  Matrix.colWeightedFrobeniusNorm P M

/-- Definitional unfolding of `weightedFrobeniusNorm`. -/
theorem weightedFrobeniusNorm_def {n m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    weightedFrobeniusNorm P M = Matrix.colWeightedFrobeniusNorm P M := by
  unfold weightedFrobeniusNorm
  rfl

/-! ### Autoregressive Target Dynamics, Loss, Regret, and Assumption 1 (`Section 2`) -/

/-- Stacked past window `seq_{t-p+1:t} = [seq_{t-p+1}ᵀ, ..., seq_tᵀ]ᵀ ∈ ℝ^{np}` (`Section 2`). -/
noncomputable def stackPast (n p : ℕ) (seq : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    EuclideanSpace ℝ (Fin (n * p)) :=
  WithLp.toLp 2 fun idx : Fin (n * p) ↦
    let q := finProdFinEquiv.symm idx
    seq (t - ((p - 1 - q.2.1 : ℕ) : ℤ)) q.1

/-- Definitional unfolding of `stackPast`. -/
theorem stackPast_def (n p : ℕ) (seq : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    stackPast n p seq t = WithLp.toLp 2 fun idx : Fin (n * p) ↦
      let q := finProdFinEquiv.symm idx
      seq (t - ((p - 1 - q.2.1 : ℕ) : ℤ)) q.1 := by
  unfold stackPast
  rfl

/-- Squared Euclidean norm of `stackPast n p seq t` equals the sum of squared Euclidean norms of the
`p` stacked blocks `seq (t - (p - 1 - j))`. -/
theorem norm_sq_stackPast_eq (n p : ℕ) (seq : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    ‖stackPast n p seq t‖ ^ 2 =
      ∑ j : Fin p, ‖seq (t - ((p - 1 - j.1 : ℕ) : ℤ))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord (idx : Fin (n * p)) :
      ‖stackPast n p seq t idx‖ ^ 2 =
        (seq (t - ((p - 1 - (finProdFinEquiv.symm idx).2.1 : ℕ) : ℤ))).ofLp
          (finProdFinEquiv.symm idx).1 ^ 2 := by
    unfold stackPast
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hcoord]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun q : Fin n × Fin p ↦ (seq (t - ((p - 1 - q.2.1 : ℕ) : ℤ))).ofLp q.1 ^ 2),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- If every block in `seq_{t-p+1:t}` has Euclidean norm at most `B ≥ 0`, then
`‖stackPast n p seq t‖ ^ 2 ≤ p * B ^ 2`. -/
theorem norm_sq_stackPast_le (n p : ℕ) {seq : ℤ → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hB : 0 ≤ B) (t : ℤ)
    (hseq : ∀ j : Fin p, ‖seq (t - ((p - 1 - j.1 : ℕ) : ℤ))‖ ≤ B) :
    ‖stackPast n p seq t‖ ^ 2 ≤ (p : ℝ) * B ^ 2 := by
  rw [norm_sq_stackPast_eq]
  calc
    ∑ j : Fin p, ‖seq (t - ((p - 1 - j.1 : ℕ) : ℤ))‖ ^ 2
      ≤ ∑ _j : Fin p, B ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj0 : 0 ≤ ‖seq (t - ((p - 1 - j.1 : ℕ) : ℤ))‖ := norm_nonneg _
        have hj := hseq j
        nlinarith
    _ = (p : ℝ) * B ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Unknown autoregressive target dynamics `r_{t+1} = f(r_{t-p+1:t}) + d_t` (`Equation (1)`). -/
def AutoregressiveDynamics (n p : ℕ)
    (f : EuclideanSpace ℝ (Fin (n * p)) → EuclideanSpace ℝ (Fin n))
    (r d : ℤ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℤ, r (t + 1) = f (stackPast n p r t) + d t

/-- Squared Euclidean prediction error `ℓ_t(r̂_t) = ‖r_t - r̂_t‖^2` (`Section 2`). -/
noncomputable def sqLoss {n : ℕ} (r rHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖r - rHat‖ ^ 2

/-- Definitional unfolding of `sqLoss`. -/
theorem sqLoss_def {n : ℕ} (r rHat : EuclideanSpace ℝ (Fin n)) :
    sqLoss r rHat = ‖r - rHat‖ ^ 2 := by
  unfold sqLoss
  rfl

/-- `sqLoss` is always nonnegative. -/
theorem sqLoss_nonneg {n : ℕ} (r rHat : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sqLoss r rHat :=
  sq_nonneg _

/-- Cumulative prediction loss `ℒ_T = ∑_{t=1}^T ℓ_t(r̂_t)` (`Equation (2)`). -/
noncomputable def cumulativeLoss {n : ℕ} (r rHat : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, sqLoss (r t) (rHat t)

/-- Definitional unfolding of `cumulativeLoss`. -/
theorem cumulativeLoss_def {n : ℕ} (r rHat : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    cumulativeLoss r rHat T = ∑ t ∈ Finset.Icc 1 T, sqLoss (r t) (rHat t) := by
  unfold cumulativeLoss
  rfl

/-- Reindexing `cumulativeLoss` from `1 ≤ t ≤ T` to `0 ≤ s < T`. -/
theorem cumulativeLoss_eq_sum_range {n : ℕ} (r rHat : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ) :
    cumulativeLoss r rHat T = ∑ s ∈ Finset.range T, sqLoss (r (s + 1)) (rHat (s + 1)) := by
  rw [cumulativeLoss_def]
  refine Finset.sum_nbij' (fun t ↦ t - 1) (fun s ↦ s + 1) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  · intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.mem_Icc]
    omega
  · intro t ht
    rw [Finset.mem_Icc] at ht
    omega
  · intro s _
    omega
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have ht1 : t - 1 + 1 = t := by omega
    rw [ht1]

/-- Regret `ℛ_T = ∑_{t=1}^T (ℓ_t(r̂_t) - ℓ_t(z_t))` against a benchmark sequence `z`
(`Equation (3)`). -/
noncomputable def policyRegret {n : ℕ} (r rHat z : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (sqLoss (r t) (rHat t) - sqLoss (r t) (z t))

/-- Regret equals the difference of cumulative losses `ℒ_T(r̂) - ℒ_T(z)`. -/
theorem policyRegret_eq_sub {n : ℕ} (r rHat z : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    policyRegret r rHat z T = cumulativeLoss r rHat T - cumulativeLoss r z T := by
  unfold policyRegret cumulativeLoss
  rw [Finset.sum_sub_distrib]

/-- Assumption 1 (`Boundedness` on `0 ≤ t ≤ T`): there exists `D_r > 0` such that
`‖r_t - r̂^{off}_{t,i}‖ ≤ D_r` for every expert `i` and every `0 ≤ t ≤ T`. -/
def BoundedResiduals {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (rOff : Fin N → ℤ → EuclideanSpace ℝ (Fin n)) (Dr : ℝ) (T : ℕ) : Prop :=
  0 < Dr ∧ ∀ i : Fin N, ∀ t : ℤ, 0 ≤ t → t ≤ (T : ℤ) → ‖r t - rOff i t‖ ≤ Dr

/-- Uniformly bounded residuals across all integer times `t` (including the initial history
`t ∈ {-(p-1), ..., -1}` used to form `z_{0,i}`). -/
def UniformlyBoundedResiduals {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (rOff : Fin N → ℤ → EuclideanSpace ℝ (Fin n)) (Dr : ℝ) : Prop :=
  0 < Dr ∧ ∀ i : Fin N, ∀ t : ℤ, ‖r t - rOff i t‖ ≤ Dr

/-- `UniformlyBoundedResiduals` implies `BoundedResiduals` for every horizon `T`. -/
theorem UniformlyBoundedResiduals.boundedResiduals {n N : ℕ}
    {r : ℤ → EuclideanSpace ℝ (Fin n)} {rOff : Fin N → ℤ → EuclideanSpace ℝ (Fin n)}
    {Dr : ℝ} (h : UniformlyBoundedResiduals r rOff Dr) (T : ℕ) :
    BoundedResiduals r rOff Dr T :=
  ⟨h.1, fun i t _ _ ↦ h.2 i t⟩

/-! ### Residual Error Learning and Algorithm 1 (`Section 3.1`) -/

/-- Residual error `e_{t,i} = r_t - r̂^{off}_{t,i}` (`Equation (4)`). -/
def residualError {n : ℕ} (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  r t - rOff_i t

/-- Definitional unfolding of `residualError`. -/
theorem residualError_def {n : ℕ} (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    residualError r rOff_i t = r t - rOff_i t := by
  unfold residualError
  rfl

/-- Augmented expert prediction `r̂_{t,i} = ê_{t,i} + r̂^{off}_{t,i}` (`Equation (5)`). -/
def augmentedPred {n : ℕ} (rOff_i eHat_i : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  eHat_i t + rOff_i t

/-- Loss equivalence `ℓ_t(r̂_{t,i}) = ‖e_{t,i} - ê_{t,i}‖^2` (`Section 3.1`). -/
theorem sqLoss_augmentedPred_eq {n : ℕ}
    (r rOff_i eHat_i : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    sqLoss (r t) (augmentedPred rOff_i eHat_i t) =
      sqLoss (residualError r rOff_i t) (eHat_i t) := by
  unfold sqLoss augmentedPred residualError
  congr 1
  abel

/-- Past residual regressor vector `z_{t,i} = [e_{t-p+1,i}ᵀ, ..., e_{t,i}ᵀ]ᵀ ∈ ℝ^{np}`
(`Equation (6)`). -/
noncomputable def residualRegressor (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (t : ℤ) : EuclideanSpace ℝ (Fin (n * p)) :=
  stackPast n p (residualError r rOff_i) t

/-- Constraint set `𝒮 = {M ∈ ℝ^{n × np} : ‖M‖ ≤ D}` (`Section 3.1`). -/
def predictorConstraintSet (n p : ℕ) (D : ℝ) : Set (Matrix (Fin n) (Fin (n * p)) ℝ) :=
  {M | spectralNorm M ≤ D}

/-- Membership characterization for `predictorConstraintSet`. -/
@[simp]
theorem mem_predictorConstraintSet_iff {n p : ℕ} {D : ℝ}
    {M : Matrix (Fin n) (Fin (n * p)) ℝ} :
    M ∈ predictorConstraintSet n p D ↔ spectralNorm M ≤ D := by
  unfold predictorConstraintSet
  rfl

/-- For `0 ≤ D`, the zero matrix belongs to `predictorConstraintSet n p D`. -/
theorem zero_mem_predictorConstraintSet (n p : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    (0 : Matrix (Fin n) (Fin (n * p)) ℝ) ∈ predictorConstraintSet n p D := by
  simp [hD]

/-- `predictorConstraintSet n p D` is closed in `Matrix (Fin n) (Fin (n * p)) ℝ`. -/
theorem isClosed_predictorConstraintSet (n p : ℕ) (D : ℝ) :
    IsClosed (predictorConstraintSet n p D) := by
  have hlin : IsLinearMap ℝ
      (fun M : Matrix (Fin n) (Fin (n * p)) ℝ ↦
        (Matrix.toEuclideanLin M).toContinuousLinearMap) := by
    refine ⟨fun A B ↦ ?_, fun c A ↦ ?_⟩
    · ext x
      simp
    · ext x
      simp
  have hcont : Continuous
      (fun M : Matrix (Fin n) (Fin (n * p)) ℝ ↦
        (Matrix.toEuclideanLin M).toContinuousLinearMap) :=
    hlin.mk'.continuous_of_finiteDimensional
  exact isClosed_le (continuous_norm.comp hcont) continuous_const

/-- `predictorConstraintSet n p D` is convex. -/
theorem convex_predictorConstraintSet (n p : ℕ) (D : ℝ) :
    Convex ℝ (predictorConstraintSet n p D) := by
  intro A hA B hB a b ha hb hab
  rw [mem_predictorConstraintSet_iff, spectralNorm_def] at hA hB ⊢
  have hmap :
      (Matrix.toEuclideanLin (a • A + b • B)).toContinuousLinearMap =
        a • (Matrix.toEuclideanLin A).toContinuousLinearMap +
          b • (Matrix.toEuclideanLin B).toContinuousLinearMap := by
    ext x
    simp
  rw [hmap]
  calc
    ‖a • (Matrix.toEuclideanLin A).toContinuousLinearMap +
        b • (Matrix.toEuclideanLin B).toContinuousLinearMap‖
      ≤ ‖a • (Matrix.toEuclideanLin A).toContinuousLinearMap‖ +
          ‖b • (Matrix.toEuclideanLin B).toContinuousLinearMap‖ := norm_add_le _ _
    _ = a * ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ +
          b * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * D + b * D := by gcongr
    _ = D := by
        calc a * D + b * D = (a + b) * D := by ring
          _ = D := by rw [hab, one_mul]

/-- Discounted cumulative squared residual error `J_t(M) = ∑_{τ=1}^t γ^{t-τ} ‖e_τ - M z_{τ-1}‖^2`
(`Equation (7)`). -/
noncomputable def discountedRLSCost (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) : ℝ :=
  ∑ τ ∈ Finset.Icc 1 t,
    γ ^ (t - τ) *
      sqLoss (residualError r rOff_i (τ : ℤ))
        (matMulVecEuc M (residualRegressor n p r rOff_i ((τ : ℤ) - 1)))

/-- Regularized discounted RLS objective `J_t(M) + γ^t ε ‖M‖_F^2` (`Equation (7)`). -/
noncomputable def regDiscountedRLSCost (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) : ℝ :=
  discountedRLSCost n p r rOff_i γ t M + γ ^ t * ε * frobeniusNormSq M

/-- Recursive covariance / information matrix `P_{t,i}` in `Algorithm 1` (`P_0 = ε I`,
`P_t = γ P_{t-1} + z_{t-1} z_{t-1}ᵀ`). -/
noncomputable def rlsGramMatrix (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) : ℕ → Matrix (Fin (n * p)) (Fin (n * p)) ℝ :=
  Matrix.discountedGramSeq γ ε (fun s ↦ (residualRegressor n p r rOff_i (s : ℤ)).ofLp)

/-- Initial covariance matrix `P_{0,i} = ε I_{np}` in `Algorithm 1`. -/
@[simp]
theorem rlsGramMatrix_zero (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) :
    rlsGramMatrix n p r rOff_i γ ε 0 = ε • (1 : Matrix (Fin (n * p)) (Fin (n * p)) ℝ) :=
  Matrix.discountedGramSeq_zero γ ε _

/-- One-step covariance recursion `P_{t+1,i} = γ P_{t,i} + z_{t,i} z_{t,i}ᵀ` (`Algorithm 1`). -/
theorem rlsGramMatrix_succ (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) :
    rlsGramMatrix n p r rOff_i γ ε (t + 1) =
      γ • rlsGramMatrix n p r rOff_i γ ε t +
        Matrix.vecMulVec (residualRegressor n p r rOff_i (t : ℤ)).ofLp
          (residualRegressor n p r rOff_i (t : ℤ)).ofLp :=
  Matrix.discountedGramSeq_succ γ ε _ t

/-- Positive definiteness of `rlsGramMatrix` for `0 < ε` and `0 < γ`. -/
theorem rlsGramMatrix_posDef (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (t : ℕ) :
    (rlsGramMatrix n p r rOff_i γ ε t).PosDef :=
  Matrix.discountedGramSeq_posDef hε hγ _ t

/-- Unconstrained RLS update
`M̂⋆_{t+1,i} = M̂_{t,i} + (e_{t,i} - M̂_{t,i} z_{t-1,i}) z_{t-1,i}ᵀ P_{t,i}⁻¹` for `t ≥ 1`
(`Algorithm 1`, line 8). -/
noncomputable def rlsUnconstrainedStep (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) (Mhat : Matrix (Fin n) (Fin (n * p)) ℝ) :
    Matrix (Fin n) (Fin (n * p)) ℝ :=
  let z := residualRegressor n p r rOff_i ((t : ℤ) - 1)
  let e := residualError r rOff_i (t : ℤ)
  let err := (e - matMulVecEuc Mhat z).ofLp
  let P := rlsGramMatrix n p r rOff_i γ ε t
  Mhat + Matrix.vecMulVec err z.ofLp * P⁻¹

/-- `Mproj` is a `P`-weighted Frobenius projection of `Mstar` onto `S` (`Algorithm 1`, line 9). -/
def IsWeightedFrobeniusProj {n m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (S : Set (Matrix (Fin n) (Fin m) ℝ))
    (Mstar Mproj : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Mproj ∈ S ∧ ∀ M ∈ S,
    weightedFrobeniusNormSq P (Mproj - Mstar) ≤ weightedFrobeniusNormSq P (M - Mstar)

/-- Predicate characterizing a valid sequence of iterates `M̂_{t,i}` generated by `Algorithm 1`
(initialized with `M̂_{1,i} ∈ 𝒮` and updated at each `t ≥ 1` by weighted Frobenius projection of
`M̂⋆_{t+1,i}` onto `𝒮`). -/
def IsRLSIterateSeq (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε D : ℝ) (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) : Prop :=
  Mhat 1 ∈ predictorConstraintSet n p D ∧
    ∀ t : ℕ, 1 ≤ t →
      IsWeightedFrobeniusProj (rlsGramMatrix n p r rOff_i γ ε t)
        (predictorConstraintSet n p D)
        (rlsUnconstrainedStep n p r rOff_i γ ε t (Mhat t))
        (Mhat (t + 1))

/-- One-step-ahead residual prediction `ê_{t,i} = M̂_{t,i} z_{t-1,i}` (`Algorithm 1`, line 4, and
`Equation (8)`). -/
noncomputable def rlsResidualPred (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t : ℤ) - 1))

/-- Augmented expert prediction `r̂_{t,i} = ê_{t,i} + r̂^{off}_{t,i}` (`Equation (5)` and
`Algorithm 2`, line 3). -/
noncomputable def orlExpertPred (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  rlsResidualPred n p r rOff_i Mhat t + rOff_i (t : ℤ)

/-! ### Meta-Algorithm with Multiple Experts (`Section 3.2`, Algorithm 2) -/

/-- Zero-indexed loss sequence `s ↦ ℓ_{s+1}(r̂_{s+1,i})` fed into `Optimization.hedgeWeights`. -/
noncomputable def expertLossSeq {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n)) (s : ℕ) (i : Fin N) : ℝ :=
  sqLoss (r ((s + 1 : ℕ) : ℤ)) (expertPred (s + 1) i)

/-- Softmax expert weights `w_{t,i}` of `Algorithm 2` (`w_{1,i} = 1/N`, `Equation (8)`). -/
noncomputable def orlExpertWeights {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (t : ℕ) (i : Fin N) : ℝ :=
  Optimization.hedgeWeights (expertLossSeq r expertPred) lam (t - 1) i

/-- Initial uniform weights `w_{1,i} = 1 / N` in `Algorithm 2`. -/
@[simp]
theorem orlExpertWeights_one {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n)) (lam : ℝ) (i : Fin N) :
    orlExpertWeights r expertPred lam 1 i = 1 / (N : ℝ) := by
  unfold orlExpertWeights
  simp

/-- Aggregate ORL prediction `r̂_t = ∑_{i=1}^N w_{t,i} r̂_{t,i}` (`Equation (9)` and `Algorithm 2`,
line 4). -/
noncomputable def orlAggregatePred {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  Optimization.hedgePred (expertLossSeq r expertPred) lam
    (fun s i ↦ expertPred (s + 1) i) (t - 1)

/-- Cumulative loss `ℒ_T` of the aggregate ORL prediction `r̂_{1:T}` (`Equation (2)`). -/
noncomputable def orlCumulativeLoss {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (T : ℕ) : ℝ :=
  cumulativeLoss (fun t ↦ r (t : ℤ)) (orlAggregatePred r expertPred lam) T

/-! ### Benchmark Comparators, Path Length, ADE, and `k`-Step-Ahead RLS
(`Section 4`, `5.3`, `Appendix B`) -/

/-- Comparator prediction `r̃_{t,i}(M_{t,i}) = M_{t,i} z_{t-1,i} + r̂^{off}_{t,i}` (`Section 4`). -/
noncomputable def comparatorPred (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  matMulVecEuc (Mseq t) (residualRegressor n p r rOff_i ((t : ℤ) - 1)) + rOff_i (t : ℤ)

/-- Cumulative loss `ℒ_T(M_{1:T,i}) = ∑_{t=1}^T ℓ_t(r̃_{t,i}(M_{t,i}))` of a comparator sequence
(`Section 4`). -/
noncomputable def comparatorCumulativeLoss (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (T : ℕ) : ℝ :=
  cumulativeLoss (fun t ↦ r (t : ℤ)) (comparatorPred n p r rOff_i Mseq) T

/-- Frobenius path length `V_{T,i} = ∑_{t=1}^{T-1} ‖M_{t+1,i} - M_{t,i}‖_F` (`Equation (10)`). -/
noncomputable def pathLength {n m : ℕ} (Mseq : ℕ → Matrix (Fin n) (Fin m) ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (T - 1), frobeniusNorm (Mseq (t + 1) - Mseq t)

/-- Admissibility of a comparator sequence `M_{1:T,i}` with respect to `𝒮` and path-length budget
`V_T` (`Equation (11)`). -/
def IsAdmissibleComparator (n p : ℕ) (D VT : ℝ) (T : ℕ)
    (Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) : Prop :=
  (∀ t ∈ Finset.Icc 1 T, Mseq t ∈ predictorConstraintSet n p D) ∧ pathLength Mseq T ≤ VT

/-- Average Displacement Error `ADE = (1 / T) ∑_{t=1}^T ℓ_t(r̂_t)` (`Section 5.3`). -/
noncomputable def averageDisplacementError {n : ℕ} (r rHat : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * cumulativeLoss r rHat T

/-- `k`-step-ahead discounted least-squares cost `J_{t,k}(M)` (`Appendix B`, `Equation (13)`). -/
noncomputable def kStepRLSCost (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) : ℝ :=
  ∑ τ ∈ Finset.range (t / k),
    γ ^ τ *
      sqLoss (residualError r rOff_i ((t - τ * k : ℕ) : ℤ))
        (matMulVecEuc M (residualRegressor n p r rOff_i ((t - (τ + 1) * k : ℕ) : ℤ)))

/-- Regularized `k`-step-ahead objective `J_{t,k}(M) + γ^{⌊t/k⌋} ε ‖M‖_F^2`
(`Appendix B`, `Equation (13)`). -/
noncomputable def regKStepRLSCost (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) : ℝ :=
  kStepRLSCost n p k r rOff_i γ t M + γ ^ (t / k) * ε * frobeniusNormSq M

/-- Covariance matrix `P_{t,i}` in `k`-step-ahead RLS (`Algorithm 3`), maintained independently
across the `k` residue classes modulo `k`. -/
noncomputable def kStepGramMatrix (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) : Matrix (Fin (n * p)) (Fin (n * p)) ℝ :=
  Matrix.discountedGramSeq γ ε
    (fun m ↦ (residualRegressor n p r rOff_i ((t % k + m * k : ℕ) : ℤ)).ofLp)
    (t / k)

/-- Unconstrained `k`-step-ahead RLS update `M̂⋆_{t+k,i}` (`Algorithm 3`, line 8). -/
noncomputable def kStepRLSUnconstrainedStep (n p k : ℕ)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) :
    Matrix (Fin n) (Fin (n * p)) ℝ :=
  let z := residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ)
  let e := residualError r rOff_i (t : ℤ)
  let err := (e - matMulVecEuc (Mhat t) z).ofLp
  let P := kStepGramMatrix n p k r rOff_i γ ε t
  Mhat t + Matrix.vecMulVec err z.ofLp * P⁻¹

/-- Predicate characterizing a valid iterate sequence of `Algorithm 3` (`k`-step-ahead RLS). -/
def IsKStepRLSIterateSeq (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε D : ℝ) (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) : Prop :=
  (∀ j : ℕ, j < k → Mhat (j + k) ∈ predictorConstraintSet n p D) ∧
    ∀ t : ℕ, k ≤ t →
      IsWeightedFrobeniusProj (kStepGramMatrix n p k r rOff_i γ ε t)
        (predictorConstraintSet n p D)
        (kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat)
        (Mhat (t + k))

/-- `k`-step-ahead residual prediction `ê_{t,i} = M̂_{t,i} z_{t-k,i}` (`Algorithm 3`, line 4). -/
noncomputable def kStepRLSResidualPred (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ))

/-- `k`-step-ahead path length `V^k_{T,i} = ∑_{t=k}^{T-k} ‖M_{t+k,i} - M_{t,i}‖_F`
(`Appendix B`). -/
noncomputable def kStepPathLength {n m : ℕ} (k : ℕ) (Mseq : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc k (T - k), frobeniusNorm (Mseq (t + k) - Mseq t)

/-! ### Definitional Unfolding API for Downstream Modules -/

/-- Definitional unfolding of `augmentedPred`. -/
theorem augmentedPred_def {n : ℕ} (rOff_i eHat_i : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    augmentedPred rOff_i eHat_i t = eHat_i t + rOff_i t := by
  unfold augmentedPred
  rfl

/-- Definitional unfolding of `residualRegressor`. -/
theorem residualRegressor_def (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) (t : ℤ) :
    residualRegressor n p r rOff_i t = stackPast n p (residualError r rOff_i) t := by
  unfold residualRegressor
  rfl

/-- Definitional unfolding of `discountedRLSCost`. -/
theorem discountedRLSCost_def (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    discountedRLSCost n p r rOff_i γ t M =
      ∑ τ ∈ Finset.Icc 1 t,
        γ ^ (t - τ) *
          sqLoss (residualError r rOff_i (τ : ℤ))
            (matMulVecEuc M (residualRegressor n p r rOff_i ((τ : ℤ) - 1))) := by
  unfold discountedRLSCost
  rfl

/-- Definitional unfolding of `regDiscountedRLSCost`. -/
theorem regDiscountedRLSCost_def (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    regDiscountedRLSCost n p r rOff_i γ ε t M =
      discountedRLSCost n p r rOff_i γ t M + γ ^ t * ε * frobeniusNormSq M := by
  unfold regDiscountedRLSCost
  rfl

/-- Definitional unfolding of `rlsUnconstrainedStep`. -/
theorem rlsUnconstrainedStep_def (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) (Mhat : Matrix (Fin n) (Fin (n * p)) ℝ) :
    rlsUnconstrainedStep n p r rOff_i γ ε t Mhat =
      Mhat +
        Matrix.vecMulVec
          (residualError r rOff_i (t : ℤ) -
            matMulVecEuc Mhat (residualRegressor n p r rOff_i ((t : ℤ) - 1))).ofLp
          (residualRegressor n p r rOff_i ((t : ℤ) - 1)).ofLp *
          (rlsGramMatrix n p r rOff_i γ ε t)⁻¹ := by
  unfold rlsUnconstrainedStep
  rfl

/-- Definitional characterization of `IsWeightedFrobeniusProj`. -/
theorem isWeightedFrobeniusProj_iff {n m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    {S : Set (Matrix (Fin n) (Fin m) ℝ)} {Mstar Mproj : Matrix (Fin n) (Fin m) ℝ} :
    IsWeightedFrobeniusProj P S Mstar Mproj ↔
      Mproj ∈ S ∧ ∀ M ∈ S,
        weightedFrobeniusNormSq P (Mproj - Mstar) ≤ weightedFrobeniusNormSq P (M - Mstar) := by
  unfold IsWeightedFrobeniusProj
  rfl

/-- Definitional characterization of `IsRLSIterateSeq`. -/
theorem isRLSIterateSeq_iff {n p : ℕ} {r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)}
    {γ ε D : ℝ} {Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ} :
    IsRLSIterateSeq n p r rOff_i γ ε D Mhat ↔
      Mhat 1 ∈ predictorConstraintSet n p D ∧
        ∀ t : ℕ, 1 ≤ t →
          IsWeightedFrobeniusProj (rlsGramMatrix n p r rOff_i γ ε t)
            (predictorConstraintSet n p D)
            (rlsUnconstrainedStep n p r rOff_i γ ε t (Mhat t))
            (Mhat (t + 1)) := by
  unfold IsRLSIterateSeq
  rfl

/-- Definitional unfolding of `rlsResidualPred`. -/
theorem rlsResidualPred_def (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (t : ℕ) :
    rlsResidualPred n p r rOff_i Mhat t =
      matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t : ℤ) - 1)) := by
  unfold rlsResidualPred
  rfl

/-- Definitional unfolding of `orlExpertPred`. -/
theorem orlExpertPred_def (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (t : ℕ) :
    orlExpertPred n p r rOff_i Mhat t =
      rlsResidualPred n p r rOff_i Mhat t + rOff_i (t : ℤ) := by
  unfold orlExpertPred
  rfl

/-- Definitional unfolding of `expertLossSeq`. -/
theorem expertLossSeq_def {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n)) (s : ℕ) (i : Fin N) :
    expertLossSeq r expertPred s i = sqLoss (r ((s + 1 : ℕ) : ℤ)) (expertPred (s + 1) i) := by
  unfold expertLossSeq
  rfl

/-- Definitional unfolding of `orlExpertWeights`. -/
theorem orlExpertWeights_def {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (t : ℕ) (i : Fin N) :
    orlExpertWeights r expertPred lam t i =
      Optimization.hedgeWeights (expertLossSeq r expertPred) lam (t - 1) i := by
  unfold orlExpertWeights
  rfl

/-- Definitional unfolding of `orlAggregatePred`. -/
theorem orlAggregatePred_def {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (t : ℕ) :
    orlAggregatePred r expertPred lam t =
      Optimization.hedgePred (expertLossSeq r expertPred) lam
        (fun s i ↦ expertPred (s + 1) i) (t - 1) := by
  unfold orlAggregatePred
  rfl

/-- Definitional unfolding of `orlCumulativeLoss`. -/
theorem orlCumulativeLoss_def {n N : ℕ} (r : ℤ → EuclideanSpace ℝ (Fin n))
    (expertPred : ℕ → Fin N → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (T : ℕ) :
    orlCumulativeLoss r expertPred lam T =
      cumulativeLoss (fun t ↦ r (t : ℤ)) (orlAggregatePred r expertPred lam) T := by
  unfold orlCumulativeLoss
  rfl

/-- Definitional unfolding of `comparatorPred`. -/
theorem comparatorPred_def (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (t : ℕ) :
    comparatorPred n p r rOff_i Mseq t =
      matMulVecEuc (Mseq t) (residualRegressor n p r rOff_i ((t : ℤ) - 1)) + rOff_i (t : ℤ) := by
  unfold comparatorPred
  rfl

/-- Definitional unfolding of `comparatorCumulativeLoss`. -/
theorem comparatorCumulativeLoss_def (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (T : ℕ) :
    comparatorCumulativeLoss n p r rOff_i Mseq T =
      cumulativeLoss (fun t ↦ r (t : ℤ)) (comparatorPred n p r rOff_i Mseq) T := by
  unfold comparatorCumulativeLoss
  rfl

/-- Definitional unfolding of `pathLength`. -/
theorem pathLength_def {n m : ℕ} (Mseq : ℕ → Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    pathLength Mseq T = ∑ t ∈ Finset.Icc 1 (T - 1), frobeniusNorm (Mseq (t + 1) - Mseq t) := by
  unfold pathLength
  rfl

/-- Definitional characterization of `IsAdmissibleComparator`. -/
theorem isAdmissibleComparator_iff {n p : ℕ} {D VT : ℝ} {T : ℕ}
    {Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ} :
    IsAdmissibleComparator n p D VT T Mseq ↔
      (∀ t ∈ Finset.Icc 1 T, Mseq t ∈ predictorConstraintSet n p D) ∧ pathLength Mseq T ≤ VT := by
  unfold IsAdmissibleComparator
  rfl

/-- Definitional unfolding of `averageDisplacementError`. -/
theorem averageDisplacementError_def {n : ℕ} (r rHat : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    averageDisplacementError r rHat T = (1 / (T : ℝ)) * cumulativeLoss r rHat T := by
  unfold averageDisplacementError
  rfl

/-- Definitional unfolding of `kStepRLSCost`. -/
theorem kStepRLSCost_def (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    kStepRLSCost n p k r rOff_i γ t M =
      ∑ τ ∈ Finset.range (t / k),
        γ ^ τ *
          sqLoss (residualError r rOff_i ((t - τ * k : ℕ) : ℤ))
            (matMulVecEuc M (residualRegressor n p r rOff_i ((t - (τ + 1) * k : ℕ) : ℤ))) := by
  unfold kStepRLSCost
  rfl

/-- Definitional unfolding of `regKStepRLSCost`. -/
theorem regKStepRLSCost_def (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    regKStepRLSCost n p k r rOff_i γ ε t M =
      kStepRLSCost n p k r rOff_i γ t M + γ ^ (t / k) * ε * frobeniusNormSq M := by
  unfold regKStepRLSCost
  rfl

/-- Definitional unfolding of `kStepGramMatrix`. -/
theorem kStepGramMatrix_def (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) :
    kStepGramMatrix n p k r rOff_i γ ε t =
      Matrix.discountedGramSeq γ ε
        (fun m ↦ (residualRegressor n p r rOff_i ((t % k + m * k : ℕ) : ℤ)).ofLp)
        (t / k) := by
  unfold kStepGramMatrix
  rfl

/-- Definitional unfolding of `kStepRLSUnconstrainedStep`. -/
theorem kStepRLSUnconstrainedStep_def (n p k : ℕ)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) (t : ℕ) (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) :
    kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat =
      Mhat t +
        Matrix.vecMulVec
          (residualError r rOff_i (t : ℤ) -
            matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ))).ofLp
          (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ)).ofLp *
          (kStepGramMatrix n p k r rOff_i γ ε t)⁻¹ := by
  unfold kStepRLSUnconstrainedStep
  rfl

/-- Definitional characterization of `IsKStepRLSIterateSeq`. -/
theorem isKStepRLSIterateSeq_iff {n p k : ℕ} {r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)}
    {γ ε D : ℝ} {Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ} :
    IsKStepRLSIterateSeq n p k r rOff_i γ ε D Mhat ↔
      (∀ j : ℕ, j < k → Mhat (j + k) ∈ predictorConstraintSet n p D) ∧
        ∀ t : ℕ, k ≤ t →
          IsWeightedFrobeniusProj (kStepGramMatrix n p k r rOff_i γ ε t)
            (predictorConstraintSet n p D)
            (kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat)
            (Mhat (t + k)) := by
  unfold IsKStepRLSIterateSeq
  rfl

/-- Definitional unfolding of `kStepRLSResidualPred`. -/
theorem kStepRLSResidualPred_def (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (t : ℕ) :
    kStepRLSResidualPred n p k r rOff_i Mhat t =
      matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ)) := by
  unfold kStepRLSResidualPred
  rfl

/-- Definitional unfolding of `kStepPathLength`. -/
theorem kStepPathLength_def {n m : ℕ} (k : ℕ) (Mseq : ℕ → Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    kStepPathLength k Mseq T =
      ∑ t ∈ Finset.Icc k (T - k), frobeniusNorm (Mseq (t + k) - Mseq t) := by
  unfold kStepPathLength
  rfl

end Papers.arxiv_2409_04069

end
