module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v4),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2510_21691.RegressionCalibration

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_21691.LipschitzLowerBounds

/-!
# Worked Calibration Bounds for DeepSets and Point-Cloud Regression

Worked classification and regression calibration examples of Edward Berman, Jacob Ginesin, Marco
Pacini, and Robin Walters, *On Uncertainty Calibration for Equivariant Functions*
(`arXiv:2510.21691v4`), proved under standard Lean axioms.

## Source correspondence

* Section 4.6, Example 5 (`ex:deep_sets`, `eq:lip_hp`, `main.tex:691-740`): `permRows`,
  `permMatrix_mul_eq_permRows_inv`, `permVec`, `onesVec`, `onesReadoutCLM`, `onesMatrixCLM`,
  `deepSetsMatrix`, `deepSetsMatrix_equivariant`, `deepSetsLayer`,
  `deepSetsLayer_permVec_and_norm`, `reluVec`, `reluVec_permVec_and_lipschitz`,
  `norm_onesMatrixCLM_and_id`, `norm_onesReadoutCLM`, `deepSetsConfidence`,
  `deepSetsConfidence_invariant`, `lipschitzWith_deepSetsConfidence`, `deepSetsProb`,
  `sum_deepSetsProb`, `deepSetsLabel`, `isOrbitDecomposition_perm_fin_four`,
  `deepSets_orbitDensity_dissent_and_lower_bound`, `accCls_deepSets_bounds_of_isInvariant`,
  `integral_Icc_quarter_linear_and_three_hundredths`,
  `deepSets_lipschitz_24_reciprocal_and_integral`, `ece_deepSets_discrete_lower_bound`,
  `ece_deepSetsConfidence_discrete_lower_bound`.
* Section 5.4, Example 6 & Figure 5 (`ex:invariant_regression`, `fig:spectra`,
  `main.tex:900-926`): `PointCloud5`, `pointCloud5Prob`, `pointCloud5Prob_nonneg_and_sum`,
  `isOrbitDecomposition_pointCloud5`, `pointCloud5GroundTruth`,
  `pointCloud5GroundTruth_not_isInvariant_and_ncard`, `pointCloud5OptimalMean`,
  `pointCloud5VarPred`, `isInvariant_pointCloud5_predictors`, `pointCloud5VarMeasure`,
  `map_pointCloud5VarPred_eq`, `pointCloud5FiberDensity`, `pointCloud5Kernel`,
  `orbitDensity_and_variance_pointCloud5`, `fiberErrReg_pointCloud5_fibers`,
  `gence_pointCloud5_bounds_and_limits`, `exists_pointCloud5_parameters`.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

/-! ### Shallow permutation-invariant DeepSets network and Lipschitz bounds -/

/-- Left row-permutation `(π, A) ↦ (i, j ↦ A (π⁻¹ i) j)` on `Matrix (Fin n) (Fin d) ℝ`. -/
def permRows {n d : ℕ} (π : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d) ℝ := fun i j ↦ A (π⁻¹ i) j
/-- Left multiplication by `π.permMatrix ℝ` permutes rows via `π⁻¹`. -/
theorem permMatrix_mul_eq_permRows_inv {n d : ℕ} (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin d) ℝ) : π.permMatrix ℝ * A = permRows π⁻¹ A := by
  ext i j; simp [Matrix.mul_apply, Equiv.Perm.permMatrix, permRows]
/-- Left coordinate-permutation `(π, x) ↦ (i ↦ x (π⁻¹ i))` on `EuclideanSpace ℝ (Fin n)`. -/
def permVec {n : ℕ} (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ x (π⁻¹ i)
@[simp] theorem permVec_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : permVec π x i = x (π⁻¹ i) := by rfl
/-- Coordinate permutation respects multiplication and is an `L²` isometry. -/
theorem permVec_mul_and_norm {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permVec (π₁ * π₂) x = permVec π₁ (permVec π₂ x) ∧ ‖permVec π₁ x‖ = ‖x‖ :=
  ⟨rfl, by rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]; exact Equiv.sum_comp π₁⁻¹ fun i ↦ ‖x.ofLp i‖ ^ 2⟩
/-- The all-ones vector `(1, …, 1) ∈ EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ 1
@[simp] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl
/-- All-ones linear readout functional `1ᵀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ`. -/
noncomputable def onesReadoutCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (onesVec n)
@[simp] theorem onesReadoutCLM_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    onesReadoutCLM n x = ∑ i, x i := by
  rw [onesReadoutCLM, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]
/-- `onesReadoutCLM n` is invariant under coordinate permutations `permVec π`. -/
theorem onesReadoutCLM_permVec {n : ℕ} (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    onesReadoutCLM n (permVec π x) = onesReadoutCLM n x := by
  rw [onesReadoutCLM_apply, onesReadoutCLM_apply]; exact Equiv.sum_comp π⁻¹ fun i ↦ x i
private theorem norm_onesVec (n : ℕ) : ‖onesVec n‖ = √(n : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (onesVec n)), PiLp.norm_sq_eq_of_L2]; simp
/-- Operator norm `‖onesReadoutCLM n‖ = √n`, strictly inside `(489/100, 49/10)` at `n = 24`. -/
theorem norm_onesReadoutCLM (n : ℕ) :
    ‖onesReadoutCLM n‖ = √(n : ℝ) ∧
      (489 / 100 : ℝ) < ‖onesReadoutCLM 24‖ ∧ ‖onesReadoutCLM 24‖ < 49 / 10 := by
  have h (m : ℕ) : ‖onesReadoutCLM m‖ = √(m : ℝ) := by
    rw [onesReadoutCLM, innerSL_apply_norm, norm_onesVec]
  refine ⟨h n, ?_, ?_⟩ <;> [rw [h 24, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 489 / 100)];
    rw [h 24, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 10)]] <;>
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
/-- Rank-one all-ones continuous linear operator `11ᵀ` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def onesMatrixCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (onesReadoutCLM n).smulRight (onesVec n)
/-- Operator norms `‖onesMatrixCLM n‖ = n` (`24` at `n = 24`) and `‖id‖ = 1` for `1 ≤ n`. -/
theorem norm_onesMatrixCLM_and_id (n : ℕ) (hn : 1 ≤ n) :
    ‖onesMatrixCLM n‖ = (n : ℝ) ∧ ‖onesMatrixCLM 24‖ = 24 ∧
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have h (m : ℕ) : ‖onesMatrixCLM m‖ = (m : ℝ) := by
    rw [onesMatrixCLM, ContinuousLinearMap.norm_smulRight_apply, (norm_onesReadoutCLM m).1,
      norm_onesVec, Real.mul_self_sqrt (Nat.cast_nonneg m)]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, onesVec n, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h; norm_num at h0⟩
  exact ⟨h n, by simpa using h 24, ContinuousLinearMap.norm_id⟩
/-- Matrix representation `W = tanh(w₁) I + tanh(w₂) 11ᵀ` of the DeepSets linear layer. -/
noncomputable def deepSetsMatrix (n : ℕ) (w₁ w₂ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Real.tanh w₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + Real.tanh w₂ • Matrix.of (fun _ _ ↦ (1 : ℝ))
/-- Matrix and row permutation equivariance for `deepSetsMatrix`. -/
theorem deepSetsMatrix_equivariant {n d : ℕ} (w₁ w₂ : ℝ) (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin d) ℝ) :
    deepSetsMatrix n w₁ w₂ * (π.permMatrix ℝ * A) =
        π.permMatrix ℝ * (deepSetsMatrix n w₁ w₂ * A) ∧
      deepSetsMatrix n w₁ w₂ * permRows π A = permRows π (deepSetsMatrix n w₁ w₂ * A) := by
  have hcomm (ρ : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin d) ℝ) :
      deepSetsMatrix n w₁ w₂ * (ρ.permMatrix ℝ * B) =
        ρ.permMatrix ℝ * (deepSetsMatrix n w₁ w₂ * B) := by
    have h11 : Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) * ρ.permMatrix ℝ =
        ρ.permMatrix ℝ * Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) := by
      ext i k; trans (1 : ℝ)
      · rw [Matrix.mul_apply, ← Equiv.sum_comp ρ⁻¹]; simp [Equiv.Perm.permMatrix]
      · simp [Matrix.mul_apply, Equiv.Perm.permMatrix]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; congr 1
    rw [deepSetsMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h11]
  have h := hcomm π⁻¹ A
  rw [permMatrix_mul_eq_permRows_inv, permMatrix_mul_eq_permRows_inv, inv_inv] at h
  exact ⟨hcomm π A, h⟩

/-- Continuous linear DeepSets layer `x ↦ tanh(w₁) x + tanh(w₂) (11ᵀ x)`. -/
noncomputable def deepSetsLayer (n : ℕ) (w₁ w₂ : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Real.tanh w₁ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
    Real.tanh w₂ • onesMatrixCLM n
@[simp] theorem deepSetsLayer_apply (n : ℕ) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deepSetsLayer n w₁ w₂ x = Real.tanh w₁ • x + (Real.tanh w₂ * ∑ j, x j) • onesVec n := by
  simp [deepSetsLayer, onesMatrixCLM, smul_smul]
/-- Vector permutation equivariance and operator-norm upper bound for `deepSetsLayer`. -/
theorem deepSetsLayer_permVec_and_norm (n : ℕ) (w₁ w₂ : ℝ) (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    deepSetsLayer n w₁ w₂ (permVec π x) = permVec π (deepSetsLayer n w₁ w₂ x) ∧
      ‖deepSetsLayer n w₁ w₂‖ ≤ |Real.tanh w₁| + |Real.tanh w₂| * (n : ℝ) := by
  refine ⟨by ext i; simp only [deepSetsLayer_apply, permVec_apply, PiLp.add_apply,
    PiLp.smul_apply, onesVec_apply, smul_eq_mul, Equiv.sum_comp π⁻¹ fun j ↦ x j], ?_⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, onesMatrixCLM,
    ContinuousLinearMap.norm_smulRight_apply, (norm_onesReadoutCLM n).1, norm_onesVec,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]
  nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)),
    abs_nonneg (Real.tanh w₁)]

/-- Coordinatewise ReLU nonlinearity `x ↦ (max(x_i, 0))_i` on `EuclideanSpace ℝ (Fin n)`. -/
def reluVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ max (x i) 0
@[simp] theorem reluVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reluVec x i = max (x i) 0 := by rfl
/-- Coordinatewise ReLU commutes with `permVec π` and is `1`-Lipschitz. -/
theorem reluVec_permVec_and_lipschitz (n : ℕ) (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    reluVec (permVec π x) = permVec π (reluVec x) ∧ LipschitzWith 1 (reluVec (n := n)) := by
  refine ⟨by ext i; simp, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖reluVec u - reluVec v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, reluVec_apply, reluVec_apply, Real.norm_eq_abs,
      Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [max_def, max_def, abs_le]; split_ifs <;> constructor <;>
      linarith [le_abs_self (u i - v i), neg_le_abs (u i - v i)]
  nlinarith [norm_nonneg (reluVec u - reluVec v), norm_nonneg (u - v)]

/-- Two-layer permutation-invariant DeepSets scalar readout
`h_P(x) = tanh(w₃) 1ᵀ ReLU((tanh(w₁) I + tanh(w₂) 11ᵀ) x)`. -/
noncomputable def deepSetsConfidence (n : ℕ) (w₁ w₂ w₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.tanh w₃ * onesReadoutCLM n (reluVec (deepSetsLayer n w₁ w₂ x))
/-- `deepSetsConfidence` is permutation-invariant and orbit-invariant on `Equiv.Perm (Fin n)`. -/
theorem deepSetsConfidence_invariant (n : ℕ) (w₁ w₂ w₃ : ℝ) (π : Equiv.Perm (Fin n))
    (x v₀ : EuclideanSpace ℝ (Fin n)) :
    deepSetsConfidence n w₁ w₂ w₃ (permVec π x) = deepSetsConfidence n w₁ w₂ w₃ x ∧
      IsInvariant (Equiv.Perm (Fin n))
        (fun σ : Equiv.Perm (Fin n) ↦ deepSetsConfidence n w₁ w₂ w₃ (permVec σ v₀)) := by
  have step (ρ : Equiv.Perm (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
      deepSetsConfidence n w₁ w₂ w₃ (permVec ρ u) = deepSetsConfidence n w₁ w₂ w₃ u := by
    simp only [deepSetsConfidence, (deepSetsLayer_permVec_and_norm n w₁ w₂ ρ u).1,
      (reluVec_permVec_and_lipschitz n ρ _).1, onesReadoutCLM_permVec]
  refine ⟨step π x, isInvariant_iff.2 fun ρ σ ↦ ?_⟩
  change deepSetsConfidence n w₁ w₂ w₃ (permVec (ρ * σ) v₀) = _
  rw [(permVec_mul_and_norm ρ σ v₀).1, step]

/-- Parameter-dependent and parameter-uniform Lipschitz bounds for `deepSetsConfidence`. -/
theorem lipschitzWith_deepSetsConfidence (n : ℕ) (w₁ w₂ w₃ : ℝ) :
    LipschitzWith (Real.toNNReal (|Real.tanh w₃| * √(n : ℝ) *
        (|Real.tanh w₁| + |Real.tanh w₂| * (n : ℝ)))) (deepSetsConfidence n w₁ w₂ w₃) ∧
      LipschitzWith (Real.toNNReal (√(n : ℝ) * (1 + (n : ℝ))))
        (deepSetsConfidence n w₁ w₂ w₃) := by
  have hmul : LipschitzWith ‖Real.tanh w₃‖₊ (fun t : ℝ ↦ Real.tanh w₃ * t) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp only [coe_nnNorm, Real.norm_eq_abs, dist_eq_norm, ← mul_sub, abs_mul]; rfl
  have hdep : LipschitzWith (Real.toNNReal (|Real.tanh w₃| * √(n : ℝ) *
      (|Real.tanh w₁| + |Real.tanh w₂| * (n : ℝ)))) (deepSetsConfidence n w₁ w₂ w₃) := by
    refine (((hmul.comp (onesReadoutCLM n).lipschitzWith).comp
      (reluVec_permVec_and_lipschitz n 1 0).2).comp
      (deepSetsLayer n w₁ w₂).lipschitzWith).weaken ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_one,
      mul_one, Real.coe_toNNReal _ (by positivity), coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
      (norm_onesReadoutCLM n).1]
    gcongr; exact (deepSetsLayer_permVec_and_norm n w₁ w₂ 1 0).2
  refine ⟨hdep, hdep.weaken (Real.toNNReal_le_toNNReal ?_)⟩
  have hsum : |Real.tanh w₁| + |Real.tanh w₂| * (n : ℝ) ≤ 1 + (n : ℝ) := by
    nlinarith [(Real.abs_tanh_lt_one w₁).le, (Real.abs_tanh_lt_one w₂).le,
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (Real.abs_tanh_lt_one w₃).le (Real.sqrt_nonneg _))
    hsum (by positivity) (by positivity)).trans_eq (by ring)

/-! ### Single-orbit `24`-permutation dataset, dissent, and ECE lower-bound integral -/

/-- Discrete measurable-space instance on `Equiv.Perm α` scoped to this paper's namespace. -/
scoped instance instMeasurableSpacePerm {α : Type*} : MeasurableSpace (Equiv.Perm α) := ⊤
private local instance instDiscreteMeasurableSpacePerm {α : Type*} :
    DiscreteMeasurableSpace (Equiv.Perm α) := ⟨fun _ ↦ trivial⟩
private local instance instMeasurableMulPerm {α : Type*} : MeasurableMul (Equiv.Perm α) :=
  ⟨fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete⟩

/-- Uniform probability mass `1 / 24` on `Equiv.Perm (Fin 4)`. -/
noncomputable def deepSetsProb (_ : Equiv.Perm (Fin 4)) : ℝ := 1 / 24
@[simp] theorem deepSetsProb_apply (σ : Equiv.Perm (Fin 4)) : deepSetsProb σ = 24⁻¹ := by
  simp [deepSetsProb]
/-- The uniform density `deepSetsProb` sums to `1` over `Equiv.Perm (Fin 4)`. -/
theorem sum_deepSetsProb : ∑ σ : Equiv.Perm (Fin 4), deepSetsProb σ = 1 := by
  have hc : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  simp [hc]

/-- Binary ground-truth label on `Equiv.Perm (Fin 4)` assigning `0` iff `σ 0 = 0`. -/
def deepSetsLabel (σ : Equiv.Perm (Fin 4)) : Fin 2 := if σ 0 = 0 then 0 else 1
@[simp] theorem deepSetsLabel_apply (σ : Equiv.Perm (Fin 4)) :
    deepSetsLabel σ = if σ 0 = 0 then 0 else 1 := by rfl

/-- Left multiplication of `Equiv.Perm (Fin 4)` induces `IsOrbitDecomposition` over `{1}`. -/
theorem isOrbitDecomposition_perm_fin_four :
    IsOrbitDecomposition (Equiv.Perm (Fin 4)) {(1 : Equiv.Perm (Fin 4))}
      Measure.count (Measure.count.restrict {(1 : Equiv.Perm (Fin 4))})
      Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4))) :=
  isOrbitDecomposition_fintype_stabilizer fun σ ↦
    ⟨1, ⟨rfl, ⟨σ⁻¹, inv_mul_cancel σ⟩⟩, by rintro τ ⟨rfl, _⟩; rfl⟩
private theorem orbitMeasure_perm_fin_four_eq (σ : Equiv.Perm (Fin 4)) :
    orbitMeasure Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4))) σ = Measure.count := by
  have hu : MulAction.orbit (Equiv.Perm (Fin 4)) σ = Set.univ := by
    ext τ; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨τ * σ⁻¹, inv_mul_cancel_right τ σ⟩⟩
  rw [orbitMeasure_stabilizerInvWeight_eq, hu, Measure.restrict_univ]

/-- On `Equiv.Perm (Fin 4)`, orbit density is `1`, majority/minority dissent are `1/4, 3/4`. -/
theorem deepSets_orbitDensity_dissent_and_lower_bound (σ : Equiv.Perm (Fin 4)) :
    orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4))))
        deepSetsProb σ = 1 ∧
      majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4))))
        deepSetsProb deepSetsLabel σ = 1 / 4 ∧
      minorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4))))
        deepSetsProb deepSetsLabel σ = 3 / 4 ∧
      orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4))))
          deepSetsProb σ -
        minorityOrbitDissent
          (orbitMeasure Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4))))
          deepSetsProb deepSetsLabel σ = 1 / 4 := by
  let μ : Equiv.Perm (Fin 4) → Measure (Equiv.Perm (Fin 4)) :=
    orbitMeasure Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4)))
  have hd : orbitDensity μ deepSetsProb σ = 1 := by
    rw [orbitDensity_def, show μ σ = Measure.count from orbitMeasure_perm_fin_four_eq σ,
      integral_count, sum_deepSetsProb]
  have hdis (y : Fin 2) : ∫ z, deepSetsProb z *
      {w : Equiv.Perm (Fin 4) | deepSetsLabel w ≠ y}.indicator (1 : Equiv.Perm (Fin 4) → ℝ) z
      ∂μ σ = if y = 0 then 3 / 4 else 1 / 4 := by
    rw [show μ σ = Measure.count from orbitMeasure_perm_fin_four_eq σ, integral_count]
    have hc (P : Equiv.Perm (Fin 4) → Prop) [DecidablePred P] :
        ∑ z : Equiv.Perm (Fin 4), deepSetsProb z *
          {w : Equiv.Perm (Fin 4) | P w}.indicator (1 : Equiv.Perm (Fin 4) → ℝ) z =
          ((Finset.univ.filter P).card : ℝ) / 24 := by
      simp_rw [show ∀ z, deepSetsProb z * {w | P w}.indicator (1 : Equiv.Perm (Fin 4) → ℝ) z =
        if P z then (1 / 24 : ℝ) else 0 from fun z ↦ by by_cases h : P z <;> simp [h]]
      simp [Finset.sum_ite, div_eq_mul_inv]
    fin_cases y <;> dsimp
    · rw [show (fun w : Equiv.Perm (Fin 4) ↦ deepSetsLabel w ≠ 0) = (fun w ↦ w 0 ≠ 0) from
        funext fun w ↦ by by_cases h : w 0 = 0 <;> simp [deepSetsLabel_apply, h], hc,
        (by decide : (Finset.univ.filter fun τ : Equiv.Perm (Fin 4) ↦ τ 0 ≠ 0).card = 18)]
      norm_num
    · rw [show (fun w : Equiv.Perm (Fin 4) ↦ deepSetsLabel w ≠ 1) = (fun w ↦ w 0 = 0) from
        funext fun w ↦ by by_cases h : w 0 = 0 <;> simp [deepSetsLabel_apply, h], hc,
        (by decide : (Finset.univ.filter fun τ : Equiv.Perm (Fin 4) ↦ τ 0 = 0).card = 6)]
      norm_num
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hmaj : majorityOrbitDissent μ deepSetsProb deepSetsLabel σ = 1 / 4 := by
    rw [majorityOrbitDissent_def]; simp_rw [huniv]
    rw [Finset.inf'_insert (Finset.singleton_nonempty 1), Finset.inf'_singleton, hdis, hdis]
    norm_num
  have hmin : minorityOrbitDissent μ deepSetsProb deepSetsLabel σ = 3 / 4 := by
    rw [minorityOrbitDissent_def]; simp_rw [huniv]
    rw [Finset.sup'_insert (Finset.singleton_nonempty 1), Finset.sup'_singleton, hdis, hdis]
    norm_num
  exact ⟨hd, hmaj, hmin, by rw [hd, hmin]; norm_num⟩

/-- Any `Equiv.Perm (Fin 4)`-invariant binary classifier has accuracy in `[1 / 4, 3 / 4]`. -/
theorem accCls_deepSets_bounds_of_isInvariant {h : Equiv.Perm (Fin 4) → Fin 2}
    (hh : IsInvariant (Equiv.Perm (Fin 4)) h) :
    1 / 4 ≤ accCls (Measure.count.withDensity fun σ ↦ ENNReal.ofReal (deepSetsProb σ))
        deepSetsLabel h ∧
      accCls (Measure.count.withDensity fun σ ↦ ENNReal.ofReal (deepSetsProb σ))
        deepSetsLabel h ≤ 3 / 4 := by
  have hdec := isOrbitDecomposition_perm_fin_four
  have hb := orbitAcc_bounds_of_card_two (Fintype.card_fin 2) hdec (q := deepSetsProb)
    (f := deepSetsLabel) Measurable.of_discrete
    (fun x ↦ by rw [orbitMeasure_perm_fin_four_eq]; exact Integrable.of_finite)
    Measurable.of_discrete Measurable.of_discrete hh 1
  rw [(deepSets_orbitDensity_dissent_and_lower_bound 1).2.1,
    (deepSets_orbitDensity_dissent_and_lower_bound 1).1] at hb
  rw [accCls_def, integral_withDensity_eq_integral_toReal_smul
    Measurable.of_discrete.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hacc : (∫ x, (ENNReal.ofReal (deepSetsProb x)).toReal •
      {z : Equiv.Perm (Fin 4) | deepSetsLabel z = h z}.indicator
        (1 : Equiv.Perm (Fin 4) → ℝ) x ∂Measure.count) =
      ∫ z, deepSetsProb z * {w : Equiv.Perm (Fin 4) | deepSetsLabel w = h w}.indicator
          (1 : Equiv.Perm (Fin 4) → ℝ) z
        ∂orbitMeasure Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4))) 1 := by
    rw [orbitMeasure_perm_fin_four_eq]
    refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
    dsimp only; rw [deepSetsProb_apply, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [hacc]; exact ⟨hb.1, hb.2.trans_eq (by norm_num)⟩

/-- Exact integral `∫_{p ∈ [0, 1/4]} c (1/4 - p) dp = c / 32` and `3 / 3200 ≈ 1 / 1000`. -/
theorem integral_Icc_quarter_linear_and_three_hundredths (c : ℝ) :
    ∫ p in Set.Icc (0 : ℝ) (1 / 4), c * (1 / 4 - p) ∂volume = c / 32 ∧
      ∫ p in Set.Icc (0 : ℝ) (1 / 4), (3 / 100 : ℝ) * (1 / 4 - p) ∂volume = 3 / 3200 ∧
      |(3 / 3200 : ℝ) - 1 / 1000| < 1 / 10000 := by
  have hgen (r : ℝ) : ∫ p in Set.Icc (0 : ℝ) (1 / 4), r * (1 / 4 - p) ∂volume = r / 32 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / 4)]
    have hderiv (p) (_ : p ∈ Set.uIcc (0 : ℝ) (1 / 4)) :
        HasDerivAt (fun t : ℝ ↦ r * (t / 4 - t ^ 2 / 2)) (r * (1 / 4 - p)) p :=
      (show r * (1 / 4 - (2 : ℕ) * p ^ (2 - 1) / 2) = r * (1 / 4 - p) by norm_num) ▸
        (((hasDerivAt_id p).div_const 4).sub (((hasDerivAt_pow 2 p).div_const 2))).const_mul r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]; ring
  refine ⟨hgen c, (hgen (3 / 100)).trans (by norm_num), by norm_num⟩

/-- Exact `n = 24` DeepSets Lipschitz constant `K = √24 * 25`, showing `K⁻¹ < 9 / 1000 < 3 / 100`
and comparing the `prop:lowest` integral under `K⁻¹` against the paper's `0.03` substitution
(`main.tex:727-738`). -/
theorem deepSets_lipschitz_24_reciprocal_and_integral :
    let K := ‖onesReadoutCLM 24‖ * (1 + ‖onesMatrixCLM 24‖)
    K = 25 * √(24 : ℝ) ∧ K⁻¹ < 9 / 1000 ∧ K⁻¹ < 3 / 100 ∧ K⁻¹ ≠ 3 / 100 ∧
      ∫ p in Set.Icc (0 : ℝ) (1 / 4), K⁻¹ * (1 / 4 - p) ∂volume = (25 * √(24 : ℝ))⁻¹ / 32 ∧
      ∫ p in Set.Icc (0 : ℝ) (1 / 4), K⁻¹ * (1 / 4 - p) ∂volume < 3 / 10000 ∧
      ∫ p in Set.Icc (0 : ℝ) (1 / 4), K⁻¹ * (1 / 4 - p) ∂volume <
        ∫ p in Set.Icc (0 : ℝ) (1 / 4), (3 / 100 : ℝ) * (1 / 4 - p) ∂volume ∧
      ∫ p in Set.Icc (0 : ℝ) (1 / 4), K⁻¹ * (1 / 4 - p) ∂volume < 1 / 1000 := by
  intro K
  have hK_eq : K = 25 * √(24 : ℝ) := by
    dsimp only [K]
    rw [(norm_onesReadoutCLM 24).1, (norm_onesMatrixCLM_and_id 24 (by norm_num)).2.1]
    ring
  have hK_pos : 0 < K := by rw [hK_eq]; positivity
  have hgt : (1000 / 9 : ℝ) < K := by
    rw [hK_eq, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1000 / 9),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 25), ← Real.sqrt_mul (sq_nonneg 25)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hinv_lt : K⁻¹ < 9 / 1000 := by
    rw [inv_lt_comm₀ hK_pos (by positivity)]
    exact hgt.trans_eq' (by norm_num)
  have hinv_lt03 : K⁻¹ < 3 / 100 := hinv_lt.trans (by norm_num)
  have hbase := integral_Icc_quarter_linear_and_three_hundredths K⁻¹
  have hint_K : ∫ p in Set.Icc (0 : ℝ) (1 / 4), K⁻¹ * (1 / 4 - p) ∂volume =
      (25 * √(24 : ℝ))⁻¹ / 32 := by rw [hbase.1, hK_eq]
  have hint_3e4 : ∫ p in Set.Icc (0 : ℝ) (1 / 4), K⁻¹ * (1 / 4 - p) ∂volume < 3 / 10000 := by
    rw [hbase.1]; linarith
  have hint_03 : ∫ p in Set.Icc (0 : ℝ) (1 / 4), K⁻¹ * (1 / 4 - p) ∂volume <
      ∫ p in Set.Icc (0 : ℝ) (1 / 4), (3 / 100 : ℝ) * (1 / 4 - p) ∂volume := by
    rw [hbase.1, hbase.2.1]; linarith
  exact ⟨hK_eq, hinv_lt, hinv_lt03, hinv_lt03.ne, hint_K, hint_3e4, hint_03,
    hint_3e4.trans (by norm_num)⟩

/-- Exact discrete calibration lower bound on `Equiv.Perm (Fin 4)` under any invariant model `h`
(`m' = 1 / 4`): `∫ p in [0, 1 / 4], (1 / 4 - p) dμP ≤ ece μP κ deepSetsLabel h`. -/
theorem ece_deepSets_discrete_lower_bound {h : Equiv.Perm (Fin 4) → Fin 2 × ℝ}
    (hh : IsInvariant (Equiv.Perm (Fin 4)) h) :
    let q_Fp : ℝ → ℝ := fun p ↦ ∑ x : Equiv.Perm (Fin 4),
      ({(h x).2} : Set ℝ).indicator (fun _ ↦ deepSetsProb x) p
    let q_p : ℝ → Equiv.Perm (Fin 4) → ℝ := fun p z ↦
      ({(h z).2} : Set ℝ).indicator (fun _ ↦ deepSetsProb z / q_Fp p) p
    let μX : Measure (Equiv.Perm (Fin 4)) :=
      Measure.count.withDensity fun x ↦ ENNReal.ofReal (deepSetsProb x)
    let μP : Measure ℝ := μX.map (Prod.snd ∘ h)
    let κ : ℝ → Measure (Equiv.Perm (Fin 4)) :=
      fun p ↦ Measure.count.withDensity fun z ↦ ENNReal.ofReal (q_p p z)
    (∀ p, 0 < q_Fp p → 1 ≤ q_Fp p ∧ 1 / 4 ≤ fiberAcc κ deepSetsLabel (Prod.fst ∘ h) p) ∧
      μP.bind κ = μX ∧
      ∫ p in Set.Icc (0 : ℝ) (1 / 4), (1 / 4 - p) ∂μP ≤ ece μP κ deepSetsLabel h := by
  intro q_Fp q_p μX μP κ
  have hbase := ece_ge_setIntegral_sub_of_fintype_orbitDensity_min (G := Equiv.Perm (Fin 4))
    (X := Equiv.Perm (Fin 4)) (Y := Fin 2) (f := deepSetsLabel)
    (fun _ ↦ by norm_num [deepSetsProb]) sum_deepSetsProb hh (q_star := 1) one_pos fun σ _ ↦
    (deepSets_orbitDensity_dissent_and_lower_bound σ).1.ge
  obtain ⟨x₀, ⟨hx₀F, _⟩, hx₀_uniq⟩ :=
    existsUnique_mem_range_quotient_out (Equiv.Perm (Fin 4)) (Equiv.Perm (Fin 4)) 1
  let F : Set (Equiv.Perm (Fin 4)) := Set.range (Quotient.out : MulAction.orbitRel.Quotient
    (Equiv.Perm (Fin 4)) (Equiv.Perm (Fin 4)) → Equiv.Perm (Fin 4))
  have hF_eq : F = {x₀} := by
    ext y; refine ⟨fun hy ↦ hx₀_uniq y ⟨hy, ⟨y, mul_one y⟩⟩, fun hy ↦ by
      rw [Set.mem_singleton_iff.1 hy]; exact hx₀F⟩
  have hm' : 1 - (1 : ℝ)⁻¹ * ∫ x in F,
      minorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight (Equiv.Perm (Fin 4))))
        deepSetsProb deepSetsLabel x ∂Measure.count.restrict F = 1 / 4 := by
    rw [hF_eq, Measure.restrict_restrict MeasurableSet.of_discrete, Set.inter_self,
      show (Measure.count : Measure (Equiv.Perm (Fin 4))).restrict {x₀} = Measure.dirac x₀ by
        ext B _; by_cases hx : x₀ ∈ B <;> simp [hx],
      integral_dirac, (deepSets_orbitDensity_dissent_and_lower_bound x₀).2.2.1]
    norm_num
  exact ⟨hm' ▸ hbase.2.1, hbase.2.2.1, hm' ▸ hbase.2.2.2⟩

/-- Specialization of `ece_deepSets_discrete_lower_bound` to the permutation-invariant DeepSets
confidence readout `σ ↦ deepSetsConfidence 4 w₁ w₂ w₃ (permVec σ v₀)`. -/
theorem ece_deepSetsConfidence_discrete_lower_bound
    (w₁ w₂ w₃ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 4)) (y₀ : Fin 2) :
    let h : Equiv.Perm (Fin 4) → Fin 2 × ℝ :=
      fun σ ↦ (y₀, deepSetsConfidence 4 w₁ w₂ w₃ (permVec σ v₀))
    let q_Fp : ℝ → ℝ := fun p ↦ ∑ x : Equiv.Perm (Fin 4),
      ({(h x).2} : Set ℝ).indicator (fun _ ↦ deepSetsProb x) p
    let q_p : ℝ → Equiv.Perm (Fin 4) → ℝ := fun p z ↦
      ({(h z).2} : Set ℝ).indicator (fun _ ↦ deepSetsProb z / q_Fp p) p
    let μX : Measure (Equiv.Perm (Fin 4)) :=
      Measure.count.withDensity fun x ↦ ENNReal.ofReal (deepSetsProb x)
    let μP : Measure ℝ := μX.map (Prod.snd ∘ h)
    let κ : ℝ → Measure (Equiv.Perm (Fin 4)) :=
      fun p ↦ Measure.count.withDensity fun z ↦ ENNReal.ofReal (q_p p z)
    IsInvariant (Equiv.Perm (Fin 4)) h ∧
      ∫ p in Set.Icc (0 : ℝ) (1 / 4), (1 / 4 - p) ∂μP ≤ ece μP κ deepSetsLabel h := by
  have hinv : IsInvariant (Equiv.Perm (Fin 4))
      (fun σ ↦ (y₀, deepSetsConfidence 4 w₁ w₂ w₃ (permVec σ v₀))) :=
    isInvariant_iff.2 fun ρ σ ↦ by
      ext
      · rfl
      · change deepSetsConfidence 4 w₁ w₂ w₃ (permVec (ρ * σ) v₀) = _
        rw [(permVec_mul_and_norm ρ σ v₀).1]
        exact (deepSetsConfidence_invariant 4 w₁ w₂ w₃ ρ (permVec σ v₀) v₀).1
  exact ⟨hinv, (ece_deepSets_discrete_lower_bound hinv).2.2⟩

/-! ### Five-point-cloud synthetic dataset and invariant `GENCE` upper bound -/

/-- Five-element synthetic point-cloud dataset with orbits `{aPlus, aCross}`, `{b, c}`, `{d}`. -/
inductive PointCloud5 | aPlus | aCross | b | c | d deriving DecidableEq
/-- Explicit finite enumeration of `PointCloud5`. -/
instance instFintypePointCloud5 : Fintype PointCloud5 :=
  ⟨{.aPlus, .aCross, .b, .c, .d}, fun x ↦ by cases x <;> decide⟩
/-- Discrete measurable space on `PointCloud5`. -/
instance instMeasurableSpacePointCloud5 : MeasurableSpace PointCloud5 := ⊤
/-- Every subset of `PointCloud5` is measurable. -/
instance instDiscreteMeasurableSpacePointCloud5 : DiscreteMeasurableSpace PointCloud5 :=
  ⟨fun _ ↦ trivial⟩
private local instance instDiscreteMeasurableSpaceIntUnits : DiscreteMeasurableSpace ℤˣ :=
  ⟨fun s ↦ ⟨Units.val '' s, MeasurableSet.of_discrete, by
    ext u; exact ⟨fun ⟨_, hx, heq⟩ ↦ Units.ext heq ▸ hx, fun hu ↦ ⟨u, hu, rfl⟩⟩⟩⟩
private local instance instMeasurableMulIntUnits : MeasurableMul ℤˣ :=
  ⟨fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete⟩

/-- Involutive orientation swap exchanging `aPlus ↔ aCross`, `b ↔ c`, and fixing `d`. -/
def pointCloud5Swap : PointCloud5 → PointCloud5
  | .aPlus => .aCross | .aCross => .aPlus | .b => .c | .c => .b | .d => .d
/-- `ℤˣ`-action on `PointCloud5` generating `{aPlus, aCross}`, `{b, c}`, and `{d}`. -/
instance instMulActionIntUnitsPointCloud5 : MulAction ℤˣ PointCloud5 where
  smul u x := if u = 1 then x else pointCloud5Swap x
  one_smul _ := rfl
  mul_smul u v x := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> cases x <;> decide
@[simp] theorem neg_one_smul_pointCloud5 (x : PointCloud5) :
    (-1 : ℤˣ) • x = pointCloud5Swap x :=
  ite_eq_right_iff.mpr fun h ↦ by cases h
/-- Stabilizer cardinalities on `PointCloud5`: `2` on the fixed point `d` and `1` elsewhere. -/
theorem card_stabilizer_pointCloud5 (x : PointCloud5) :
    Nat.card (MulAction.stabilizer ℤˣ x) = if x = .d then 2 else 1 := by
  rw [Nat.card_eq_fintype_card]; cases x <;> decide

/-- Canonical three-element orbit transversal `{aPlus, b, d}` of `PointCloud5`. -/
def pointCloud5Transversal : Set PointCloud5 := {.aPlus, .b, .d}
/-- Orbit decomposition of `PointCloud5` under `ℤˣ` over `pointCloud5Transversal`. -/
theorem isOrbitDecomposition_pointCloud5 :
    IsOrbitDecomposition ℤˣ pointCloud5Transversal
      Measure.count (Measure.count.restrict pointCloud5Transversal)
      Measure.count (stabilizerInvWeight ℤˣ) := by
  refine isOrbitDecomposition_fintype_stabilizer fun x ↦ ?_
  have mk (y₀) (hy₀ : y₀ ∈ pointCloud5Transversal) (h : ∃ u : ℤˣ, u • x = y₀) :
      ∃ y ∈ pointCloud5Transversal ∩ MulAction.orbit ℤˣ x,
        ∀ z ∈ pointCloud5Transversal ∩ MulAction.orbit ℤˣ x, z = y :=
    let ⟨u, hu⟩ := h
    ⟨y₀, ⟨hy₀, ⟨u, hu⟩⟩, fun z ⟨hzF, ⟨v, hv⟩⟩ ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> cases x <;>
        simp only [one_smul, neg_one_smul_pointCloud5, pointCloud5Swap, pointCloud5Transversal,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hy₀ hzF hu hv <;>
        rcases hy₀ with rfl | rfl | rfl <;> rcases hzF with rfl | rfl | rfl <;> simp_all⟩
  cases x
  · exact mk .aPlus (by simp [pointCloud5Transversal]) ⟨1, rfl⟩
  · exact mk .aPlus (by simp [pointCloud5Transversal]) ⟨-1, rfl⟩
  · exact mk .b (by simp [pointCloud5Transversal]) ⟨1, rfl⟩
  · exact mk .b (by simp [pointCloud5Transversal]) ⟨-1, rfl⟩
  · exact mk .d (by simp [pointCloud5Transversal]) ⟨1, rfl⟩

/-- Input probability distribution `(1/8, 1/8, 1/8, 1/8, 1/2)` on `PointCloud5`. -/
noncomputable def pointCloud5Prob : PointCloud5 → ℝ
  | .aPlus => 1 / 8 | .aCross => 1 / 8 | .b => 1 / 8 | .c => 1 / 8 | .d => 1 / 2
/-- Every discrete probability `pointCloud5Prob x` is nonnegative, and their sum is `1`. -/
theorem pointCloud5Prob_nonneg_and_sum :
    (∀ x : PointCloud5, 0 ≤ pointCloud5Prob x) ∧ ∑ x : PointCloud5, pointCloud5Prob x = 1 :=
  ⟨fun x ↦ by cases x <;> norm_num [pointCloud5Prob], by
    rw [show (Finset.univ : Finset PointCloud5) = {.aPlus, .aCross, .b, .c, .d} from rfl]
    norm_num [Finset.sum_insert, pointCloud5Prob]⟩

/-- Ground-truth target assigning `va` to `{aPlus, aCross}`, `vb` to `b`, `vc` to `c`, `vd` to
`d`. -/
def pointCloud5GroundTruth {n : ℕ} (va vb vc vd : EuclideanSpace ℝ (Fin n)) :
    PointCloud5 → EuclideanSpace ℝ (Fin n)
  | .aPlus => va | .aCross => va | .b => vb | .c => vc | .d => vd
/-- For pairwise distinct `va, vb, vc, vd`, `pointCloud5GroundTruth` is non-invariant with `4`
values, whereas any `ℤˣ`-invariant `h` takes at most `3`. -/
theorem pointCloud5GroundTruth_not_isInvariant_and_ncard {n : ℕ} {Y : Type*}
    {va vb vc vd : EuclideanSpace ℝ (Fin n)} (hab : va ≠ vb) (hac : va ≠ vc) (had : va ≠ vd)
    (hbc : vb ≠ vc) (hbd : vb ≠ vd) (hcd : vc ≠ vd) {h : PointCloud5 → Y}
    (hh : IsInvariant ℤˣ h) :
    ¬ IsInvariant ℤˣ (pointCloud5GroundTruth va vb vc vd) ∧
      (Set.range (pointCloud5GroundTruth va vb vc vd)).ncard = 4 ∧ (Set.range h).ncard ≤ 3 := by
  refine ⟨fun hinv ↦ hbc ?_, ?_, ?_⟩
  · simpa [pointCloud5Swap, pointCloud5GroundTruth] using ((isInvariant_iff.1 hinv) (-1) .b).symm
  · have hrng : Set.range (pointCloud5GroundTruth va vb vc vd) = {va, vb, vc, vd} := by
      ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨x, rfl⟩; cases x <;> simp [pointCloud5GroundTruth], by
        rintro (rfl | rfl | rfl | rfl); exacts [⟨.aPlus, rfl⟩, ⟨.b, rfl⟩, ⟨.c, rfl⟩, ⟨.d, rfl⟩]⟩
    rw [hrng, Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
      Set.ncard_insert_of_notMem (by simp [hbc, hbd]),
      Set.ncard_insert_of_notMem (by simp [hcd]), Set.ncard_singleton]
  · rw [isInvariant_iff] at hh
    have hsub : Set.range h ⊆ ({h .aPlus, h .b, h .d} : Set Y) := by
      rintro _ ⟨x, rfl⟩
      have ha : h .aCross = h .aPlus := by simpa [pointCloud5Swap] using hh (-1) .aPlus
      have hc : h .c = h .b := by simpa [pointCloud5Swap] using hh (-1) .b
      cases x <;> simp [ha, hc]
    exact (Set.ncard_le_ncard hsub (by simp)).trans ((Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1))

/-- Optimal `ℤˣ`-invariant mean predictor sending `{aPlus, aCross}`, `{b, c}`, `d` to orbit
means. -/
noncomputable def pointCloud5OptimalMean {n : ℕ} (va vb vc vd : EuclideanSpace ℝ (Fin n)) :
    PointCloud5 → EuclideanSpace ℝ (Fin n)
  | .aPlus => va | .aCross => va
  | .b => (1 / 2 : ℝ) • (vb + vc) | .c => (1 / 2 : ℝ) • (vb + vc) | .d => vd
/-- Variance predictor `h_{σ²}` assigning `s₁` to `{aPlus, aCross, b, c}` and `s₂` to `{d}`. -/
def pointCloud5VarPred {n : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    PointCloud5 → EuclideanSpace ℝ (Fin n)
  | .aPlus => s₁ | .aCross => s₁ | .b => s₁ | .c => s₁ | .d => s₂
/-- Both `pointCloud5OptimalMean` and `pointCloud5VarPred` are `ℤˣ`-invariant. -/
theorem isInvariant_pointCloud5_predictors {n : ℕ}
    (va vb vc vd s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    IsInvariant ℤˣ (pointCloud5OptimalMean va vb vc vd) ∧
      IsInvariant ℤˣ (pointCloud5VarPred s₁ s₂) := by
  refine ⟨isInvariant_iff.2 fun u x ↦ ?_, isInvariant_iff.2 fun u x ↦ ?_⟩ <;>
    (rcases Int.units_eq_one_or u with rfl | rfl <;> cases x <;> rfl)

/-- Pushforward variance distribution `μ_S = (1/2) δ_{s₁} + (1/2) δ_{s₂}` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def pointCloud5VarMeasure {n : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac s₁ + ENNReal.ofReal (1 / 2) • Measure.dirac s₂
/-- `pointCloud5VarMeasure s₁ s₂` is a probability measure. -/
instance isProbabilityMeasure_pointCloud5VarMeasure {n : ℕ}
    (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (pointCloud5VarMeasure s₁ s₂) where
  measure_univ := by
    simp only [pointCloud5VarMeasure, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
/-- Pushing forward `Measure.count.withDensity pointCloud5Prob` along `pointCloud5VarPred s₁ s₂`
yields `pointCloud5VarMeasure s₁ s₂`. -/
theorem map_pointCloud5VarPred_eq {n : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    (Measure.count.withDensity fun x ↦ ENNReal.ofReal (pointCloud5Prob x)).map
      (pointCloud5VarPred s₁ s₂) = pointCloud5VarMeasure s₁ s₂ := by
  classical
  ext B hB
  rw [Measure.map_apply Measurable.of_discrete hB, withDensity_apply _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype,
    show (Finset.univ : Finset PointCloud5) = {.aPlus, .aCross, .b, .c, .d} from rfl]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, pointCloud5VarMeasure, add_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hB]
  have h18 : (8 : ℝ≥0∞)⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ = 2⁻¹ := by
    rw [show (8 : ℝ≥0∞)⁻¹ = (((8 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) from
      (ENNReal.coe_inv (by norm_num : (8 : ℝ≥0) ≠ 0)).symm,
      show (2 : ℝ≥0∞)⁻¹ = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) from
      (ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)).symm]
    repeat rw [← ENNReal.coe_add]
    congr 1; norm_num
  by_cases hs₁ : s₁ ∈ B <;> by_cases hs₂ : s₂ ∈ B <;>
    simp [pointCloud5Prob, pointCloud5VarPred, Set.mem_preimage, hs₁, hs₂, ← add_assoc, h18]

/-- Fiber density `q_s` (`1/4` off `d` for `s = s₁`, and `1` on `d` for `s ≠ s₁`). -/
noncomputable def pointCloud5FiberDensity {n : ℕ} (s₁ s : EuclideanSpace ℝ (Fin n))
    (x : PointCloud5) : ℝ := by
  classical
  exact if s = s₁ then (if x = .d then 0 else 1 / 4) else (if x = .d then 1 else 0)
@[simp] theorem pointCloud5FiberDensity_self {n : ℕ} (s₁ : EuclideanSpace ℝ (Fin n))
    (x : PointCloud5) : pointCloud5FiberDensity s₁ s₁ x = if x = .d then 0 else 1 / 4 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
/-- At any variance `s ≠ s₁`, `pointCloud5FiberDensity s₁ s x` equals `1` if `x = .d` else `0`. -/
theorem pointCloud5FiberDensity_of_ne {n : ℕ} {s₁ s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ s₁)
    (x : PointCloud5) : pointCloud5FiberDensity s₁ s x = if x = .d then 1 else 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ (hs h).elim
/-- Variance-indexed fiber conditional probability measures `κ_s` on `PointCloud5`. -/
noncomputable def pointCloud5Kernel {n : ℕ} (s₁ s : EuclideanSpace ℝ (Fin n)) :
    Measure PointCloud5 :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (pointCloud5FiberDensity s₁ s x)
/-- Every fiber conditional measure `pointCloud5Kernel s₁ s` is a probability measure. -/
instance isProbabilityMeasure_pointCloud5Kernel {n : ℕ} (s₁ s : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (pointCloud5Kernel s₁ s) where
  measure_univ := by
    rw [pointCloud5Kernel, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count, tsum_fintype,
      show (Finset.univ : Finset PointCloud5) = {.aPlus, .aCross, .b, .c, .d} from rfl]
    by_cases hs : s = s₁
    · subst hs
      simp only [pointCloud5FiberDensity_self, reduceCtorEq, ↓reduceIte, Finset.sum_insert,
        Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_singleton,
        ENNReal.ofReal_zero, add_zero, ← add_assoc]
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num
    · simp [pointCloud5FiberDensity_of_ne hs, Finset.sum_insert]

private theorem integral_orbit_pointCloud5_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (φ : PointCloud5 → E) :
    (∫ z, φ z ∂orbitMeasure Measure.count (stabilizerInvWeight ℤˣ) .aPlus =
        φ .aPlus + φ .aCross) ∧
    (∫ z, φ z ∂orbitMeasure Measure.count (stabilizerInvWeight ℤˣ) .b = φ .b + φ .c) ∧
    (∫ z, φ z ∂orbitMeasure Measure.count (stabilizerInvWeight ℤˣ) .d = φ .d) := by
  have horb (x : PointCloud5) : MulAction.orbit ℤˣ x = match x with
      | .aPlus | .aCross => {.aPlus, .aCross} | .b | .c => {.b, .c} | .d => {.d} := by
    ext z; simp only [MulAction.mem_orbit_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rcases Int.units_eq_one_or u with rfl | rfl <;> cases x <;> simp [← hu, pointCloud5Swap]
    · cases x <;> [rcases hz with rfl | rfl; rcases hz with rfl | rfl; rcases hz with rfl | rfl;
        rcases hz with rfl | rfl; exact ⟨1, by simp_all⟩]
      exacts [⟨1, rfl⟩, ⟨-1, rfl⟩, ⟨-1, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩, ⟨-1, rfl⟩, ⟨-1, rfl⟩, ⟨1, rfl⟩]
  have hind (s : Finset PointCloud5) :
      ∫ z, φ z ∂Measure.count.restrict (s : Set PointCloud5) = ∑ z ∈ s, φ z := by
    rw [← integral_indicator MeasurableSet.of_discrete, integral_count,
      ← Finset.sum_subset (Finset.subset_univ s)]
    · exact Finset.sum_congr rfl fun z hz ↦ by simp [Set.indicator_of_mem (Finset.mem_coe.2 hz)]
    · intro z _ hz; simp [hz]
  refine ⟨?_, ?_, ?_⟩
  · rw [orbitMeasure_stabilizerInvWeight_eq, horb .aPlus]; simpa using hind {.aPlus, .aCross}
  · rw [orbitMeasure_stabilizerInvWeight_eq, horb .b]; simpa using hind {.b, .c}
  · rw [orbitMeasure_stabilizerInvWeight_eq, horb .d]; simp

/-- Orbit densities, orbit mean on `{b, c}`, and orbit variances across `PointCloud5`. -/
theorem orbitDensity_and_variance_pointCloud5 {n : ℕ}
    (va vb vc vd s₁ s₂ : EuclideanSpace ℝ (Fin n)) (hs_ne : s₁ ≠ s₂) :
    orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
        (pointCloud5FiberDensity s₁ s₁) .b =
        (pointCloud5Prob .b + pointCloud5Prob .c) /
          (pointCloud5Prob .aPlus + pointCloud5Prob .aCross +
            pointCloud5Prob .b + pointCloud5Prob .c) ∧
    orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₁) .b = 1 / 2 ∧
    orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₁) .aPlus = 1 / 2 ∧
    orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₁) .d = 0 ∧
    orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₂) .aPlus = 0 ∧
    orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₂) .b = 0 ∧
    orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₂) .d = 1 ∧
    orbitVariance (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₁) (pointCloud5GroundTruth va vb vc vd) .aPlus = 0 ∧
    orbitVariance (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₁) (pointCloud5GroundTruth va vb vc vd) .d = 0 ∧
    orbitVariance (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₂) (pointCloud5GroundTruth va vb vc vd) .d = 0 ∧
    orbitMean (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₁) (pointCloud5GroundTruth va vb vc vd) .b =
        (1 / 2 : ℝ) • (vb + vc) ∧
    orbitVariance (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
      (pointCloud5FiberDensity s₁ s₁) (pointCloud5GroundTruth va vb vc vd) .b =
        ‖vb - vc‖ ^ 2 / 4 := by
  have h1 : pointCloud5FiberDensity s₁ s₁ = fun x ↦ if x = .d then 0 else 1 / 4 :=
    funext (pointCloud5FiberDensity_self s₁)
  have h2 : pointCloud5FiberDensity s₁ s₂ = fun x ↦ if x = .d then 1 else 0 :=
    funext (pointCloud5FiberDensity_of_ne hs_ne.symm)
  let μ : PointCloud5 → Measure PointCloud5 := orbitMeasure Measure.count (stabilizerInvWeight ℤˣ)
  let f := pointCloud5GroundTruth va vb vc vd
  have hd1b : orbitDensity μ (pointCloud5FiberDensity s₁ s₁) .b = 1 / 2 := by
    rw [orbitDensity_def, (integral_orbit_pointCloud5_eq _).2.1, h1]; norm_num
  have hdec := isOrbitDecomposition_pointCloud5
  have hzero (q : PointCloud5 → ℝ) (x : PointCloud5) (hx : x ∈ ({.aPlus, .d} : Set PointCloud5)) :
      orbitVariance μ q f x = 0 :=
    orbitVariance_eq_zero_of_const_on_orbit hdec Measurable.of_discrete
      Measurable.of_discrete fun u ↦ by
        rcases hx with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl <;>
          simp [f, pointCloud5Swap, pointCloud5GroundTruth]
  have hmean : orbitMean μ (pointCloud5FiberDensity s₁ s₁) f .b = (1 / 2 : ℝ) • (vb + vc) := by
    rw [orbitMean_def, hd1b,
      (integral_orbit_pointCloud5_eq (fun z ↦ pointCloud5FiberDensity s₁ s₁ z • f z)).2.1, h1]
    ext i; simp [f, pointCloud5GroundTruth]; ring
  have hvarb : orbitVariance μ (pointCloud5FiberDensity s₁ s₁) f .b = ‖vb - vc‖ ^ 2 / 4 := by
    rw [orbitVariance_def, hd1b, hmean, (integral_orbit_pointCloud5_eq
      (fun z ↦ pointCloud5FiberDensity s₁ s₁ z * ‖(1 / 2 : ℝ) • (vb + vc) - f z‖ ^ 2)).2.1, h1]
    have hsb : (1 / 2 : ℝ) • (vb + vc) - vb = (-1 / 2 : ℝ) • (vb - vc) := by ext i; simp; ring
    have hsc : (1 / 2 : ℝ) • (vb + vc) - vc = (1 / 2 : ℝ) • (vb - vc) := by ext i; simp; ring
    simp only [f, pointCloud5GroundTruth, reduceCtorEq, ↓reduceIte, hsb, hsc, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  refine ⟨by rw [hd1b]; norm_num [pointCloud5Prob], hd1b,
    by rw [orbitDensity_def, (integral_orbit_pointCloud5_eq _).1, h1]; norm_num,
    by rw [orbitDensity_def, (integral_orbit_pointCloud5_eq _).2.2, h1]; norm_num,
    by rw [orbitDensity_def, (integral_orbit_pointCloud5_eq _).1, h2]; norm_num,
    by rw [orbitDensity_def, (integral_orbit_pointCloud5_eq _).2.1, h2]; norm_num,
    by rw [orbitDensity_def, (integral_orbit_pointCloud5_eq _).2.2, h2]; norm_num,
    hzero _ .aPlus (by simp), hzero _ .d (by simp), hzero _ .d (by simp), hmean, hvarb⟩

/-- Integrated orbit variance and `fiberErrReg` on fibers `s₁` (`π / 8`) and `s₂` (`0`). -/
theorem fiberErrReg_pointCloud5_fibers {n : ℕ} (va vb vc vd s₁ s₂ : EuclideanSpace ℝ (Fin n))
    (hbc : ‖vb - vc‖ ^ 2 = Real.pi) (hs_ne : s₁ ≠ s₂) :
    ∫ x in pointCloud5Transversal,
        orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
          (pointCloud5FiberDensity s₁ s₁) x *
        orbitVariance (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
          (pointCloud5FiberDensity s₁ s₁) (pointCloud5GroundTruth va vb vc vd) x
        ∂Measure.count.restrict pointCloud5Transversal = Real.pi / 8 ∧
    fiberErrReg (pointCloud5Kernel s₁) (pointCloud5GroundTruth va vb vc vd)
      (pointCloud5OptimalMean va vb vc vd) s₁ = Real.pi / 8 ∧
    ∫ x in pointCloud5Transversal,
        orbitDensity (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
          (pointCloud5FiberDensity s₁ s₂) x *
        orbitVariance (orbitMeasure Measure.count (stabilizerInvWeight ℤˣ))
          (pointCloud5FiberDensity s₁ s₂) (pointCloud5GroundTruth va vb vc vd) x
        ∂Measure.count.restrict pointCloud5Transversal = 0 ∧
    fiberErrReg (pointCloud5Kernel s₁) (pointCloud5GroundTruth va vb vc vd)
      (pointCloud5OptimalMean va vb vc vd) s₂ = 0 := by
  have hov := orbitDensity_and_variance_pointCloud5 va vb vc vd s₁ s₂ hs_ne
  have hsum (g : PointCloud5 → ℝ) : ∫ x in pointCloud5Transversal, g x
      ∂Measure.count.restrict pointCloud5Transversal = g .aPlus + g .b + g .d := by
    rw [Measure.restrict_restrict MeasurableSet.of_discrete, Set.inter_self,
      ← integral_indicator MeasurableSet.of_discrete, integral_count,
      show (Finset.univ : Finset PointCloud5) = {.aPlus, .aCross, .b, .c, .d} from rfl,
      pointCloud5Transversal]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, or_true, Set.indicator_of_mem, Set.indicator_of_notMem, zero_add]; ring
  have herr (s : EuclideanSpace ℝ (Fin n)) :
      fiberErrReg (pointCloud5Kernel s₁) (pointCloud5GroundTruth va vb vc vd)
        (pointCloud5OptimalMean va vb vc vd) s =
        ∑ x : PointCloud5, (ENNReal.ofReal (pointCloud5FiberDensity s₁ s x)).toReal *
          ‖pointCloud5OptimalMean va vb vc vd x - pointCloud5GroundTruth va vb vc vd x‖ ^ 2 := by
    rw [fiberErrReg_def, pointCloud5Kernel, errReg_def,
      integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), integral_count]; rfl
  refine ⟨by rw [hsum, hov.2.2.2.2.2.2.2.1, hov.2.1, hov.2.2.2.2.2.2.2.2.2.2.2,
      hov.2.2.2.2.2.2.2.2.1, hbc]; ring, ?_,
    by rw [hsum, hov.2.2.2.2.1, hov.2.2.2.2.2.1, hov.2.2.2.2.2.2.2.2.2.1]; ring, ?_⟩
  · rw [herr, show (Finset.univ : Finset PointCloud5) = {.aPlus, .aCross, .b, .c, .d} from rfl]
    have hsb : (1 / 2 : ℝ) • (vb + vc) - vb = (-1 / 2 : ℝ) • (vb - vc) := by ext i; simp; ring
    have hsc : (1 / 2 : ℝ) • (vb + vc) - vc = (1 / 2 : ℝ) • (vb - vc) := by ext i; simp; ring
    have h14 : (ENNReal.ofReal (1 / 4)).toReal = 1 / 4 := ENNReal.toReal_ofReal (by positivity)
    simp only [pointCloud5FiberDensity_self, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true, Finset.sum_singleton,
      ↓reduceIte, ENNReal.ofReal_zero, ENNReal.toReal_zero, h14, pointCloud5OptimalMean,
      pointCloud5GroundTruth, sub_self, norm_zero, hsb, hsc, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hbc]
    norm_num; ring
  · rw [herr, show (Finset.univ : Finset PointCloud5) = {.aPlus, .aCross, .b, .c, .d} from rfl]
    simp [pointCloud5FiberDensity_of_ne hs_ne.symm,
      pointCloud5OptimalMean, pointCloud5GroundTruth]

/-- Sharpened (`1 + (π/16)/D₁`) and displayed (`1 + (π/8)/D₁`) `GENCE` bounds on `PointCloud5`,
dropped-`0.5` comparison note, and asymptotic limits `D → +∞` and `D → 0⁺`. -/
theorem gence_pointCloud5_bounds_and_limits {n : ℕ}
    (va vb vc vd s₁ s₂ : EuclideanSpace ℝ (Fin n)) (hbc : ‖vb - vc‖ ^ 2 = Real.pi)
    (hs_ne : s₁ ≠ s₂) (hs₁_nn : ∀ i, 0 ≤ s₁ i) (hs₁_pos : ∃ i, 0 < s₁ i)
    (hs₂_nn : ∀ i, 0 ≤ s₂ i) (hs₂_pos : ∃ i, 0 < s₂ i) {D₁ D₂ c : ℝ}
    (hD₁ : 0 < D₁) (hc : 0 < c) :
    0 ≤ gence (pointCloud5VarMeasure s₁ s₂) (pointCloud5Kernel s₁)
          (pointCloud5GroundTruth va vb vc vd) (pointCloud5OptimalMean va vb vc vd) ∧
      gence (pointCloud5VarMeasure s₁ s₂) (pointCloud5Kernel s₁)
          (pointCloud5GroundTruth va vb vc vd) (pointCloud5OptimalMean va vb vc vd) ≤
        1 + (Real.pi / 16) / ‖vecSqrt ((2 / Real.pi) • s₁)‖ ^ 2 ∧
      gence (pointCloud5VarMeasure s₁ s₂) (pointCloud5Kernel s₁)
          (pointCloud5GroundTruth va vb vc vd) (pointCloud5OptimalMean va vb vc vd) ≤
        1 + (Real.pi / 8) / ‖vecSqrt ((2 / Real.pi) • s₁)‖ ^ 2 ∧
      (1 / 2 : ℝ) * (0 / D₂) + (1 / 2 : ℝ) * ((Real.pi / 8) / D₁) = (Real.pi / 16) / D₁ ∧
      (Real.pi / 16) / D₁ < (Real.pi / 8) / D₁ ∧
      (1 / 2 : ℝ) * ((Real.pi / 8) / D₁) ≠ (Real.pi / 8) / D₁ ∧
      Tendsto (fun D : ℝ ↦ 1 + c / D) atTop (𝓝 1) ∧
      Tendsto (fun D : ℝ ↦ 1 + (Real.pi / 16) / D) atTop (𝓝 1) ∧
      Tendsto (fun D : ℝ ↦ 1 + (Real.pi / 8) / D) atTop (𝓝 1) ∧
      Tendsto (fun D : ℝ ↦ 1 + c / D) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      Tendsto (fun D : ℝ ↦ 1 + (Real.pi / 16) / D) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      Tendsto (fun D : ℝ ↦ 1 + (Real.pi / 8) / D) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  let κ := pointCloud5Kernel s₁; let μS := pointCloud5VarMeasure s₁ s₂
  let f := pointCloud5GroundTruth va vb vc vd; let hμ := pointCloud5OptimalMean va vb vc vd
  let Fs : EuclideanSpace ℝ (Fin n) → Set PointCloud5 := fun _ ↦ pointCloud5Transversal
  let νs : EuclideanSpace ℝ (Fin n) → Measure PointCloud5 :=
    fun _ ↦ Measure.count.restrict pointCloud5Transversal
  let αs : EuclideanSpace ℝ (Fin n) → PointCloud5 → ℤˣ → ℝ := fun _ ↦ stabilizerInvWeight ℤˣ
  let qs := pointCloud5FiberDensity s₁
  have hint (g : EuclideanSpace ℝ (Fin n) → ℝ) : Integrable g μS :=
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hae {P : EuclideanSpace ℝ (Fin n) → Prop} (h₁ : P s₁) (h₂ : P s₂) : ∀ᵐ s ∂μS, P s := by
    rw [ae_iff]; refine measure_mono_null (fun s hs ↦ ?_) (by simp [μS, pointCloud5VarMeasure] :
      μS ({s₁, s₂}ᶜ) = 0)
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hs (h ▸ h₁), fun h ↦ hs (h ▸ h₂)⟩
  have hf := fiberErrReg_pointCloud5_fibers va vb vc vd s₁ s₂ hbc hs_ne
  have hmain := gence_le_one_add_integral_orbitVariance_of_minimizer
    μS κ Fs νs Measure.count αs qs f hμ (hae inferInstance inferInstance)
    (hae ((norm_vecSqrt_two_div_pi_smul_ne_zero_iff hs₁_nn).2 hs₁_pos)
      ((norm_vecSqrt_two_div_pi_smul_ne_zero_iff hs₂_nn).2 hs₂_pos))
    (hae Integrable.of_finite Integrable.of_finite) (hint _) (hint _)
    (hae (by dsimp only [qs, Fs, νs, αs, κ, f, hμ]; rw [hf.2.1, hf.1])
      (by dsimp only [qs, Fs, νs, αs, κ, f, hμ]; rw [hf.2.2.2, hf.2.2.1]))
  have hsharp : gence μS κ f hμ ≤ 1 + (Real.pi / 16) / ‖vecSqrt ((2 / Real.pi) • s₁)‖ ^ 2 := by
    refine hmain.2.trans_eq ?_
    rw [show μS = pointCloud5VarMeasure s₁ s₂ from rfl, pointCloud5VarMeasure,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2), smul_eq_mul, smul_eq_mul]
    dsimp only [qs, Fs, νs, αs, f]; rw [hf.1, hf.2.2.1]; ring
  have hlt : (Real.pi / 16) / D₁ < (Real.pi / 8) / D₁ :=
    div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hD₁
  have htop (r : ℝ) : Tendsto (fun D : ℝ ↦ 1 + r / D) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul r).const_add (1 : ℝ)
  have hzero {r : ℝ} (hr : 0 < r) :
      Tendsto (fun D : ℝ ↦ 1 + r / D) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.add_atTop tendsto_const_nhds
      (Filter.Tendsto.const_mul_atTop hr tendsto_inv_nhdsGT_zero)
  exact ⟨hmain.1, hsharp, hsharp.trans (add_le_add_right
      (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (sq_nonneg _)) 1),
    by ring, hlt, (show (1 / 2 : ℝ) * ((Real.pi / 8) / D₁) = (Real.pi / 16) / D₁ by
      ring) ▸ hlt.ne, htop c, htop _, htop _, hzero hc, hzero (by positivity),
    hzero (by positivity)⟩

/-- Existence of non-degenerate `PointCloud5` ground-truth vectors and positive variances. -/
theorem exists_pointCloud5_parameters {n : ℕ} (hn : 1 ≤ n) :
    ∃ va vb vc vd s₁ s₂ : EuclideanSpace ℝ (Fin n),
      va ≠ vb ∧ va ≠ vc ∧ va ≠ vd ∧ vb ≠ vc ∧ vb ≠ vd ∧ vc ≠ vd ∧
      ‖vb - vc‖ ^ 2 = Real.pi ∧ s₁ ≠ s₂ ∧ (∀ i, 0 ≤ s₁ i) ∧ (∃ i, 0 < s₁ i) ∧
      (∀ i, 0 ≤ s₂ i) ∧ (∃ i, 0 < s₂ i) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = i₀ then 1 else 0
  have he_app : e i₀ = 1 := by simp [e]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hne {a b : ℝ} (hab : a ≠ b) : a • e ≠ b • e := fun h ↦
    hab <| by simpa [he_app] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h
  have hsq : ‖(√Real.pi / 2) • e - -(√Real.pi / 2) • e‖ ^ 2 = Real.pi := by
    have hd : (√Real.pi / 2) • e - -(√Real.pi / 2) • e = √Real.pi • e := by ext j; simp; ring
    have he_sq : ‖e‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e, Finset.sum_ite_eq']
    rw [hd, norm_smul, mul_pow, he_sq, mul_one,
      Real.norm_of_nonneg hpi.le, Real.sq_sqrt Real.pi_pos.le]
  refine ⟨0, (√Real.pi / 2) • e, -(√Real.pi / 2) • e, (2 * √Real.pi) • e, e, (2 : ℝ) • e,
    by simpa using hne (a := 0) (b := √Real.pi / 2) (by linarith),
    by simpa using hne (a := 0) (b := -(√Real.pi / 2)) (by linarith),
    by simpa using hne (a := 0) (b := 2 * √Real.pi) (by linarith),
    by simpa using hne (a := √Real.pi / 2) (b := -(√Real.pi / 2)) (by linarith),
    by simpa using hne (a := √Real.pi / 2) (b := 2 * √Real.pi) (by linarith),
    by simpa using hne (a := -(√Real.pi / 2)) (b := 2 * √Real.pi) (by linarith), hsq,
    by simpa using hne (a := 1) (b := 2) (by norm_num),
    ?_, ⟨i₀, by simp [he_app]⟩, ?_, ⟨i₀, by simp [he_app]⟩⟩
  all_goals intro i; by_cases hi : i = i₀ <;> simp [e, hi]

end Papers.arxiv_2510_21691
