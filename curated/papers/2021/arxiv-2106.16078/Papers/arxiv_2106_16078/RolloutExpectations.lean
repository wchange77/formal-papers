module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2106_16078.MatrixPerturbation
public import Papers.arxiv_2106_16078.MomentDynamics

/-!
# Euclidean Norm, Rollout Measurability, and Moment-Trajectory Expectations

This module develops the Euclidean vector-norm, rank-one outer-product, Bochner-integral, and
stochastic rollout-expectation infrastructure required for Section 3 and Appendices C–G of
Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers, *Identification
of Linear Systems with Multiplicative Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`),
under standard Lean axioms:

1. **Euclidean vector, outer-product, vectorization, and Bochner-integral API**:
   `eucNorm` (`‖WithLp.toLp 2 v‖`), `pi_norm_le_eucNorm`, spectral-norm compatibility
   (`eucNorm_mulVec_le`), Bochner-integral bounds and integrability criteria
   (`eucNorm_integral_le`, `l2_opNorm_integral_le`, `integrable_of_ae_eucNorm_le`,
   `integrable_of_ae_l2_opNorm_le`, `vec_integral`), rank-one spectral-norm identities
   (`l2_opNorm_outerMat`, `l2_opNorm_outerMat_self`), vectorized Frobenius and transpose invariance
   (`eucNorm_vec_outerMat`, `eucNorm_vec_transpose`), and elimination-matrix contraction
   (`eucNorm_P1_mulVec_le`).
2. **Bilinear independence expectation factorization**: `integrable_mulVec_of_indepFun`,
   `integral_mulVec_of_indepFun`, `integrable_outerMat_of_indepFun`,
   `integral_outerMat_of_indepFun`, `integrable_kronecker_of_indepFun`, and
   `integral_kronecker_of_indepFun`.
3. **History measurability and moment-trajectory expectations**: `rolloutState`, `rolloutEval`,
   `measurable_rolloutEval`, `aemeasurable_rolloutTrajectory`,
   `indepFun_noise_state_input_of_history`, `indepFun_state_input_of_history`,
   `integrable_rolloutTrajectory`, `expected_rolloutTrajectory_eq`, `expected_crossOuter_eq`,
   `expected_vec_outerMat_rollout_step`, and `expected_reducedSecondMoment_eq`.

## Main declarations

* `Papers.arxiv_2106_16078.eucNorm`, `Papers.arxiv_2106_16078.eucNorm_mulVec_le`,
  `Papers.arxiv_2106_16078.eucNorm_integral_le`,
  `Papers.arxiv_2106_16078.l2_opNorm_integral_le`,
  `Papers.arxiv_2106_16078.integrable_of_ae_eucNorm_le`,
  `Papers.arxiv_2106_16078.integrable_of_ae_l2_opNorm_le`,
  `Papers.arxiv_2106_16078.vec_integral`,
  `Papers.arxiv_2106_16078.l2_opNorm_outerMat`,
  `Papers.arxiv_2106_16078.l2_opNorm_outerMat_self`,
  `Papers.arxiv_2106_16078.eucNorm_vec_outerMat`,
  `Papers.arxiv_2106_16078.eucNorm_vec_transpose`,
  `Papers.arxiv_2106_16078.eucNorm_P1_mulVec_le`.
* `Papers.arxiv_2106_16078.integrable_mulVec_of_indepFun`,
  `Papers.arxiv_2106_16078.integral_mulVec_of_indepFun`,
  `Papers.arxiv_2106_16078.integrable_outerMat_of_indepFun`,
  `Papers.arxiv_2106_16078.integral_outerMat_of_indepFun`,
  `Papers.arxiv_2106_16078.integrable_kronecker_of_indepFun`,
  `Papers.arxiv_2106_16078.integral_kronecker_of_indepFun`.
* `Papers.arxiv_2106_16078.rolloutState`, `Papers.arxiv_2106_16078.rolloutEval`,
  `Papers.arxiv_2106_16078.measurable_rolloutEval`,
  `Papers.arxiv_2106_16078.aemeasurable_rolloutTrajectory`,
  `Papers.arxiv_2106_16078.indepFun_noise_state_input_of_history`,
  `Papers.arxiv_2106_16078.indepFun_state_input_of_history`,
  `Papers.arxiv_2106_16078.integrable_rolloutTrajectory`,
  `Papers.arxiv_2106_16078.expected_rolloutTrajectory_eq`,
  `Papers.arxiv_2106_16078.expected_crossOuter_eq`,
  `Papers.arxiv_2106_16078.expected_vec_outerMat_rollout_step`,
  `Papers.arxiv_2106_16078.expected_reducedSecondMoment_eq`.

## Source correspondence

* Section 2 & Section 3.1 (`arxiv.tex`, lines 189–290): stochastic
  rollout dynamics and first/second moment recursions.
* Section 3.2.2 & Appendix C (`arxiv.tex`, lines 616–640,
  1415–1470): rollout expectation identities under Assumption 1.
* Appendix D (`arxiv.tex`, lines 1472–1700): Euclidean and spectral
  outer-product norm bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2106_16078

/-! ### 1. Euclidean Vector Norm, Outer Products, Vec-Frobenius, and Bochner Integrals -/

section EuclideanNormHelpers

/-- Euclidean `ℓ²` norm of a finite-dimensional real vector `v : ι → ℝ`, defined via
`EuclideanSpace ℝ ι` (`WithLp.toLp 2 v`). -/
def eucNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ‖WithLp.toLp 2 v‖

theorem eucNorm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) : eucNorm v = ‖WithLp.toLp 2 v‖ := by rfl

theorem eucNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ eucNorm v := by
  rw [eucNorm_def]; exact norm_nonneg _

@[simp]
theorem eucNorm_zero {ι : Type*} [Fintype ι] : eucNorm (0 : ι → ℝ) = 0 := by
  rw [eucNorm_def, WithLp.toLp_zero, norm_zero]

theorem eucNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    eucNorm v ^ 2 = ∑ i : ι, (v i) ^ 2 := by
  rw [eucNorm_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

theorem eucNorm_add_le {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    eucNorm (v + w) ≤ eucNorm v + eucNorm w := by
  rw [eucNorm_def, eucNorm_def, eucNorm_def, WithLp.toLp_add]; exact norm_add_le _ _

theorem eucNorm_sub_le {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    eucNorm (v - w) ≤ eucNorm v + eucNorm w := by
  rw [eucNorm_def, eucNorm_def, eucNorm_def, WithLp.toLp_sub]; exact norm_sub_le _ _

@[simp]
theorem eucNorm_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) : eucNorm (-v) = eucNorm v := by
  rw [eucNorm_def, eucNorm_def, WithLp.toLp_neg, norm_neg]

theorem eucNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    eucNorm (c • v) = |c| * eucNorm v := by
  rw [eucNorm_def, eucNorm_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem pi_norm_le_eucNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ‖v‖ ≤ eucNorm v := by
  refine (pi_norm_le_iff_of_nonneg (eucNorm_nonneg v)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  refine (sq_le_sq₀ (abs_nonneg _) (eucNorm_nonneg v)).mp ?_
  rw [sq_abs, eucNorm_sq]
  exact Finset.single_le_sum (f := fun j : ι ↦ (v j) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)

/-- Compatibility of the matrix spectral norm with the Euclidean vector norm. -/
theorem eucNorm_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (v : β → ℝ) : eucNorm (M *ᵥ v) ≤ ‖M‖ * eucNorm v := by
  rw [eucNorm_def, eucNorm_def]
  exact M.l2_opNorm_mulVec (WithLp.toLp 2 v)

/-- Bochner-integral Jensen bound in Euclidean norm on a probability space. -/
theorem eucNorm_integral_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {C : ℝ}
    (hX : ∀ᵐ ω ∂μ, eucNorm (X ω) ≤ C) : eucNorm (∫ ω, X ω ∂μ) ≤ C := by
  have hC : 0 ≤ C := by obtain ⟨ω₀, h⟩ := hX.exists; exact (eucNorm_nonneg (X ω₀)).trans h
  by_cases hint : Integrable X μ
  · let L : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.toContinuousLinearMap
    have hX' : ∀ᵐ ω ∂μ, ‖L (X ω)‖ ≤ C := hX.mono fun ω hω ↦ by rwa [← eucNorm_def]
    calc eucNorm (∫ ω, X ω ∂μ)
        = ‖L (∫ ω, X ω ∂μ)‖ := by rw [eucNorm_def]; rfl
      _ = ‖∫ ω, L (X ω) ∂μ‖ := by rw [L.integral_comp_comm hint]
      _ ≤ ∫ ω, ‖L (X ω)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, C ∂μ := integral_mono_ae (L.integrable_comp hint).norm (integrable_const C) hX'
      _ = C := by simp
  · rw [integral_undef hint, eucNorm_zero]; exact hC

/-- Bochner-integral norm bound in matrix spectral norm on a probability space. -/
theorem l2_opNorm_integral_le {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [DecidableEq β] {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Matrix α β ℝ} {C : ℝ}
    (hM : ∀ᵐ ω ∂μ, ‖M ω‖ ≤ C) : ‖∫ ω, M ω ∂μ‖ ≤ C := by
  have hC : 0 ≤ C := by obtain ⟨ω₀, h⟩ := hM.exists; exact (norm_nonneg (M ω₀)).trans h
  by_cases hint : Integrable M μ
  · calc ‖∫ ω, M ω ∂μ‖ ≤ ∫ ω, ‖M ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, C ∂μ := integral_mono_ae hint.norm (integrable_const C) hM
      _ = C := by simp
  · rw [integral_undef hint, norm_zero]; exact hC

theorem integrable_of_ae_eucNorm_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → ℝ} {C : ℝ}
    (hX_meas : AEMeasurable X μ) (hX_bdd : ∀ᵐ ω ∂μ, eucNorm (X ω) ≤ C) : Integrable X μ :=
  Integrable.of_bound hX_meas.aestronglyMeasurable C <|
    hX_bdd.mono fun ω hω ↦ (pi_norm_le_eucNorm (X ω)).trans hω

theorem integrable_of_ae_l2_opNorm_le {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [DecidableEq β] {μ : Measure Ω} [IsFiniteMeasure μ] {M : Ω → Matrix α β ℝ} {C : ℝ}
    (hM_meas : AEMeasurable M μ) (hM_bdd : ∀ᵐ ω ∂μ, ‖M ω‖ ≤ C) : Integrable M μ :=
  Integrable.of_bound hM_meas.aestronglyMeasurable C hM_bdd

private def vecCLM {p q : ℕ} : Matrix (Fin p) (Fin q) ℝ →L[ℝ] (Fin q × Fin p → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.vec, map_add' := Matrix.vec_add, map_smul' := Matrix.vec_smul }

private def matCLM {p q : ℕ} : (Fin q × Fin p → ℝ) →L[ℝ] Matrix (Fin p) (Fin q) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := mat
      map_add' := fun u v ↦ (Matrix.vecLinearEquiv ℝ (Fin p) (Fin q)).symm.map_add u v
      map_smul' := fun c u ↦ (Matrix.vecLinearEquiv ℝ (Fin p) (Fin q)).symm.map_smul c u }

/-- Column-stacking vectorization commutes unconditionally with Bochner integration. -/
theorem vec_integral {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {μ : Measure Ω}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) :
    Matrix.vec (∫ ω, M ω ∂μ) = ∫ ω, Matrix.vec (M ω) ∂μ := by
  by_cases hint : Integrable M μ
  · exact (vecCLM.integral_comp_comm hint).symm
  · have hnot : ¬ Integrable (fun ω ↦ Matrix.vec (M ω)) μ := fun hvec ↦
      hint ((show (fun ω ↦ matCLM (Matrix.vec (M ω))) = M from
        funext fun ω ↦ mat_vect (M ω)) ▸ matCLM.integrable_comp hvec)
    rw [integral_undef hint, integral_undef hnot]; exact Matrix.vec_zero

/-- Spectral norm of a rank-one outer product: `‖outerMat v w‖ = eucNorm v * eucNorm w`. -/
theorem l2_opNorm_outerMat {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (v : α → ℝ) (w : β → ℝ) : ‖outerMat v w‖ = eucNorm v * eucNorm w := by
  let T : EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := α) (n := β)).trans
      LinearMap.toContinuousLinearMap (outerMat v w)
  have hT (x : EuclideanSpace ℝ β) : T x = (inner ℝ (WithLp.toLp 2 w) x) • WithLp.toLp 2 v := by
    apply WithLp.ofLp_injective 2; ext i
    change (outerMat v w *ᵥ x.ofLp) i = (inner ℝ (WithLp.toLp 2 w) x) * v i
    rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [outerMat_apply, dotProduct, star_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound T (mul_nonneg (eucNorm_nonneg v) (eucNorm_nonneg w))
      fun x ↦ ?_
    rw [hT x, norm_smul, Real.norm_eq_abs, ← eucNorm_def]
    calc |inner ℝ (WithLp.toLp 2 w) x| * eucNorm v
        ≤ (‖WithLp.toLp 2 w‖ * ‖x‖) * eucNorm v :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (eucNorm_nonneg v)
      _ = eucNorm v * eucNorm w * ‖x‖ := by rw [← eucNorm_def]; ring
  · rcases (eucNorm_nonneg w).eq_or_lt with hw0 | hw_pos
    · rw [← hw0, mul_zero]; exact norm_nonneg _
    · have hle : ‖T (WithLp.toLp 2 w)‖ ≤ ‖outerMat v w‖ * eucNorm w := by
        rw [eucNorm_def]
        exact (outerMat v w).l2_opNorm_mulVec (WithLp.toLp 2 w)
      rw [hT, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _), ← eucNorm_def, ← eucNorm_def, sq, mul_assoc] at hle
      exact le_of_mul_le_mul_left (by linarith : eucNorm w * (eucNorm v * eucNorm w) ≤
        eucNorm w * ‖outerMat v w‖) hw_pos

/-- Spectral norm of a symmetric rank-one outer product: `‖outerMat v v‖ = eucNorm v ^ 2`. -/
theorem l2_opNorm_outerMat_self {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℝ) :
    ‖outerMat v v‖ = eucNorm v ^ 2 := by rw [l2_opNorm_outerMat, sq]

/-- Euclidean (Frobenius) norm of a vectorized rank-one outer product. -/
theorem eucNorm_vec_outerMat {n m : ℕ} (v : Fin n → ℝ) (w : Fin m → ℝ) :
    eucNorm (Matrix.vec (outerMat v w)) = eucNorm v * eucNorm w := by
  refine (sq_eq_sq₀ (eucNorm_nonneg _) (mul_nonneg (eucNorm_nonneg v) (eucNorm_nonneg w))).mp ?_
  rw [mul_pow, eucNorm_sq, eucNorm_sq, eucNorm_sq, Fintype.sum_prod_type, Finset.sum_mul, sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change (v i * w j) ^ 2 = (v i) ^ 2 * (w j) ^ 2; ring

/-- Transposing a matrix preserves the Euclidean (Frobenius) norm of its vectorization. -/
theorem eucNorm_vec_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    eucNorm (Matrix.vec Mᵀ) = eucNorm (Matrix.vec M) := by
  refine (sq_eq_sq₀ (eucNorm_nonneg _) (eucNorm_nonneg _)).mp ?_
  rw [eucNorm_sq, eucNorm_sq, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Applying the binary elimination matrix `P1 n` does not increase Euclidean norm. -/
theorem eucNorm_P1_mulVec_le {n : ℕ} (v : Fin n × Fin n → ℝ) :
    eucNorm (P1 n *ᵥ v) ≤ eucNorm v := by
  refine (sq_le_sq₀ (eucNorm_nonneg _) (eucNorm_nonneg _)).mp ?_
  rw [eucNorm_sq, eucNorm_sq]
  calc ∑ p : LowerTriIdx n, ((P1 n *ᵥ v) p) ^ 2
      = ∑ p : LowerTriIdx n, (v p.1) ^ 2 := Finset.sum_congr rfl fun p _ ↦ by rw [P1_mulVec_apply]
    _ = ∑ q ∈ univ.image (Subtype.val : LowerTriIdx n → Fin n × Fin n), (v q) ^ 2 := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
    _ ≤ ∑ q : Fin n × Fin n, (v q) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

end EuclideanNormHelpers

/-! ### 2. Independence Factorization, History Measurability, and Moment Expectations -/

section IndependenceAndMoments

private def mulVecCLM {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    (β → ℝ) →L[ℝ] (α → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ M *ᵥ v, map_add' := mulVec_add M, map_smul' := mulVec_smul M }

private def mulVecBilin {α β : Type*} [Fintype α] [Fintype β] :
    Matrix α β ℝ →L[ℝ] (β → ℝ) →L[ℝ] (α → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := mulVecCLM
      map_add' := fun M₁ M₂ ↦ by ext v i; simp [mulVecCLM, add_mulVec]
      map_smul' := fun c M ↦ by ext v i; simp [mulVecCLM, smul_mulVec] }

private def outerMatBilin {α β : Type*} [Fintype α] [Fintype β] :
    (α → ℝ) →L[ℝ] (β → ℝ) →L[ℝ] Matrix α β ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := outerMat v, map_add' := outerMat_add_right v
          map_smul' := fun c w ↦ by ext i j; simp [outerMat_apply]; ring }
      map_add' := fun v₁ v₂ ↦ by ext w i j; simp [outerMat_apply, add_mul]
      map_smul' := fun c v ↦ by ext w i j; simp [outerMat_apply, mul_assoc] }

private def kroneckerBilin {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] :
    Matrix α β ℝ →L[ℝ] Matrix γ δ ℝ →L[ℝ] Matrix (α × γ) (β × δ) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun N ↦ M ⊗ₖ N
          map_add' := fun N₁ N₂ ↦ by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_add]
          map_smul' := fun c N ↦ by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp; ring }
      map_add' := fun M₁ M₂ ↦ by ext N ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [add_mul]
      map_smul' := fun c M ↦ by ext N ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_assoc] }

private lemma kronecker_add_both {p q r s : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℝ) (C D : Matrix (Fin r) (Fin s) ℝ) :
    (A + B) ⊗ₖ (C + D) = A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C + B ⊗ₖ D := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.add_apply, Matrix.kronecker_apply]; ring

private lemma integral_mulVec_const {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {μ : Measure Ω} (M : Matrix α β ℝ) {v : Ω → β → ℝ} (hv : Integrable v μ) :
    (∫ ω, M *ᵥ v ω ∂μ) = M *ᵥ (∫ ω, v ω ∂μ) := (mulVecCLM M).integral_comp_comm hv

private lemma integrable_mulVec_const {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {μ : Measure Ω} (M : Matrix α β ℝ) {v : Ω → β → ℝ} (hv : Integrable v μ) :
    Integrable (fun ω ↦ M *ᵥ v ω) μ := (mulVecCLM M).integrable_comp hv

theorem integrable_mulVec_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [DecidableEq β] {μ : Measure Ω} {M : Ω → Matrix α β ℝ} {v : Ω → β → ℝ}
    (hind : IndepFun M v μ) (hM : Integrable M μ) (hv : Integrable v μ) :
    Integrable (fun ω ↦ M ω *ᵥ v ω) μ := hind.integrable_bilin hM hv mulVecBilin

theorem integral_mulVec_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [DecidableEq β] {μ : Measure Ω} {M : Ω → Matrix α β ℝ} {v : Ω → β → ℝ}
    (hind : IndepFun M v μ) (hM : Integrable M μ) (hv : Integrable v μ) :
    (∫ ω, M ω *ᵥ v ω ∂μ) = (∫ ω, M ω ∂μ) *ᵥ (∫ ω, v ω ∂μ) :=
  hind.integral_bilin hM hv mulVecBilin

theorem integrable_outerMat_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [DecidableEq β] {μ : Measure Ω} {v : Ω → α → ℝ} {w : Ω → β → ℝ}
    (hind : IndepFun v w μ) (hv : Integrable v μ) (hw : Integrable w μ) :
    Integrable (fun ω ↦ outerMat (v ω) (w ω)) μ := hind.integrable_bilin hv hw outerMatBilin

theorem integral_outerMat_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [DecidableEq β] {μ : Measure Ω} {v : Ω → α → ℝ} {w : Ω → β → ℝ}
    (hind : IndepFun v w μ) (hv : Integrable v μ) (hw : Integrable w μ) :
    (∫ ω, outerMat (v ω) (w ω) ∂μ) = outerMat (∫ ω, v ω ∂μ) (∫ ω, w ω ∂μ) :=
  hind.integral_bilin hv hw outerMatBilin

theorem integrable_kronecker_of_indepFun {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq β] [DecidableEq δ]
    {μ : Measure Ω} {M : Ω → Matrix α β ℝ} {N : Ω → Matrix γ δ ℝ}
    (hind : IndepFun M N μ) (hM : Integrable M μ) (hN : Integrable N μ) :
    Integrable (fun ω ↦ M ω ⊗ₖ N ω) μ := hind.integrable_bilin hM hN kroneckerBilin

theorem integral_kronecker_of_indepFun {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq β] [DecidableEq δ]
    {μ : Measure Ω} {M : Ω → Matrix α β ℝ} {N : Ω → Matrix γ δ ℝ}
    (hind : IndepFun M N μ) (hM : Integrable M μ) (hN : Integrable N μ) :
    (∫ ω, M ω ⊗ₖ N ω ∂μ) = (∫ ω, M ω ∂μ) ⊗ₖ (∫ ω, N ω ∂μ) :=
  hind.integral_bilin hM hN kroneckerBilin

/-- Random rollout state `x_t(ω)` generated by `rolloutTrajectory` from random initial state
`x₀`, input sequence `u`, and multiplicative noises `Abar`, `Bbar`. -/
abbrev rolloutState {Ω : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) : Fin n → ℝ :=
  rolloutTrajectory A B (fun r ↦ Abar r ω) (fun r ↦ Bbar r ω) (x₀ ω) (fun r ↦ u r ω) t

theorem rolloutState_def {Ω : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    rolloutState A B Abar Bbar x₀ u t ω =
      rolloutTrajectory A B (fun r ↦ Abar r ω) (fun r ↦ Bbar r ω) (x₀ ω) (fun r ↦ u r ω) t := by
  rfl

/-- Deterministic map expressing `x_t` as a measurable function of the history up to `t - 1`. -/
def rolloutEval {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (t : ℕ) →
    (Fin n → ℝ) × (Fin t → Fin m → ℝ) ×
      (Fin t → Matrix (Fin n) (Fin n) ℝ) × (Fin t → Matrix (Fin n) (Fin m) ℝ) →
    (Fin n → ℝ)
  | 0, h => h.1
  | t + 1, h =>
      systemStep A B (h.2.2.1 (Fin.last t)) (h.2.2.2 (Fin.last t))
        (rolloutEval A B t
          (h.1, h.2.1 ∘ Fin.castSucc, h.2.2.1 ∘ Fin.castSucc, h.2.2.2 ∘ Fin.castSucc))
        (h.2.1 (Fin.last t))

theorem rolloutEval_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : (Fin n → ℝ) × (Fin 0 → Fin m → ℝ) ×
      (Fin 0 → Matrix (Fin n) (Fin n) ℝ) × (Fin 0 → Matrix (Fin n) (Fin m) ℝ)) :
    rolloutEval A B 0 h = h.1 := by rfl

theorem rolloutEval_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (t : ℕ)
    (h : (Fin n → ℝ) × (Fin (t + 1) → Fin m → ℝ) ×
      (Fin (t + 1) → Matrix (Fin n) (Fin n) ℝ) × (Fin (t + 1) → Matrix (Fin n) (Fin m) ℝ)) :
    rolloutEval A B (t + 1) h =
      systemStep A B (h.2.2.1 (Fin.last t)) (h.2.2.2 (Fin.last t))
        (rolloutEval A B t
          (h.1, h.2.1 ∘ Fin.castSucc, h.2.2.1 ∘ Fin.castSucc, h.2.2.2 ∘ Fin.castSucc))
        (h.2.1 (Fin.last t)) := by rfl

/-- `rolloutEval A B t` is measurable in the rollout history. -/
theorem measurable_rolloutEval {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (t : ℕ) :
    Measurable (rolloutEval A B t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    let H := (Fin n → ℝ) × (Fin (t + 1) → Fin m → ℝ) ×
      (Fin (t + 1) → Matrix (Fin n) (Fin n) ℝ) × (Fin (t + 1) → Matrix (Fin n) (Fin m) ℝ)
    have hU_hist : Measurable fun h : H ↦ h.2.1 := measurable_fst.comp measurable_snd
    have hA_hist : Measurable fun h : H ↦ h.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hB_hist : Measurable fun h : H ↦ h.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hprev : Measurable fun h : H ↦
        rolloutEval A B t
          (h.1, h.2.1 ∘ Fin.castSucc, h.2.2.1 ∘ Fin.castSucc, h.2.2.2 ∘ Fin.castSucc) :=
      ih.comp (measurable_fst.prodMk <|
        (Measurable.of_eval fun s : Fin t ↦
          (measurable_pi_apply s.castSucc).comp hU_hist).prodMk <|
        (Measurable.of_eval fun s : Fin t ↦
          (measurable_pi_apply s.castSucc).comp hA_hist).prodMk
        (Measurable.of_eval fun s : Fin t ↦
          (measurable_pi_apply s.castSucc).comp hB_hist))
    have hU_last : Measurable fun h : H ↦ h.2.1 (Fin.last t) :=
      (measurable_pi_apply (Fin.last t)).comp hU_hist
    have hA_last : Measurable fun h : H ↦ h.2.2.1 (Fin.last t) :=
      (measurable_pi_apply (Fin.last t)).comp hA_hist
    have hB_last : Measurable fun h : H ↦ h.2.2.2 (Fin.last t) :=
      (measurable_pi_apply (Fin.last t)).comp hB_hist
    refine Measurable.of_eval fun i : Fin n ↦ ?_
    change Measurable fun h : H ↦
      ∑ j : Fin n, (A i j + h.2.2.1 (Fin.last t) i j) *
          rolloutEval A B t
            (h.1, h.2.1 ∘ Fin.castSucc, h.2.2.1 ∘ Fin.castSucc, h.2.2.2 ∘ Fin.castSucc) j +
        ∑ j : Fin m, (B i j + h.2.2.2 (Fin.last t) i j) * h.2.1 (Fin.last t) j
    refine (Finset.measurable_sum _ fun j _ ↦ ?_).add (Finset.measurable_sum _ fun j _ ↦ ?_)
    · exact (measurable_const.add ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp hA_last))).mul ((measurable_pi_apply j).comp hprev)
    · exact (measurable_const.add ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp hB_last))).mul ((measurable_pi_apply j).comp hU_last)

theorem rolloutTrajectory_eq_rolloutEval {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : ℕ → Matrix (Fin n) (Fin n) ℝ) (Bbar : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    rolloutTrajectory A B Abar Bbar x₀ u t =
      rolloutEval A B t (x₀, fun s : Fin t ↦ u s.val, fun s : Fin t ↦ Abar s.val,
        fun s : Fin t ↦ Bbar s.val) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rolloutTrajectory_succ, rolloutEval_succ, ih]; rfl

theorem aemeasurable_rolloutTrajectory {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {t : ℕ} (hx₀ : AEMeasurable x₀ μ) (hu : ∀ s < t, AEMeasurable (u s) μ)
    (hAbar : ∀ s < t, AEMeasurable (Abar s) μ) (hBbar : ∀ s < t, AEMeasurable (Bbar s) μ) :
    AEMeasurable (rolloutState A B Abar Bbar x₀ u t) μ := by
  have hEq : rolloutState A B Abar Bbar x₀ u t =
      fun ω ↦ rolloutEval A B t (x₀ ω, fun s : Fin t ↦ u s.val ω,
        fun s : Fin t ↦ Abar s.val ω, fun s : Fin t ↦ Bbar s.val ω) :=
    funext fun ω ↦ rolloutTrajectory_eq_rolloutEval A B _ _ _ _ t
  rw [hEq]
  exact (measurable_rolloutEval A B t).comp_aemeasurable <|
    hx₀.prodMk <| (aemeasurable_pi_iff.mpr fun s : Fin t ↦ hu s.val s.isLt).prodMk <|
    (aemeasurable_pi_iff.mpr fun s : Fin t ↦ hAbar s.val s.isLt).prodMk
      (aemeasurable_pi_iff.mpr fun s : Fin t ↦ hBbar s.val s.isLt)

theorem indepFun_noise_state_input_of_history {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {t : ℕ}
    (hind : IndepFun (fun ω ↦ (Abar t ω, Bbar t ω))
      (fun ω ↦ ((x₀ ω, fun s : Fin t ↦ u s.val ω, fun s : Fin t ↦ Abar s.val ω,
        fun s : Fin t ↦ Bbar s.val ω), u t ω)) μ) :
    IndepFun (fun ω ↦ (Abar t ω, Bbar t ω))
      (fun ω ↦ (rolloutState A B Abar Bbar x₀ u t ω, u t ω)) μ := by
  have hcomp := hind.comp measurable_id
    (((measurable_rolloutEval A B t).comp measurable_fst).prodMk measurable_snd)
  have hEq : (fun ω ↦ (rolloutState A B Abar Bbar x₀ u t ω, u t ω)) =
      (fun x ↦ ((rolloutEval A B t ∘ Prod.fst) x, x.2)) ∘
        fun ω ↦ ((x₀ ω, fun s : Fin t ↦ u s.val ω, fun s : Fin t ↦ Abar s.val ω,
          fun s : Fin t ↦ Bbar s.val ω), u t ω) :=
    funext fun ω ↦ Prod.ext (rolloutTrajectory_eq_rolloutEval A B _ _ _ _ t) rfl
  rwa [← hEq] at hcomp

theorem indepFun_state_input_of_history {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {t : ℕ}
    (hind : IndepFun (fun ω ↦ (x₀ ω, fun s : Fin t ↦ u s.val ω,
        fun s : Fin t ↦ Abar s.val ω, fun s : Fin t ↦ Bbar s.val ω)) (u t) μ) :
    IndepFun (rolloutState A B Abar Bbar x₀ u t) (u t) μ := by
  have hcomp := hind.comp (measurable_rolloutEval A B t) measurable_id
  have hEq : rolloutState A B Abar Bbar x₀ u t =
      rolloutEval A B t ∘ fun ω ↦ (x₀ ω, fun s : Fin t ↦ u s.val ω,
        fun s : Fin t ↦ Abar s.val ω, fun s : Fin t ↦ Bbar s.val ω) :=
    funext fun ω ↦ rolloutTrajectory_eq_rolloutEval A B _ _ _ _ t
  rwa [← hEq] at hcomp

private lemma kronecker_self_mulVec_outer_int {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} (M : Matrix (Fin p) (Fin q) ℝ)
    (Sigma' : Matrix (Fin p × Fin p) (Fin q × Fin q) ℝ)
    {Mbar : Ω → Matrix (Fin p) (Fin q) ℝ} {v : Ω → Fin q → ℝ}
    (hind : IndepFun Mbar v μ) (hMbar_int : Integrable Mbar μ)
    (hMbar2_int : Integrable (fun ω ↦ Mbar ω ⊗ₖ Mbar ω) μ)
    (hv2_int : Integrable (fun ω ↦ Matrix.vec (outerMat (v ω) (v ω))) μ)
    (hMbar_zero : (∫ ω, Mbar ω ∂μ) = 0)
    (hSigma' : (∫ ω, Mbar ω ⊗ₖ Mbar ω ∂μ) = Sigma') :
    Integrable (fun ω ↦ ((M + Mbar ω) ⊗ₖ (M + Mbar ω)) *ᵥ
        Matrix.vec (outerMat (v ω) (v ω))) μ ∧
      (∫ ω, ((M + Mbar ω) ⊗ₖ (M + Mbar ω)) *ᵥ Matrix.vec (outerMat (v ω) (v ω)) ∂μ) =
        (M ⊗ₖ M + Sigma') *ᵥ (∫ ω, Matrix.vec (outerMat (v ω) (v ω)) ∂μ) := by
  let V : Ω → Fin q × Fin q → ℝ := fun ω ↦ Matrix.vec (outerMat (v ω) (v ω))
  let R : Matrix (Fin p) (Fin q) ℝ →L[ℝ] Matrix (Fin p × Fin p) (Fin q × Fin q) ℝ :=
    kroneckerBilin.flip M
  have hV_c : Continuous fun x : Fin q → ℝ ↦ Matrix.vec (outerMat x x) :=
    continuous_pi fun ij ↦ (continuous_apply ij.2).mul (continuous_apply ij.1)
  have hSq_c : Continuous fun N : Matrix (Fin p) (Fin q) ℝ ↦ N ⊗ₖ N :=
    continuous_pi fun r ↦ continuous_pi fun c ↦
      ((continuous_apply c.1).comp (continuous_apply r.1)).mul
        ((continuous_apply c.2).comp (continuous_apply r.2))
  have h2_ind : IndepFun (fun ω ↦ M ⊗ₖ Mbar ω) V μ :=
    hind.comp (kroneckerBilin M).continuous.measurable hV_c.measurable
  have h3_ind : IndepFun (fun ω ↦ Mbar ω ⊗ₖ M) V μ :=
    hind.comp R.continuous.measurable hV_c.measurable
  have h4_ind : IndepFun (fun ω ↦ Mbar ω ⊗ₖ Mbar ω) V μ :=
    hind.comp hSq_c.measurable hV_c.measurable
  have hLM : Integrable (fun ω ↦ M ⊗ₖ Mbar ω) μ := (kroneckerBilin M).integrable_comp hMbar_int
  have hRM : Integrable (fun ω ↦ Mbar ω ⊗ₖ M) μ := R.integrable_comp hMbar_int
  have h1 : Integrable (fun ω ↦ (M ⊗ₖ M) *ᵥ V ω) μ := integrable_mulVec_const (M ⊗ₖ M) hv2_int
  have h2 : Integrable (fun ω ↦ (M ⊗ₖ Mbar ω) *ᵥ V ω) μ :=
    integrable_mulVec_of_indepFun h2_ind hLM hv2_int
  have h3 : Integrable (fun ω ↦ (Mbar ω ⊗ₖ M) *ᵥ V ω) μ :=
    integrable_mulVec_of_indepFun h3_ind hRM hv2_int
  have h4 : Integrable (fun ω ↦ (Mbar ω ⊗ₖ Mbar ω) *ᵥ V ω) μ :=
    integrable_mulVec_of_indepFun h4_ind hMbar2_int hv2_int
  have h2_eq : (∫ ω, (M ⊗ₖ Mbar ω) *ᵥ V ω ∂μ) = 0 := by
    rw [integral_mulVec_of_indepFun h2_ind hLM hv2_int,
      show (∫ ω, M ⊗ₖ Mbar ω ∂μ) = (kroneckerBilin M) (∫ ω, Mbar ω ∂μ) from
        (kroneckerBilin M).integral_comp_comm hMbar_int, hMbar_zero, map_zero, zero_mulVec]
  have h3_eq : (∫ ω, (Mbar ω ⊗ₖ M) *ᵥ V ω ∂μ) = 0 := by
    rw [integral_mulVec_of_indepFun h3_ind hRM hv2_int,
      show (∫ ω, Mbar ω ⊗ₖ M ∂μ) = R (∫ ω, Mbar ω ∂μ) from
        R.integral_comp_comm hMbar_int, hMbar_zero, map_zero, zero_mulVec]
  have hdec : (fun ω ↦ ((M + Mbar ω) ⊗ₖ (M + Mbar ω)) *ᵥ V ω) =
      fun ω ↦ (((M ⊗ₖ M) *ᵥ V ω + (M ⊗ₖ Mbar ω) *ᵥ V ω) + (Mbar ω ⊗ₖ M) *ᵥ V ω) +
        (Mbar ω ⊗ₖ Mbar ω) *ᵥ V ω := by
    funext ω; rw [kronecker_add_both]; simp only [add_mulVec]
  have h12 : Integrable (fun ω ↦ (M ⊗ₖ M) *ᵥ V ω + (M ⊗ₖ Mbar ω) *ᵥ V ω) μ := h1.add h2
  have h123 :
      Integrable (fun ω ↦ ((M ⊗ₖ M) *ᵥ V ω + (M ⊗ₖ Mbar ω) *ᵥ V ω) + (Mbar ω ⊗ₖ M) *ᵥ V ω) μ :=
    h12.add h3
  rw [hdec]
  refine ⟨h123.add h4, ?_⟩
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_mulVec_const (M ⊗ₖ M) hv2_int, h2_eq, h3_eq,
    integral_mulVec_of_indepFun h4_ind hMbar2_int hv2_int, hSigma', add_zero, add_zero, add_mulVec]

private lemma kronecker_cross_mulVec_outer_int {Ω : Type*} [MeasurableSpace Ω] {p q₁ q₂ : ℕ}
    {μ : Measure Ω} (M₁ : Matrix (Fin p) (Fin q₁) ℝ) (M₂ : Matrix (Fin p) (Fin q₂) ℝ)
    {M₁bar : Ω → Matrix (Fin p) (Fin q₁) ℝ} {M₂bar : Ω → Matrix (Fin p) (Fin q₂) ℝ}
    {v₁ : Ω → Fin q₂ → ℝ} {v₂ : Ω → Fin q₁ → ℝ}
    (hind_step : IndepFun (fun ω ↦ (M₁bar ω, M₂bar ω)) (fun ω ↦ (v₁ ω, v₂ ω)) μ)
    (hind_M : IndepFun M₁bar M₂bar μ)
    (hM₁_int : Integrable M₁bar μ) (hM₂_int : Integrable M₂bar μ)
    (hW_int : Integrable (fun ω ↦ Matrix.vec (outerMat (v₁ ω) (v₂ ω))) μ)
    (hM₁_zero : (∫ ω, M₁bar ω ∂μ) = 0) (hM₂_zero : (∫ ω, M₂bar ω ∂μ) = 0) :
    Integrable (fun ω ↦ ((M₁ + M₁bar ω) ⊗ₖ (M₂ + M₂bar ω)) *ᵥ
        Matrix.vec (outerMat (v₁ ω) (v₂ ω))) μ ∧
      (∫ ω, ((M₁ + M₁bar ω) ⊗ₖ (M₂ + M₂bar ω)) *ᵥ
          Matrix.vec (outerMat (v₁ ω) (v₂ ω)) ∂μ) =
        (M₁ ⊗ₖ M₂) *ᵥ (∫ ω, Matrix.vec (outerMat (v₁ ω) (v₂ ω)) ∂μ) := by
  let W : Ω → Fin q₁ × Fin q₂ → ℝ := fun ω ↦ Matrix.vec (outerMat (v₁ ω) (v₂ ω))
  let R : Matrix (Fin p) (Fin q₁) ℝ →L[ℝ] Matrix (Fin p × Fin p) (Fin q₁ × Fin q₂) ℝ :=
    kroneckerBilin.flip M₂
  have hW_c : Continuous fun xy : (Fin q₂ → ℝ) × (Fin q₁ → ℝ) ↦ Matrix.vec (outerMat xy.1 xy.2) :=
    continuous_pi fun ij ↦ ((continuous_apply ij.2).comp continuous_fst).mul
      ((continuous_apply ij.1).comp continuous_snd)
  have hK_c : Continuous fun pq : Matrix (Fin p) (Fin q₁) ℝ × Matrix (Fin p) (Fin q₂) ℝ ↦
      pq.1 ⊗ₖ pq.2 :=
    continuous_pi fun r ↦ continuous_pi fun c ↦
      ((continuous_apply c.1).comp ((continuous_apply r.1).comp continuous_fst)).mul
        ((continuous_apply c.2).comp ((continuous_apply r.2).comp continuous_snd))
  have h2_ind : IndepFun (fun ω ↦ M₁ ⊗ₖ M₂bar ω) W μ :=
    hind_step.comp ((kroneckerBilin M₁).continuous.comp continuous_snd).measurable hW_c.measurable
  have h3_ind : IndepFun (fun ω ↦ M₁bar ω ⊗ₖ M₂) W μ :=
    hind_step.comp (R.continuous.comp continuous_fst).measurable hW_c.measurable
  have h4_ind : IndepFun (fun ω ↦ M₁bar ω ⊗ₖ M₂bar ω) W μ :=
    hind_step.comp hK_c.measurable hW_c.measurable
  have hLM : Integrable (fun ω ↦ M₁ ⊗ₖ M₂bar ω) μ := (kroneckerBilin M₁).integrable_comp hM₂_int
  have hRM : Integrable (fun ω ↦ M₁bar ω ⊗ₖ M₂) μ := R.integrable_comp hM₁_int
  have hKM : Integrable (fun ω ↦ M₁bar ω ⊗ₖ M₂bar ω) μ :=
    integrable_kronecker_of_indepFun hind_M hM₁_int hM₂_int
  have h1 : Integrable (fun ω ↦ (M₁ ⊗ₖ M₂) *ᵥ W ω) μ := integrable_mulVec_const (M₁ ⊗ₖ M₂) hW_int
  have h2 : Integrable (fun ω ↦ (M₁ ⊗ₖ M₂bar ω) *ᵥ W ω) μ :=
    integrable_mulVec_of_indepFun h2_ind hLM hW_int
  have h3 : Integrable (fun ω ↦ (M₁bar ω ⊗ₖ M₂) *ᵥ W ω) μ :=
    integrable_mulVec_of_indepFun h3_ind hRM hW_int
  have h4 : Integrable (fun ω ↦ (M₁bar ω ⊗ₖ M₂bar ω) *ᵥ W ω) μ :=
    integrable_mulVec_of_indepFun h4_ind hKM hW_int
  have h2_eq : (∫ ω, (M₁ ⊗ₖ M₂bar ω) *ᵥ W ω ∂μ) = 0 := by
    rw [integral_mulVec_of_indepFun h2_ind hLM hW_int,
      show (∫ ω, M₁ ⊗ₖ M₂bar ω ∂μ) = (kroneckerBilin M₁) (∫ ω, M₂bar ω ∂μ) from
        (kroneckerBilin M₁).integral_comp_comm hM₂_int, hM₂_zero, map_zero, zero_mulVec]
  have h3_eq : (∫ ω, (M₁bar ω ⊗ₖ M₂) *ᵥ W ω ∂μ) = 0 := by
    rw [integral_mulVec_of_indepFun h3_ind hRM hW_int,
      show (∫ ω, M₁bar ω ⊗ₖ M₂ ∂μ) = R (∫ ω, M₁bar ω ∂μ) from
        R.integral_comp_comm hM₁_int, hM₁_zero, map_zero, zero_mulVec]
  have h4_eq : (∫ ω, (M₁bar ω ⊗ₖ M₂bar ω) *ᵥ W ω ∂μ) = 0 := by
    rw [integral_mulVec_of_indepFun h4_ind hKM hW_int,
      integral_kronecker_of_indepFun hind_M hM₁_int hM₂_int, hM₁_zero, hM₂_zero,
      show (0 : Matrix (Fin p) (Fin q₁) ℝ) ⊗ₖ (0 : Matrix (Fin p) (Fin q₂) ℝ) = 0 from by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp, zero_mulVec]
  have hdec : (fun ω ↦ ((M₁ + M₁bar ω) ⊗ₖ (M₂ + M₂bar ω)) *ᵥ W ω) =
      fun ω ↦ (((M₁ ⊗ₖ M₂) *ᵥ W ω + (M₁ ⊗ₖ M₂bar ω) *ᵥ W ω) + (M₁bar ω ⊗ₖ M₂) *ᵥ W ω) +
        (M₁bar ω ⊗ₖ M₂bar ω) *ᵥ W ω := by
    funext ω; rw [kronecker_add_both]; simp only [add_mulVec]
  have h12 : Integrable (fun ω ↦ (M₁ ⊗ₖ M₂) *ᵥ W ω + (M₁ ⊗ₖ M₂bar ω) *ᵥ W ω) μ := h1.add h2
  have h123 :
      Integrable (fun ω ↦ ((M₁ ⊗ₖ M₂) *ᵥ W ω + (M₁ ⊗ₖ M₂bar ω) *ᵥ W ω) +
        (M₁bar ω ⊗ₖ M₂) *ᵥ W ω) μ :=
    h12.add h3
  rw [hdec]
  refine ⟨h123.add h4, ?_⟩
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_mulVec_const (M₁ ⊗ₖ M₂) hW_int, h2_eq, h3_eq, h4_eq, add_zero, add_zero, add_zero]

/-- Integrability of `rolloutState` for all `t ≤ ℓ` under Assumption 1 integrability and
independence (without boundedness). -/
theorem integrable_rolloutTrajectory {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} (hx₀ : Integrable x₀ μ) (hu : ∀ s < ℓ, Integrable (u s) μ)
    (hAbar : ∀ s < ℓ, Integrable (Abar s) μ) (hBbar : ∀ s < ℓ, Integrable (Bbar s) μ)
    (hIndA : ∀ s < ℓ, IndepFun (Abar s) (rolloutState A B Abar Bbar x₀ u s) μ)
    (hIndB : ∀ s < ℓ, IndepFun (Bbar s) (u s) μ) :
    ∀ t ≤ ℓ, Integrable (rolloutState A B Abar Bbar x₀ u t) μ := by
  intro t ht
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    have ht_lt : t < ℓ := Nat.lt_of_succ_le ht
    have hxt := ih ht_lt.le
    have hstep : rolloutState A B Abar Bbar x₀ u (t + 1) =
        fun ω ↦ (A *ᵥ rolloutState A B Abar Bbar x₀ u t ω + B *ᵥ u t ω) +
          (Abar t ω *ᵥ rolloutState A B Abar Bbar x₀ u t ω + Bbar t ω *ᵥ u t ω) := by
      funext ω; rw [rolloutState_def, rolloutTrajectory_succ]
      change (A + Abar t ω) *ᵥ _ + (B + Bbar t ω) *ᵥ _ = _
      ext i; simp only [Pi.add_apply, add_mulVec]; ring
    rw [hstep]
    exact ((integrable_mulVec_const A hxt).add (integrable_mulVec_const B (hu t ht_lt))).add
      ((integrable_mulVec_of_indepFun (hIndA t ht_lt) (hAbar t ht_lt) hxt).add
        (integrable_mulVec_of_indepFun (hIndB t ht_lt) (hBbar t ht_lt) (hu t ht_lt)))

/-- **First-moment trajectory expectation identity**: under zero-mean independent multiplicative
noise, `𝔼[x_t] = firstMomentTrajectory A B 𝔼[x₀] (fun s ↦ 𝔼[u_s]) t` for all `t ≤ ℓ`. -/
theorem expected_rolloutTrajectory_eq {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} (hx₀ : Integrable x₀ μ) (hu : ∀ s < ℓ, Integrable (u s) μ)
    (hAbar : ∀ s < ℓ, Integrable (Abar s) μ) (hBbar : ∀ s < ℓ, Integrable (Bbar s) μ)
    (hIndA : ∀ s < ℓ, IndepFun (Abar s) (rolloutState A B Abar Bbar x₀ u s) μ)
    (hIndB : ∀ s < ℓ, IndepFun (Bbar s) (u s) μ)
    (hAbar0 : ∀ s < ℓ, (∫ ω, Abar s ω ∂μ) = 0) (hBbar0 : ∀ s < ℓ, (∫ ω, Bbar s ω ∂μ) = 0) :
    ∀ t ≤ ℓ, (∫ ω, rolloutState A B Abar Bbar x₀ u t ω ∂μ) =
      firstMomentTrajectory A B (∫ ω, x₀ ω ∂μ) (fun s ↦ ∫ ω, u s ω ∂μ) t := by
  have hx_int := integrable_rolloutTrajectory A B hx₀ hu hAbar hBbar hIndA hIndB
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht_lt : t < ℓ := Nat.lt_of_succ_le ht
    have hxt := hx_int t ht_lt.le
    have hAx : Integrable (fun ω ↦ Abar t ω *ᵥ rolloutState A B Abar Bbar x₀ u t ω) μ :=
      integrable_mulVec_of_indepFun (hIndA t ht_lt) (hAbar t ht_lt) hxt
    have hBu : Integrable (fun ω ↦ Bbar t ω *ᵥ u t ω) μ :=
      integrable_mulVec_of_indepFun (hIndB t ht_lt) (hBbar t ht_lt) (hu t ht_lt)
    have hnoise0 : (∫ ω, (Abar t ω *ᵥ rolloutState A B Abar Bbar x₀ u t ω +
        Bbar t ω *ᵥ u t ω) ∂μ) = 0 := by
      rw [integral_add hAx hBu,
        integral_mulVec_of_indepFun (hIndA t ht_lt) (hAbar t ht_lt) hxt,
        integral_mulVec_of_indepFun (hIndB t ht_lt) (hBbar t ht_lt) (hu t ht_lt),
        hAbar0 t ht_lt, hBbar0 t ht_lt, zero_mulVec, zero_mulVec, add_zero]
    have hstep := expected_systemStep μ A B (Abar t) (Bbar t)
      (rolloutState A B Abar Bbar x₀ u t) (u t)
      (fun i ↦ (integrable_pi_iff.mp hxt) i) (fun j ↦ (integrable_pi_iff.mp (hu t ht_lt)) j)
      (hAx.add hBu) hnoise0
    change (∫ ω, systemStep A B (Abar t ω) (Bbar t ω) _ (u t ω) ∂μ) =
      firstMomentStep A B (firstMomentTrajectory A B _ _ t) (∫ ω, u t ω ∂μ)
    rw [hstep, ih ht_lt.le]

/-- Under `IndepFun x u μ`, expected vectorized cross outer products factorize. -/
theorem expected_crossOuter_eq {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} {x : Ω → Fin n → ℝ} {u : Ω → Fin m → ℝ}
    (hind : IndepFun x u μ) (hx : Integrable x μ) (hu : Integrable u μ) :
    (∫ ω, vect (outerMat (x ω) (u ω)) ∂μ) = vect (outerMat (∫ ω, x ω ∂μ) (∫ ω, u ω ∂μ)) ∧
      (∫ ω, vect (outerMat (u ω) (x ω)) ∂μ) = vect (outerMat (∫ ω, u ω ∂μ) (∫ ω, x ω ∂μ)) :=
  ⟨by rw [← vec_integral, integral_outerMat_of_indepFun hind hx hu],
   by rw [← vec_integral, integral_outerMat_of_indepFun hind.symm hu hx]⟩

/-- One-step full vectorized second-moment expectation identity for a random system step under
independent zero-mean multiplicative noises. -/
theorem expected_vec_outerMat_rollout_step {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    {x : Ω → Fin n → ℝ} {u : Ω → Fin m → ℝ}
    {Abar : Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hx : Integrable x μ) (hx2 : Integrable (fun ω ↦ vect (outerMat (x ω) (x ω))) μ)
    (hu : Integrable u μ) (hu2 : Integrable (fun ω ↦ vect (outerMat (u ω) (u ω))) μ)
    (hAbar : Integrable Abar μ) (hBbar : Integrable Bbar μ)
    (hAbar2 : Integrable (fun ω ↦ Abar ω ⊗ₖ Abar ω) μ)
    (hBbar2 : Integrable (fun ω ↦ Bbar ω ⊗ₖ Bbar ω) μ)
    (hNoiseStep : IndepFun (fun ω ↦ (Abar ω, Bbar ω)) (fun ω ↦ (x ω, u ω)) μ)
    (hNoiseAB : IndepFun Abar Bbar μ) (hStateInput : IndepFun x u μ)
    (hAbar0 : (∫ ω, Abar ω ∂μ) = 0) (hBbar0 : (∫ ω, Bbar ω ∂μ) = 0)
    (hSigA : (∫ ω, Abar ω ⊗ₖ Abar ω ∂μ) = SigmaA')
    (hSigB : (∫ ω, Bbar ω ⊗ₖ Bbar ω ∂μ) = SigmaB') :
    Integrable (fun ω ↦ vect (outerMat (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))
        (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω)))) μ ∧
      (∫ ω, vect (outerMat (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))
          (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))) ∂μ) =
        fullSecondMomentStep A B SigmaA' SigmaB'
          (∫ ω, vect (outerMat (x ω) (x ω)) ∂μ) (∫ ω, vect (outerMat (u ω) (u ω)) ∂μ)
          (∫ ω, vect (outerMat (x ω) (u ω)) ∂μ) (∫ ω, vect (outerMat (u ω) (x ω)) ∂μ) := by
  have hW : Integrable (fun ω ↦ Matrix.vec (outerMat (x ω) (u ω))) μ :=
    vecCLM.integrable_comp (integrable_outerMat_of_indepFun hStateInput hx hu)
  have hW' : Integrable (fun ω ↦ Matrix.vec (outerMat (u ω) (x ω))) μ :=
    vecCLM.integrable_comp (integrable_outerMat_of_indepFun hStateInput.symm hu hx)
  have hIA : IndepFun Abar x μ := hNoiseStep.comp measurable_fst measurable_fst
  have hIB : IndepFun Bbar u μ := hNoiseStep.comp measurable_snd measurable_snd
  have hI2 : IndepFun (fun ω ↦ (Bbar ω, Abar ω)) (fun ω ↦ (x ω, u ω)) μ :=
    hNoiseStep.comp measurable_swap measurable_id
  have hI3 : IndepFun (fun ω ↦ (Abar ω, Bbar ω)) (fun ω ↦ (u ω, x ω)) μ :=
    hNoiseStep.comp measurable_id measurable_swap
  obtain ⟨hZ1, eZ1⟩ := kronecker_self_mulVec_outer_int A SigmaA' hIA hAbar hAbar2 hx2 hAbar0 hSigA
  obtain ⟨hZ4, eZ4⟩ := kronecker_self_mulVec_outer_int B SigmaB' hIB hBbar hBbar2 hu2 hBbar0 hSigB
  obtain ⟨hZ2, eZ2⟩ := kronecker_cross_mulVec_outer_int B A hI2 hNoiseAB.symm hBbar hAbar hW
    hBbar0 hAbar0
  obtain ⟨hZ3, eZ3⟩ := kronecker_cross_mulVec_outer_int A B hI3 hNoiseAB hAbar hBbar hW'
    hAbar0 hBbar0
  have hstep : (fun ω ↦ vect (outerMat (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))
      (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω)))) =
      fun ω ↦ (((A + Abar ω) ⊗ₖ (A + Abar ω)) *ᵥ vect (outerMat (x ω) (x ω)) +
        ((B + Bbar ω) ⊗ₖ (B + Bbar ω)) *ᵥ vect (outerMat (u ω) (u ω))) +
        ((B + Bbar ω) ⊗ₖ (A + Abar ω)) *ᵥ vect (outerMat (x ω) (u ω)) +
        ((A + Abar ω) ⊗ₖ (B + Bbar ω)) *ᵥ vect (outerMat (u ω) (x ω)) :=
    funext fun ω ↦ vec_outerMat_systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω)
  have hZ14 : Integrable (fun ω ↦ ((A + Abar ω) ⊗ₖ (A + Abar ω)) *ᵥ vect (outerMat (x ω) (x ω)) +
      ((B + Bbar ω) ⊗ₖ (B + Bbar ω)) *ᵥ vect (outerMat (u ω) (u ω))) μ := hZ1.add hZ4
  have hZ142 : Integrable (fun ω ↦ (((A + Abar ω) ⊗ₖ (A + Abar ω)) *ᵥ vect (outerMat (x ω) (x ω)) +
      ((B + Bbar ω) ⊗ₖ (B + Bbar ω)) *ᵥ vect (outerMat (u ω) (u ω))) +
      ((B + Bbar ω) ⊗ₖ (A + Abar ω)) *ᵥ vect (outerMat (x ω) (u ω))) μ := hZ14.add hZ2
  rw [hstep]
  refine ⟨hZ142.add hZ3, ?_⟩
  rw [integral_add hZ142 hZ3, integral_add hZ14 hZ2, integral_add hZ1 hZ4, eZ1, eZ4, eZ2, eZ3]
  rfl

/-- **Reduced second-moment trajectory expectation identity**: under Assumption 1 integrability
and independence, `𝔼[P₁ vec(x_t x_tᵀ)]` evolves by `reducedSecondMomentTrajectory`. -/
theorem expected_reducedSecondMoment_eq {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    {x₀ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    {Abar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {Bbar : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {ℓ : ℕ} (hx₀ : Integrable x₀ μ) (hx₀2 : Integrable (fun ω ↦ vect (outerMat (x₀ ω) (x₀ ω))) μ)
    (hu : ∀ s < ℓ, Integrable (u s) μ)
    (hu2 : ∀ s < ℓ, Integrable (fun ω ↦ vect (outerMat (u s ω) (u s ω))) μ)
    (hAbar : ∀ s < ℓ, Integrable (Abar s) μ) (hBbar : ∀ s < ℓ, Integrable (Bbar s) μ)
    (hAbar2 : ∀ s < ℓ, Integrable (fun ω ↦ Abar s ω ⊗ₖ Abar s ω) μ)
    (hBbar2 : ∀ s < ℓ, Integrable (fun ω ↦ Bbar s ω ⊗ₖ Bbar s ω) μ)
    (hNoiseStep : ∀ s < ℓ, IndepFun (fun ω ↦ (Abar s ω, Bbar s ω))
      (fun ω ↦ (rolloutState A B Abar Bbar x₀ u s ω, u s ω)) μ)
    (hNoiseAB : ∀ s < ℓ, IndepFun (Abar s) (Bbar s) μ)
    (hStateInput : ∀ s < ℓ, IndepFun (rolloutState A B Abar Bbar x₀ u s) (u s) μ)
    (hAbar0 : ∀ s < ℓ, (∫ ω, Abar s ω ∂μ) = 0) (hBbar0 : ∀ s < ℓ, (∫ ω, Bbar s ω ∂μ) = 0)
    (hSigA : ∀ s < ℓ, (∫ ω, Abar s ω ⊗ₖ Abar s ω ∂μ) = SigmaA')
    (hSigB : ∀ s < ℓ, (∫ ω, Bbar s ω ⊗ₖ Bbar s ω ∂μ) = SigmaB') :
    ∀ t ≤ ℓ,
      (∫ ω, P1 n *ᵥ vect (outerMat (rolloutState A B Abar Bbar x₀ u t ω)
          (rolloutState A B Abar Bbar x₀ u t ω)) ∂μ) =
        reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
          (∫ ω, P1 n *ᵥ vect (outerMat (x₀ ω) (x₀ ω)) ∂μ)
          (fun s ↦ ∫ ω, P2 m *ᵥ vect (outerMat (u s ω) (u s ω)) ∂μ)
          (fun s ↦ ∫ ω, vect (outerMat (rolloutState A B Abar Bbar x₀ u s ω) (u s ω)) ∂μ)
          (fun s ↦ ∫ ω, vect (outerMat (u s ω) (rolloutState A B Abar Bbar x₀ u s ω)) ∂μ) t := by
  let x := rolloutState A B Abar Bbar x₀ u
  have hx_int := integrable_rolloutTrajectory A B hx₀ hu hAbar hBbar
    (fun s hs ↦ (hNoiseStep s hs).comp measurable_fst measurable_fst)
    (fun s hs ↦ (hNoiseStep s hs).comp measurable_snd measurable_snd)
  have hboth : ∀ t ≤ ℓ, Integrable (fun ω ↦ vect (outerMat (x t ω) (x t ω))) μ ∧
      (∫ ω, P1 n *ᵥ vect (outerMat (x t ω) (x t ω)) ∂μ) =
        reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
          (∫ ω, P1 n *ᵥ vect (outerMat (x₀ ω) (x₀ ω)) ∂μ)
          (fun s ↦ ∫ ω, P2 m *ᵥ vect (outerMat (u s ω) (u s ω)) ∂μ)
          (fun s ↦ ∫ ω, vect (outerMat (x s ω) (u s ω)) ∂μ)
          (fun s ↦ ∫ ω, vect (outerMat (u s ω) (x s ω)) ∂μ) t := by
    intro t ht
    induction t with
    | zero => exact ⟨hx₀2, rfl⟩
    | succ t ih =>
      have ht_lt : t < ℓ := Nat.lt_of_succ_le ht
      obtain ⟨hXt_int, hXt_eq⟩ := ih ht_lt.le
      obtain ⟨hXnext_int, hXnext_full⟩ := expected_vec_outerMat_rollout_step A B SigmaA' SigmaB'
        (hx_int t ht_lt.le) hXt_int (hu t ht_lt) (hu2 t ht_lt) (hAbar t ht_lt) (hBbar t ht_lt)
        (hAbar2 t ht_lt) (hBbar2 t ht_lt) (hNoiseStep t ht_lt) (hNoiseAB t ht_lt)
        (hStateInput t ht_lt) (hAbar0 t ht_lt) (hBbar0 t ht_lt) (hSigA t ht_lt) (hSigB t ht_lt)
      have hQ1P1 : ∀ {k : ℕ} {v : Ω → Fin k → ℝ},
          Integrable (fun ω ↦ vect (outerMat (v ω) (v ω))) μ →
          Q1 k *ᵥ (∫ ω, P1 k *ᵥ vect (outerMat (v ω) (v ω)) ∂μ) =
            ∫ ω, vect (outerMat (v ω) (v ω)) ∂μ := fun {k v} hv ↦ by
        rw [integral_mulVec_const (P1 k) hv, mulVec_mulVec, ← T1_def,
          ← integral_mulVec_const (T1 k) hv]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
          T1_mulVec_vec (isSymm_outerMat_self (v ω)))
      refine ⟨hXnext_int, ?_⟩
      change (∫ ω, P1 n *ᵥ vect (outerMat (systemStep A B (Abar t ω) (Bbar t ω) (x t ω) (u t ω))
          (systemStep A B (Abar t ω) (Bbar t ω) (x t ω) (u t ω))) ∂μ) =
        reducedSecondMomentStep A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
          (reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB') _ _ _ _
            t) _ _ _
      rw [integral_mulVec_const (P1 n) hXnext_int, hXnext_full, ← hQ1P1 hXt_int,
        ← hQ1P1 (hu2 t ht_lt), ← Q2_def, ← P2_def, reducedSecondMomentStep_of_full, hXt_eq]
  exact fun t ht ↦ (hboth t ht).2

end IndependenceAndMoments

end Papers.arxiv_2106_16078
