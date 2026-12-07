module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Raphaëlle Tihon,
   "Simplified Kalman filter for online rating: one-fits-all approach", arXiv:2104.14012 (v1),
   https://arxiv.org/abs/2104.14012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2104_14012.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gaussian Kullback–Leibler Moment Projection Across Covariance Regimes

This module formalizes Kullback–Leibler projection onto multivariate Gaussian families with
full-matrix, diagonal-vector, and isotropic-scalar covariance structures from Section III-A and
Appendix A of Szczecinski and Tihon (`arXiv:2104.14012v1`): positive-definiteness of
`TauCeti.covMatrix P` for `P ≪ volume`, moment-projection parameters (`klProjMean`, `klProjCov`,
`klProjDiagVar`, `klProjScalarVar`), cross-entropy and KL excess identities, global minimization
and finite-KL uniqueness, covariance-model hierarchy, and a non-Gaussian mixture witness.

## Main declarations

* `Papers.arxiv_2104_14012.posDef_covMatrix_of_absolutelyContinuous_volume`,
  `Papers.arxiv_2104_14012.covMatrix_diag_pos_of_absolutelyContinuous_volume`,
  `Papers.arxiv_2104_14012.scalar_var_pos_of_absolutelyContinuous_volume`
* `Papers.arxiv_2104_14012.klProjMean`, `Papers.arxiv_2104_14012.klProjCov`,
  `Papers.arxiv_2104_14012.klProjDiagVar`, `Papers.arxiv_2104_14012.klProjScalarVar`
* `Papers.arxiv_2104_14012.gaussianCrossEntropyObj`,
  `Papers.arxiv_2104_14012.gaussianCrossEntropyObj_sub_eq_toReal_klDiv`,
  `Papers.arxiv_2104_14012.toReal_klDiv_sub_eq_gaussianCrossEntropyObj_sub`,
  `Papers.arxiv_2104_14012.gaussianCrossEntropyObj_diagonal`,
  `Papers.arxiv_2104_14012.gaussianCrossEntropyObj_scalar`
* `Papers.arxiv_2104_14012.prop_dkl_matrix_le`, `Papers.arxiv_2104_14012.prop_dkl_vector_le`,
  `Papers.arxiv_2104_14012.prop_dkl_scalar_le`
* `Papers.arxiv_2104_14012.prop_dkl_matrix_eq_iff`,
  `Papers.arxiv_2104_14012.prop_dkl_vector_eq_iff`,
  `Papers.arxiv_2104_14012.prop_dkl_scalar_eq_iff`,
  `Papers.arxiv_2104_14012.toReal_klDiv_diagonal_sub_diag`,
  `Papers.arxiv_2104_14012.toReal_klDiv_scalar_sub_trace`,
  `Papers.arxiv_2104_14012.klDiv_matrix_le_vector_le_scalar`,
  `Papers.arxiv_2104_14012.bivariateGaussianMixture_klProjection_witness`

## Source correspondence

* ``, ``, ``, ``,
  ``, ``, ``, ``,
  ``, `` in `main.arxiv.tex`
  (`arXiv:2104.14012v1`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2104_14012

open MeasureTheory ProbabilityTheory InformationTheory Matrix Real BigOperators
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Automatic Covariance Positive-Definiteness and Projection Parameters -/

variable {ι : Type*}

/-- Every Borel probability measure `P` on `EuclideanSpace ℝ ι` with `MemLp id 2 P` and
`P ≪ volume` has a positive-definite covariance matrix `(TauCeti.covMatrix P).PosDef`. -/
theorem posDef_covMatrix_of_absolutelyContinuous_volume [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hac : P ≪ volume) : (TauCeti.covMatrix P).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (TauCeti.isHermitian_covMatrix P) fun x hx ↦
    lt_of_le_of_ne
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (TauCeti.posSemidef_covMatrix P hP)).2 x)
      fun hzero ↦ ?_
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h ↦ hx (congr_arg WithLp.ofLp h)
  have hcov0 : covarianceBilin P v v = 0 := by
    rw [TauCeti.covarianceBilin_eq_covMatrix P hP v v, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct_comm, ← hzero]
  set m : EuclideanSpace ℝ ι := P[id]
  have hlin : MemLp (fun y : EuclideanSpace ℝ ι ↦ ⟪v, y - m⟫) 2 P :=
    (innerSL ℝ v).comp_memLp' (hP.sub (memLp_const m))
  have hint_sq : Integrable (fun y : EuclideanSpace ℝ ι ↦ ⟪v, y - m⟫ ^ 2) P := by
    simpa only [sq, Pi.mul_def] using hlin.integrable_mul hlin
  have hint0 : ∫ y, ⟪v, y - m⟫ ^ 2 ∂P = 0 := by
    rw [← hcov0, covarianceBilin_apply hP v v]; exact integral_congr_ae (.of_forall fun _ ↦ sq _)
  have hae : ∀ᵐ y ∂P, ⟪v, y - m⟫ = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hint0]
      with _ hy using sq_eq_zero_iff.mp hy
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hK : K ≠ ⊤ := fun htop ↦ hv (inner_self_eq_zero.mp (htop ▸ Submodule.mem_top : v ∈ K))
  let H : Set (EuclideanSpace ℝ ι) := {y | ⟪v, y - m⟫ = 0}
  have hvolH : volume H = 0 := by
    rw [show H = (fun y ↦ y + (-m)) ⁻¹' (K : Set (EuclideanSpace ℝ ι)) by
      ext y; simp [H, K, sub_eq_add_neg], measure_preimage_add_right]
    exact volume.addHaar_submodule K hK
  have hPHc : P Hᶜ = 0 := ae_iff.mp hae
  have huniv : P Set.univ = 0 := nonpos_iff_eq_zero.mp <|
    (congr_arg P (Set.union_compl_self H).symm).le.trans
      ((measure_union_le H Hᶜ).trans (by simp [hac hvolH, hPHc]))
  simp at huniv

/-- Every diagonal variance of a square-integrable probability measure `P ≪ volume` is positive. -/
theorem covMatrix_diag_pos_of_absolutelyContinuous_volume [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hac : P ≪ volume) (m : ι) : 0 < TauCeti.covMatrix P m m :=
  (posDef_covMatrix_of_absolutelyContinuous_volume hP hac).diag_pos

/-- Positive arithmetic-mean variance of a positive-definite covariance matrix on nonempty `ι`. -/
theorem scalar_var_pos_of_posDef [Fintype ι] [Nonempty ι] {P : Measure (EuclideanSpace ℝ ι)}
    (hS : (TauCeti.covMatrix P).PosDef) :
    0 < (Fintype.card ι : ℝ)⁻¹ * ∑ m : ι, TauCeti.covMatrix P m m :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun _ _ ↦ hS.diag_pos) Finset.univ_nonempty)

/-- Positive arithmetic-mean variance of any square-integrable probability measure `P ≪ volume`. -/
theorem scalar_var_pos_of_absolutelyContinuous_volume [Fintype ι] [Nonempty ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hac : P ≪ volume) :
    0 < (Fintype.card ι : ℝ)⁻¹ * ∑ m : ι, TauCeti.covMatrix P m m :=
  scalar_var_pos_of_posDef (posDef_covMatrix_of_absolutelyContinuous_volume hP hac)

/-- Mean parameter `μ = ∫ θ, θ ∂P` of the Kullback–Leibler Gaussian projection of `P`. -/
noncomputable def klProjMean [Fintype ι] (P : Measure (EuclideanSpace ℝ ι)) :
    EuclideanSpace ℝ ι := ∫ θ, θ ∂P
lemma klProjMean_def [Fintype ι] (P : Measure (EuclideanSpace ℝ ι)) : klProjMean P = ∫ θ, θ ∂P :=
  by rfl

/-- Coordinatewise expectation identity for `klProjMean` when `id` is Bochner integrable. -/
theorem klProjMean_apply [Fintype ι] {P : Measure (EuclideanSpace ℝ ι)}
    (hP : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P) (m : ι) :
    (klProjMean P).ofLp m = ∫ θ, θ.ofLp m ∂P := by
  have hcoord : ∀ j : ι, Integrable (fun θ : EuclideanSpace ℝ ι ↦ θ j) P := fun j ↦ by
    simpa only [Function.comp_def, id_eq, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hP
  rw [klProjMean_def]; exact eval_integral_piLp (q := 2) hcoord m

/-- Full covariance matrix parameter `V = TauCeti.covMatrix P` of the KL Gaussian projection. -/
noncomputable def klProjCov (P : Measure (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  TauCeti.covMatrix P
lemma klProjCov_def (P : Measure (EuclideanSpace ℝ ι)) : klProjCov P = TauCeti.covMatrix P :=
  by rfl
@[simp] lemma klProjCov_apply (P : Measure (EuclideanSpace ℝ ι)) (i j : ι) :
    klProjCov P i j = cov[fun θ : EuclideanSpace ℝ ι ↦ θ.ofLp i,
      fun θ : EuclideanSpace ℝ ι ↦ θ.ofLp j; P] := by rw [klProjCov_def, TauCeti.covMatrix_apply]

/-- Entrywise centered outer-product expectation representation of `klProjCov`. -/
theorem klProjCov_eq_integral_sub_mul_sub [Fintype ι] {P : Measure (EuclideanSpace ℝ ι)}
    (hP : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P) (i j : ι) :
    klProjCov P i j =
      ∫ θ, (θ.ofLp i - (klProjMean P).ofLp i) * (θ.ofLp j - (klProjMean P).ofLp j) ∂P := by
  rw [klProjCov_apply, covariance, klProjMean_apply hP i, klProjMean_apply hP j]

/-- Diagonal variance vector `v = diag(covMatrix P)` of the vector-covariance KL projection. -/
noncomputable def klProjDiagVar (P : Measure (EuclideanSpace ℝ ι)) : ι → ℝ :=
  Matrix.diag (TauCeti.covMatrix P)
lemma klProjDiagVar_def (P : Measure (EuclideanSpace ℝ ι)) :
    klProjDiagVar P = Matrix.diag (TauCeti.covMatrix P) := by rfl
@[simp] lemma klProjDiagVar_apply (P : Measure (EuclideanSpace ℝ ι)) (m : ι) :
    klProjDiagVar P m = TauCeti.covMatrix P m m := by rfl

/-- `klProjDiagVar P` equals the vector of coordinatewise variances `m ↦ Var[θ_m; P]`. -/
theorem klProjDiagVar_eq_variance [Finite ι] (P : Measure (EuclideanSpace ℝ ι)) :
    klProjDiagVar P = fun m ↦ Var[fun θ : EuclideanSpace ℝ ι ↦ θ.ofLp m; P] := by
  let _ := Fintype.ofFinite ι; ext m
  have hmeas : Measurable (fun θ : EuclideanSpace ℝ ι ↦ θ.ofLp m) := by fun_prop
  rw [klProjDiagVar_apply, TauCeti.covMatrix_apply]; exact covariance_self hmeas.aemeasurable

/-- Scalar variance parameter `v = M⁻¹ ∑_m v_m` of the isotropic KL projection. -/
noncomputable def klProjScalarVar [Fintype ι] (P : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ m : ι, klProjDiagVar P m
lemma klProjScalarVar_def [Fintype ι] (P : Measure (EuclideanSpace ℝ ι)) :
    klProjScalarVar P = (Fintype.card ι : ℝ)⁻¹ * ∑ m : ι, klProjDiagVar P m := by rfl
theorem klProjScalarVar_eq_inv_card_mul_trace [Fintype ι] (P : Measure (EuclideanSpace ℝ ι)) :
    klProjScalarVar P = (Fintype.card ι : ℝ)⁻¹ * (TauCeti.covMatrix P).trace := by rfl

/-- Consistency of `klProjMean` and `klProjCov` on `skillTransitionMeasure β_t ε_t θ_prev`. -/
theorem klProjMean_cov_skillTransitionMeasure [Fintype ι] [DecidableEq ι]
    (β_t : ℝ) {ε_t : ℝ} (hε : 0 ≤ ε_t) (θ_prev : EuclideanSpace ℝ ι) :
    klProjMean (skillTransitionMeasure β_t ε_t θ_prev) = β_t • θ_prev ∧
      klProjCov (skillTransitionMeasure β_t ε_t θ_prev) = ε_t • (1 : Matrix ι ι ℝ) := by
  rw [skillTransitionMeasure_def, klProjMean_def, klProjCov_def]
  exact ⟨integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian _ (Matrix.PosDef.one.posSemidef.smul hε)⟩

/-! ### Matrix, Diagonal-Vector, and Scalar-Isotropic KL Projections -/
section KLProjectionOptimality
variable [Fintype ι] [DecidableEq ι]

private lemma inv_diagonal_of_pos {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i ↦ (v i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]; ext i j
  rcases eq_or_ne i j with rfl | hij <;> simp [(hv i).ne', *]
private lemma trace_inv_diagonal_mul {v : ι → ℝ} (hv : ∀ i, 0 < v i) (S : Matrix ι ι ℝ) :
    ((Matrix.diagonal v)⁻¹ * S).trace = ∑ i : ι, S i i / v i := by
  rw [inv_diagonal_of_pos hv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, div_eq_inv_mul]
private lemma inner_inv_diagonal_sub {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ m : EuclideanSpace ℝ ι) :
    ⟪μ - m, (Matrix.diagonal v)⁻¹.toEuclideanLin (μ - m)⟫ =
      ∑ i : ι, (μ.ofLp i - m.ofLp i) ^ 2 / v i := by
  rw [inv_diagonal_of_pos hv]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.sub_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
omit [Fintype ι] in private lemma smul_one_eq_diagonal (v : ℝ) :
    v • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ v) := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
private lemma log_div_add_div_sub_one_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ Real.log (b / a) + a / b - 1 := by
  linarith [Real.log_le_sub_one_of_pos (div_pos ha hb),
    show Real.log (b / a) = -Real.log (a / b) by rw [← Real.log_inv, inv_div]]
private lemma log_div_add_div_sub_one_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (b / a) + a / b - 1 = 0 ↔ b = a := by
  refine ⟨fun h0 ↦ ?_, fun hba ↦ by simp [hba, div_self ha.ne']⟩; by_contra hne
  linarith [Real.log_lt_sub_one_of_pos (div_pos ha hb) (div_ne_one_of_ne (Ne.symm hne)),
    show Real.log (b / a) = -Real.log (a / b) by rw [← Real.log_inv, inv_div]]

/-- Gaussian negative log-likelihood cross-entropy objective on `EuclideanSpace ℝ ι`. -/
noncomputable def gaussianCrossEntropyObj (P : Measure (EuclideanSpace ℝ ι))
    (μ : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * (Real.log (((2 * Real.pi) • V).det) + ∫ θ, ⟪θ - μ, V⁻¹.toEuclideanLin (θ - μ)⟫ ∂P)
lemma gaussianCrossEntropyObj_def (P : Measure (EuclideanSpace ℝ ι)) (μ : EuclideanSpace ℝ ι)
    (V : Matrix ι ι ℝ) : gaussianCrossEntropyObj P μ V = 2⁻¹ *
      (Real.log (((2 * Real.pi) • V).det) + ∫ θ, ⟪θ - μ, V⁻¹.toEuclideanLin (θ - μ)⟫ ∂P) := by rfl

/-- Difference of `gaussianCrossEntropyObj` from `(klProjMean P, klProjCov P)`. -/
theorem gaussianCrossEntropyObj_sub_eq_toReal_klDiv {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    gaussianCrossEntropyObj P μ V - gaussianCrossEntropyObj P (klProjMean P) (klProjCov P) =
      (klDiv (multivariateGaussian (klProjMean P) (klProjCov P))
        (multivariateGaussian μ V)).toReal := by
  have h2pi : (2 * Real.pi) ^ Fintype.card ι ≠ 0 := (pow_pos (by positivity) _).ne'
  have hsym : ⟪(∫ y, y ∂P) - μ, V⁻¹.toEuclideanLin ((∫ y, y ∂P) - μ)⟫ =
      ⟪μ - ∫ y, y ∂P, V⁻¹.toEuclideanLin (μ - ∫ y, y ∂P)⟫ := by
    rw [show (∫ y, y ∂P) - μ = -(μ - ∫ y, y ∂P) by abel, map_neg, inner_neg_left,
      inner_neg_right, neg_neg]
  rw [gaussianCrossEntropyObj_def, gaussianCrossEntropyObj_def, klProjMean_def, klProjCov_def,
    toReal_klDiv_multivariateGaussian _ _ hS hV,
    integral_inner_toEuclideanLin_sub_eq_trace_add hP hV.inv.isHermitian μ,
    integral_inner_toEuclideanLin_sub_eq_trace_add hP hS.inv.isHermitian (∫ y, y ∂P),
    Matrix.det_smul, Matrix.det_smul, Real.log_mul h2pi hV.det_pos.ne',
    Real.log_mul h2pi hS.det_pos.ne', Real.log_div hV.det_pos.ne' hS.det_pos.ne',
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), Matrix.trace_one,
    sub_self, map_zero, inner_zero_right, add_zero]; linarith [hsym]

/-- Constant-difference relation between `(klDiv P (multivariateGaussian μ V)).toReal` and
`gaussianCrossEntropyObj P μ V` when `klDiv P` to the moment projection is finite. -/
theorem toReal_klDiv_sub_eq_gaussianCrossEntropyObj_sub {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (hfin : klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≠ ∞) :
    (klDiv P (multivariateGaussian μ V)).toReal -
      (klDiv P (multivariateGaussian (klProjMean P) (klProjCov P))).toReal =
      gaussianCrossEntropyObj P μ V - gaussianCrossEntropyObj P (klProjMean P) (klProjCov P) := by
  rw [gaussianCrossEntropyObj_sub_eq_toReal_klDiv hP hS μ hV,
    klDiv_eq_klDiv_multivariateGaussian_add hP hS rfl rfl μ hV, ← klProjMean_def, klProjCov_def]
  rw [klProjCov_def] at hfin
  rw [ENNReal.toReal_add hfin (klDiv_multivariateGaussian_ne_top hS hV), add_sub_cancel_left]

/-- Diagonal-covariance specialization of `gaussianCrossEntropyObj` at `μ = klProjMean P`. -/
theorem gaussianCrossEntropyObj_diagonal {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {v : ι → ℝ} (hv : ∀ m, 0 < v m) :
    gaussianCrossEntropyObj P (klProjMean P) (Matrix.diagonal v) =
      2⁻¹ * (Fintype.card ι : ℝ) * Real.log (2 * Real.pi) +
        2⁻¹ * ∑ m : ι, Real.log (v m) + ∑ m : ι, klProjDiagVar P m / (2 * v m) := by
  have hDv : (Matrix.diagonal v).PosDef := Matrix.PosDef.diagonal hv
  rw [gaussianCrossEntropyObj_def, klProjMean_def,
    integral_inner_toEuclideanLin_sub_eq_trace_add hP hDv.inv.isHermitian, sub_self, map_zero,
    inner_zero_right, add_zero, Matrix.det_smul,
    Real.log_mul (pow_pos (by positivity : 0 < 2 * Real.pi) _).ne' hDv.det_pos.ne', Real.log_pow,
    Matrix.det_diagonal, Real.log_prod fun m _ ↦ (hv m).ne', trace_inv_diagonal_mul hv]
  have hdiv : ∑ m : ι, klProjDiagVar P m / (2 * v m) =
      2⁻¹ * ∑ m : ι, TauCeti.covMatrix P m m / v m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [klProjDiagVar_apply]; ring
  linarith [hdiv]

/-- Isotropic scalar-covariance specialization of `gaussianCrossEntropyObj`. -/
theorem gaussianCrossEntropyObj_scalar {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {v : ℝ} (hv : 0 < v) :
    gaussianCrossEntropyObj P (klProjMean P) (v • (1 : Matrix ι ι ℝ)) =
      2⁻¹ * (Fintype.card ι : ℝ) * Real.log (2 * Real.pi) +
        2⁻¹ * (Fintype.card ι : ℝ) * Real.log v + (2 * v)⁻¹ * ∑ m : ι, klProjDiagVar P m := by
  rw [smul_one_eq_diagonal, gaussianCrossEntropyObj_diagonal hP (fun _ ↦ hv)]
  linarith [show ∑ _m : ι, Real.log v = (Fintype.card ι : ℝ) * Real.log v by simp,
    show ∑ m : ι, klProjDiagVar P m / (2 * v) = (2 * v)⁻¹ * ∑ m : ι, klProjDiagVar P m by
      rw [← Finset.sum_div, div_eq_inv_mul]]

private lemma klDiv_gaussian_proj_aux {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    {μ₁ μ₂ : EuclideanSpace ℝ ι} {V₁ V₂ : Matrix ι ι ℝ} (hV₁ : V₁.PosDef) (hV₂ : V₂.PosDef) :
    let G := multivariateGaussian (klProjMean P) (TauCeti.covMatrix P)
    ((klDiv G (multivariateGaussian μ₁ V₁)).toReal ≤
      (klDiv G (multivariateGaussian μ₂ V₂)).toReal →
      klDiv P (multivariateGaussian μ₁ V₁) ≤ klDiv P (multivariateGaussian μ₂ V₂)) ∧
    (klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≠ ∞ →
      klDiv P (multivariateGaussian μ₁ V₁) = klDiv P (multivariateGaussian μ₂ V₂) →
      (klDiv G (multivariateGaussian μ₁ V₁)).toReal =
      (klDiv G (multivariateGaussian μ₂ V₂)).toReal) := by
  intro G; refine ⟨fun hle ↦ ?_, fun hfin heq ↦ ?_⟩
  · rw [klDiv_eq_klDiv_multivariateGaussian_add hP hS rfl rfl μ₁ hV₁,
      klDiv_eq_klDiv_multivariateGaussian_add hP hS rfl rfl μ₂ hV₂, ← klProjMean_def]
    exact add_le_add_right ((ENNReal.toReal_le_toReal (klDiv_multivariateGaussian_ne_top hS hV₁)
      (klDiv_multivariateGaussian_ne_top hS hV₂)).mp hle) _
  · rw [klDiv_eq_klDiv_multivariateGaussian_add hP hS rfl rfl μ₁ hV₁,
      klDiv_eq_klDiv_multivariateGaussian_add hP hS rfl rfl μ₂ hV₂, ← klProjMean_def,
      ← klProjCov_def] at heq
    exact congr_arg ENNReal.toReal ((ENNReal.add_right_inj hfin).mp heq)

/-- **Full-matrix Gaussian KL projection optimality**. -/
theorem prop_dkl_matrix_le {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≤
      klDiv P (multivariateGaussian μ V) := by
  rw [klDiv_eq_klDiv_multivariateGaussian_add hP hS rfl rfl μ hV, klProjMean_def, klProjCov_def]
  exact le_self_add

/-- Full-matrix Gaussian KL projection optimality for absolutely continuous `P ≪ volume`. -/
theorem prop_dkl_matrix_le_of_absolutelyContinuous_volume {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hac : P ≪ volume)
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≤
      klDiv P (multivariateGaussian μ V) :=
  prop_dkl_matrix_le hP (posDef_covMatrix_of_absolutelyContinuous_volume hP hac) μ hV

/-- **Full-matrix Gaussian KL projection uniqueness** under finite relative entropy. -/
theorem prop_dkl_matrix_eq_iff {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    {μ : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (hfin : klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≠ ∞) :
    klDiv P (multivariateGaussian μ V) =
      klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ↔
      μ = klProjMean P ∧ V = klProjCov P := by
  refine ⟨fun heq ↦ ?_, fun ⟨hμ, hV_eq⟩ ↦ by rw [hμ, hV_eq]⟩
  rw [klDiv_eq_klDiv_multivariateGaussian_add hP hS rfl rfl μ hV, ← klProjMean_def,
    ← klProjCov_def] at heq
  nth_rw 2 [← add_zero (klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)))] at heq
  have hmeas := klDiv_eq_zero_iff.mp ((ENNReal.add_right_inj hfin).mp heq)
  refine ⟨(by simpa only [integral_id_multivariateGaussian] using
      congr_arg (fun ν : Measure (EuclideanSpace ℝ ι) ↦ ∫ x, x ∂ν) hmeas : klProjMean P = μ).symm,
    ?_⟩
  rw [klProjCov_def] at hmeas ⊢
  exact (by simpa only [TauCeti.Probability.covMatrix_multivariateGaussian _ hS.posSemidef,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hV.posSemidef] using
    congr_arg TauCeti.covMatrix hmeas : TauCeti.covMatrix P = V).symm

/-- **Exact diagonal-Gaussian KL excess identity**. -/
theorem toReal_klDiv_diagonal_sub_diag (m μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    (klDiv (multivariateGaussian m S) (multivariateGaussian μ (Matrix.diagonal v))).toReal -
      (klDiv (multivariateGaussian m S)
        (multivariateGaussian m (Matrix.diagonal (Matrix.diag S)))).toReal =
      2⁻¹ * (∑ i : ι, (Real.log (v i / S i i) + S i i / v i - 1) +
        ∑ i : ι, (μ.ofLp i - m.ofLp i) ^ 2 / v i) := by
  have hSd : ∀ i, 0 < S.diag i := fun i ↦ by rw [Matrix.diag_apply]; exact hS.diag_pos
  have hDv : (Matrix.diagonal v).PosDef := Matrix.PosDef.diagonal hv
  have hDS : (Matrix.diagonal S.diag).PosDef := Matrix.PosDef.diagonal hSd
  have hlog : ∀ {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hDw : (Matrix.diagonal w).PosDef),
      Real.log ((Matrix.diagonal w).det / S.det) = (∑ i, Real.log (w i)) - Real.log S.det :=
    fun hw hDw ↦ by rw [Real.log_div hDw.det_pos.ne' hS.det_pos.ne', Matrix.det_diagonal,
      Real.log_prod fun i _ ↦ (hw i).ne']
  have htr_S : ((Matrix.diagonal S.diag)⁻¹ * S).trace = (Fintype.card ι : ℝ) := by
    have h1 : ∀ i ∈ (Finset.univ : Finset ι), S i i / S.diag i = (1 : ℝ) := fun i _ ↦ by
      rw [Matrix.diag_apply]; exact div_self hS.diag_pos.ne'
    rw [trace_inv_diagonal_mul hSd S, Finset.sum_congr rfl h1]; simp
  have hcomb : (∑ i : ι, Real.log (v i)) - (∑ i : ι, Real.log (S.diag i)) +
      (∑ i : ι, S i i / v i) - (Fintype.card ι : ℝ) =
      ∑ i : ι, (Real.log (v i / S i i) + S i i / v i - 1) := by
    rw [show (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) by simp, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.diag_apply, ← Real.log_div (hv i).ne' hS.diag_pos.ne']
  rw [toReal_klDiv_multivariateGaussian m μ hS hDv,
    toReal_klDiv_multivariateGaussian_same_mean m hS hDS, hlog hv hDv, hlog hSd hDS,
    trace_inv_diagonal_mul hv S, htr_S, inner_inv_diagonal_sub hv μ m]; linarith [hcomb]

/-- **Vector-covariance (diagonal) Gaussian KL projection optimality**. -/
theorem prop_dkl_vector_le {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    (μ : EuclideanSpace ℝ ι) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    klDiv P (multivariateGaussian (klProjMean P) (Matrix.diagonal (klProjDiagVar P))) ≤
      klDiv P (multivariateGaussian μ (Matrix.diagonal v)) := by
  have hDS : (Matrix.diagonal (klProjDiagVar P)).PosDef :=
    Matrix.PosDef.diagonal fun _ ↦ hS.diag_pos
  refine (klDiv_gaussian_proj_aux hP hS hDS (Matrix.PosDef.diagonal hv)).1 ?_
  have hexcess := toReal_klDiv_diagonal_sub_diag (klProjMean P) μ hS hv
  rw [klProjDiagVar_def]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      log_div_add_div_sub_one_nonneg (hS.diag_pos (i := i)) (hv i),
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      div_nonneg (sq_nonneg (μ.ofLp i - (klProjMean P).ofLp i)) (hv i).le]

/-- **Vector-covariance (diagonal) Gaussian KL projection uniqueness** under finite KL. -/
theorem prop_dkl_vector_eq_iff {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    {μ : EuclideanSpace ℝ ι} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hfin : klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≠ ∞) :
    klDiv P (multivariateGaussian μ (Matrix.diagonal v)) =
      klDiv P (multivariateGaussian (klProjMean P) (Matrix.diagonal (klProjDiagVar P))) ↔
      μ = klProjMean P ∧ v = klProjDiagVar P := by
  refine ⟨fun heq ↦ ?_, fun ⟨hμ, hv_eq⟩ ↦ by rw [hμ, hv_eq]⟩
  have hDS : (Matrix.diagonal (klProjDiagVar P)).PosDef :=
    Matrix.PosDef.diagonal fun _ ↦ hS.diag_pos
  have hreal_eq := (klDiv_gaussian_proj_aux hP hS (Matrix.PosDef.diagonal hv) hDS).2 hfin heq
  have hexcess := toReal_klDiv_diagonal_sub_diag (klProjMean P) μ hS hv
  rw [klProjDiagVar_def] at hreal_eq
  have hnn1 : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ Real.log (v i / TauCeti.covMatrix P i i) + TauCeti.covMatrix P i i / v i - 1 :=
    fun i _ ↦ log_div_add_div_sub_one_nonneg hS.diag_pos (hv i)
  have hnn2 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (μ.ofLp i - (klProjMean P).ofLp i) ^ 2 / v i :=
    fun i _ ↦ div_nonneg (sq_nonneg _) (hv i).le
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hnn1)
    (Finset.sum_nonneg hnn2)).mp (by linarith)
  exact ⟨PiLp.ext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
      (((Finset.sum_eq_zero_iff_of_nonneg hnn2).mp h2) i (Finset.mem_univ i))).resolve_right
      (hv i).ne')), funext fun i ↦ (log_div_add_div_sub_one_eq_zero_iff hS.diag_pos (hv i)).mp
      (((Finset.sum_eq_zero_iff_of_nonneg hnn1).mp h1) i (Finset.mem_univ i))⟩

/-- **Exact isotropic scalar-Gaussian KL excess identity** on a nonempty finite index type. -/
theorem toReal_klDiv_scalar_sub_trace [Nonempty ι] (m μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {v : ℝ} (hv : 0 < v) :
    let v_sc : ℝ := (Fintype.card ι : ℝ)⁻¹ * S.trace
    (klDiv (multivariateGaussian m S) (multivariateGaussian μ (v • 1))).toReal -
      (klDiv (multivariateGaussian m S) (multivariateGaussian m (v_sc • 1))).toReal =
      2⁻¹ * ((Fintype.card ι : ℝ) * (Real.log (v / v_sc) + v_sc / v - 1) + ‖μ - m‖ ^ 2 / v) := by
  intro v_sc; have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hv_sc : 0 < v_sc := mul_pos (inv_pos.mpr hcard)
    (Finset.sum_pos (fun _ _ ↦ hS.diag_pos) Finset.univ_nonempty)
  have h1 := toReal_klDiv_diagonal_sub_diag m μ hS (fun _ : ι ↦ hv)
  have h2 := toReal_klDiv_diagonal_sub_diag m m hS (fun _ : ι ↦ hv_sc)
  rw [← smul_one_eq_diagonal v] at h1; rw [← smul_one_eq_diagonal v_sc] at h2
  have htr : ∑ i : ι, S i i = (Fintype.card ι : ℝ) * v_sc := by
    simp only [v_sc, Matrix.trace, Matrix.diag_apply]; field_simp [hcard.ne']
  have hc : ∀ i ∈ (Finset.univ : Finset ι),
      Real.log (v / S i i) - Real.log (v_sc / S i i) = Real.log (v / v_sc) := fun i _ ↦ by
    rw [Real.log_div hv.ne' hS.diag_pos.ne', Real.log_div hv_sc.ne' hS.diag_pos.ne',
      Real.log_div hv.ne' hv_sc.ne']; ring
  have hlogs : (∑ i : ι, Real.log (v / S i i)) - ∑ i : ι, Real.log (v_sc / S i i) =
      (Fintype.card ι : ℝ) * Real.log (v / v_sc) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hc]; simp
  have hdiff : ∑ i : ι, (Real.log (v / S i i) + S i i / v - 1) -
      ∑ i : ι, (Real.log (v_sc / S i i) + S i i / v_sc - 1) =
      (Fintype.card ι : ℝ) * (Real.log (v / v_sc) + v_sc / v - 1) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, htr,
      mul_div_cancel_right₀ _ hv_sc.ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith [hlogs, mul_div_assoc (Fintype.card ι : ℝ) v_sc v]
  have hnorm : ∑ i : ι, (μ.ofLp i - m.ofLp i) ^ 2 / v = ‖μ - m‖ ^ 2 / v := by
    rw [← Finset.sum_div, EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  linarith [h1, h2, hdiff, hnorm, show ∑ i : ι, (m.ofLp i - m.ofLp i) ^ 2 / v_sc = 0 by simp]

/-- **Scalar-covariance (isotropic) Gaussian KL projection optimality**. -/
theorem prop_dkl_scalar_le [Nonempty ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    (μ : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    klDiv P (multivariateGaussian (klProjMean P) (klProjScalarVar P • 1)) ≤
      klDiv P (multivariateGaussian μ (v • 1)) := by
  have hv_sc : 0 < klProjScalarVar P := scalar_var_pos_of_posDef hS
  refine (klDiv_gaussian_proj_aux hP hS (Matrix.PosDef.one.smul hv_sc)
    (Matrix.PosDef.one.smul hv)).1 ?_
  have hexcess := toReal_klDiv_scalar_sub_trace (klProjMean P) μ hS hv
  rw [← klProjScalarVar_eq_inv_card_mul_trace P] at hexcess
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    (log_div_add_div_sub_one_nonneg hv_sc hv), div_nonneg (sq_nonneg ‖μ - klProjMean P‖) hv.le]

/-- **Scalar-covariance (isotropic) Gaussian KL projection uniqueness** under finite KL. -/
theorem prop_dkl_scalar_eq_iff [Nonempty ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    {μ : EuclideanSpace ℝ ι} {v : ℝ} (hv : 0 < v)
    (hfin : klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≠ ∞) :
    klDiv P (multivariateGaussian μ (v • 1)) =
      klDiv P (multivariateGaussian (klProjMean P) (klProjScalarVar P • 1)) ↔
      μ = klProjMean P ∧ v = klProjScalarVar P := by
  refine ⟨fun heq ↦ ?_, fun ⟨hμ, hv_eq⟩ ↦ by rw [hμ, hv_eq]⟩
  have hv_sc : 0 < klProjScalarVar P := scalar_var_pos_of_posDef hS
  have hreal_eq := (klDiv_gaussian_proj_aux hP hS (Matrix.PosDef.one.smul hv)
    (Matrix.PosDef.one.smul hv_sc)).2 hfin heq
  have hexcess := toReal_klDiv_scalar_sub_trace (klProjMean P) μ hS hv
  rw [← klProjScalarVar_eq_inv_card_mul_trace P] at hexcess
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg hcard.le (log_div_add_div_sub_one_nonneg hv_sc hv))
    (div_nonneg (sq_nonneg ‖μ - klProjMean P‖) hv.le)).mp (by linarith)
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h2).resolve_right hv.ne'))),
    (log_div_add_div_sub_one_eq_zero_iff hv_sc hv).mp ((mul_eq_zero.mp h1).resolve_left hcard.ne')⟩

/-- **Covariance-model KL hierarchy**: minimum relative entropy increases monotonically from full
matrix to diagonal vector to isotropic scalar Gaussian models. -/
theorem klDiv_matrix_le_vector_le_scalar [Nonempty ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef) :
    klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≤
        klDiv P (multivariateGaussian (klProjMean P) (Matrix.diagonal (klProjDiagVar P))) ∧
      klDiv P (multivariateGaussian (klProjMean P) (Matrix.diagonal (klProjDiagVar P))) ≤
        klDiv P (multivariateGaussian (klProjMean P) (klProjScalarVar P • 1)) := by
  refine ⟨prop_dkl_matrix_le hP hS (klProjMean P)
      (Matrix.PosDef.diagonal fun _ ↦ hS.diag_pos), ?_⟩
  rw [smul_one_eq_diagonal]
  exact prop_dkl_vector_le hP hS (klProjMean P) (fun _ ↦ scalar_var_pos_of_posDef hS)

end KLProjectionOptimality

/-- Joint intended-domain instantiation on `InformationTheory.bivariateGaussianMixture`. -/
theorem bivariateGaussianMixture_klProjection_witness :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := bivariateGaussianMixture
    P ≪ volume ∧ (TauCeti.covMatrix P).PosDef ∧ klProjMean P = 0 ∧
      klProjDiagVar P 0 = 2 ∧ klProjDiagVar P 1 = 1 ∧ klProjScalarVar P = 3 / 2 ∧
      P ≠ multivariateGaussian (klProjMean P) (klProjCov P) ∧
      0 < klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ∧
      klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≠ ∞ ∧
      klDiv P (multivariateGaussian (klProjMean P) (Matrix.diagonal (klProjDiagVar P))) <
        klDiv P (multivariateGaussian (klProjMean P) (klProjScalarVar P • 1)) := by
  intro P; have hP2 : MemLp id 2 P := memLp_id_bivariateGaussianMixture
  have hac : P ≪ volume := fun s hs ↦ by
    have h1 := multivariateGaussian_absolutelyContinuous_volume
      (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (Matrix.PosDef.one (n := Fin 2)) hs
    have h2 := multivariateGaussian_absolutelyContinuous_volume
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (Matrix.PosDef.one (n := Fin 2)) hs
    rw [show P = bivariateGaussianMixture from rfl, bivariateGaussianMixture_def]; simp [h1, h2]
  have hS := posDef_covMatrix_of_absolutelyContinuous_volume hP2 hac
  have hmean : klProjMean P = 0 := by
    simpa only [klProjMean_def] using integral_id_bivariateGaussianMixture
  have hdiag : klProjDiagVar P 0 = 2 ∧ klProjDiagVar P 1 = 1 := by
    constructor <;> (rw [klProjDiagVar_apply, show P = bivariateGaussianMixture from rfl,
      covMatrix_bivariateGaussianMixture]; simp)
  have hsc : klProjScalarVar P = 3 / 2 := by
    rw [klProjScalarVar_def, Fin.sum_univ_two, hdiag.1, hdiag.2]; norm_num
  have hne : P ≠ multivariateGaussian (klProjMean P) (klProjCov P) := by
    rw [hmean, klProjCov_def, show P = bivariateGaussianMixture from rfl,
      covMatrix_bivariateGaussianMixture]; exact bivariateGaussianMixture_ne_multivariateGaussian
  have hfin : klDiv P (multivariateGaussian (klProjMean P) (klProjCov P)) ≠ ∞ :=
    ne_top_of_le_ne_top klDiv_bivariateGaussianMixture_ne_top
      (prop_dkl_matrix_le hP2 hS 0 Matrix.PosDef.one)
  refine ⟨hac, hS, hmean, hdiag.1, hdiag.2, hsc, hne,
    pos_iff_ne_zero.mpr (klDiv_eq_zero_iff.not.mpr hne), hfin,
    lt_of_le_of_ne (klDiv_matrix_le_vector_le_scalar hP2 hS).2 fun heq ↦ ?_⟩
  rw [smul_one_eq_diagonal] at heq
  have hv_sc : 0 < klProjScalarVar P := scalar_var_pos_of_posDef hS
  have h0 := congr_fun (((prop_dkl_vector_eq_iff hP2 hS (fun _ ↦ hv_sc) hfin).mp heq.symm).2) 0
  rw [hsc, hdiag.1] at h0; norm_num at h0

end Papers.arxiv_2104_14012
