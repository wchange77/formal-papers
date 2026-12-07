module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2603_27414.CoordSupport
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Core Carriers, Linear Estimators, and Algebraic Optimality for MultiPPI

Sample spaces, multi-budget constraints, `covDistSet`, linear MultiPPI (`multiPPIFun`) and baseline
specializations, unbiasedness (`IsUnbiased` ↔ `IsAlgUnbiased`), variance/MSE identities, and
closed-form optimal weights (`optWeights`), `allocMinVar`, and `optimalVariance` for
`arXiv:2603.27414v1`. Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2603_27414
open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Coordinate projections, embeddings, and principal submatrices -/
section CoordOps
variable {k : ℕ}
section
variable (I : Finset (Fin k))
/-- Coordinate projection restricting `x : EuclideanSpace ℝ (Fin k)` to `I : Finset (Fin k)`. -/
def coordProj (x : EuclideanSpace ℝ (Fin k)) : I → ℝ := fun i ↦ x.ofLp i.1
@[simp, grind =] theorem coordProj_apply (x : EuclideanSpace ℝ (Fin k)) (i : I) :
    coordProj I x i = x.ofLp i.1 := by rfl
@[fun_prop] theorem continuous_coordProj : Continuous (coordProj I) := by unfold coordProj; fun_prop
@[fun_prop] theorem measurable_coordProj : Measurable (coordProj I) :=
  (continuous_coordProj I).measurable
/-- Coordinate projection restricting a vector `x : Fin k → ℝ` to `I : Finset (Fin k)`. -/
def coordProjVec (x : Fin k → ℝ) : I → ℝ := fun i ↦ x i.1
@[simp, grind =] theorem coordProjVec_apply (x : Fin k → ℝ) (i : I) :
    coordProjVec I x i = x i.1 := by rfl
/-- Zero-padded coordinate embedding sending `w : I → ℝ` into `Fin k → ℝ`. -/
def coordEmbed (w : I → ℝ) : Fin k → ℝ := fun i ↦ if hi : i ∈ I then w ⟨i, hi⟩ else 0
@[simp] theorem coordProjVec_coordEmbed (w : I → ℝ) : coordProjVec I (coordEmbed I w) = w := by
  ext ⟨i, hi⟩; simp [coordEmbed, hi]
@[simp] theorem coordEmbed_sub (u v : I → ℝ) :
    coordEmbed I (u - v) = coordEmbed I u - coordEmbed I v := by
  ext i; by_cases hi : i ∈ I <;> simp [coordEmbed, hi]
@[simp] theorem coordEmbed_smul (c : ℝ) (w : I → ℝ) :
    coordEmbed I (c • w) = c • coordEmbed I w := by
  ext i; by_cases hi : i ∈ I <;> simp [coordEmbed, hi]
@[simp] theorem dotProduct_coordEmbed (x : Fin k → ℝ) (w : I → ℝ) :
    x ⬝ᵥ coordEmbed I w = coordProjVec I x ⬝ᵥ w := by
  simp only [dotProduct, coordEmbed, coordProjVec]
  rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi ↦ by simp [hi]), ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hi]
@[simp] theorem coordEmbed_dotProduct (w : I → ℝ) (x : Fin k → ℝ) :
    coordEmbed I w ⬝ᵥ x = w ⬝ᵥ coordProjVec I x := by
  rw [dotProduct_comm, dotProduct_coordEmbed, dotProduct_comm]
end
@[simp] theorem coordEmbed_apply_of_mem {I : Finset (Fin k)} (w : I → ℝ) {i : Fin k}
    (hi : i ∈ I) : coordEmbed I w i = w ⟨i, hi⟩ := by simp [coordEmbed, hi]
@[simp] theorem coordEmbed_apply_of_notMem {I : Finset (Fin k)} (w : I → ℝ) {i : Fin k}
    (hi : i ∉ I) : coordEmbed I w i = 0 := by simp [coordEmbed, hi]
section
variable (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k))
/-- Principal `I × I` submatrix of `S : Matrix (Fin k) (Fin k) ℝ`. -/
def principalSubmatrix : Matrix I I ℝ := S.submatrix Subtype.val Subtype.val
theorem principalSubmatrix_def :
    principalSubmatrix S I = S.submatrix Subtype.val Subtype.val := by rfl
@[simp] theorem principalSubmatrix_apply (i j : I) :
    principalSubmatrix S I i j = S i.1 j.1 := by rfl
theorem dotProduct_coordEmbed_mulVec (u v : I → ℝ) :
    coordEmbed I u ⬝ᵥ S *ᵥ coordEmbed I v = u ⬝ᵥ principalSubmatrix S I *ᵥ v := by
  rw [coordEmbed_dotProduct]; congr 1; ext ⟨i, _⟩; exact dotProduct_coordEmbed I (S i) v
/-- Zero-padded `k × k` restriction `P_I S P_Iᵀ` retaining entries in `I × I`. -/
def coordZeroPad : Matrix (Fin k) (Fin k) ℝ := .of fun i j ↦ if i ∈ I ∧ j ∈ I then S i j else 0
theorem coordZeroPad_def :
    coordZeroPad S I = Matrix.of fun i j ↦ if i ∈ I ∧ j ∈ I then S i j else 0 := by rfl
@[simp] theorem coordZeroPad_apply (i j : Fin k) :
    coordZeroPad S I i j = if i ∈ I ∧ j ∈ I then S i j else 0 := by rfl
/-- Zero-padded `k × k` embedding `P_Iᵀ S_I⁻¹ P_I` of the inverse principal submatrix. -/
noncomputable def submatrixInvPad : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
  if hi : i ∈ I then if hj : j ∈ I then (principalSubmatrix S I)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
theorem submatrixInvPad_def : submatrixInvPad S I = Matrix.of fun i j ↦
    if hi : i ∈ I then if hj : j ∈ I then (principalSubmatrix S I)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0 := by rfl
theorem submatrixInvPad_mulVec (y : Fin k → ℝ) :
    submatrixInvPad S I *ᵥ y = coordEmbed I ((principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y) := by
  ext i; by_cases hi : i ∈ I
  · simp only [mulVec, dotProduct, submatrixInvPad, of_apply, hi, ↓reduceDIte,
      coordEmbed_apply_of_mem, coordProjVec_apply]
    rw [← Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [hj], ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
  · simp [mulVec, dotProduct, submatrixInvPad, hi]
@[simp] theorem dotProduct_submatrixInvPad_mulVec (x y : Fin k → ℝ) :
    x ⬝ᵥ submatrixInvPad S I *ᵥ y =
      coordProjVec I x ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y := by
  rw [submatrixInvPad_mulVec, dotProduct_coordEmbed]
end
variable {S : Matrix (Fin k) (Fin k) ℝ}
theorem posSemidef_principalSubmatrix (hS : S.PosSemidef) (I : Finset (Fin k)) :
    (principalSubmatrix S I).PosSemidef := hS.submatrix Subtype.val
theorem posDef_principalSubmatrix (hS : S.PosDef) (I : Finset (Fin k)) :
    (principalSubmatrix S I).PosDef := hS.submatrix Subtype.val_injective
theorem posDef_principalSubmatrix_inv (hS : S.PosDef) (I : Finset (Fin k)) :
    (principalSubmatrix S I)⁻¹.PosDef := posDef_inv_of_posDef (posDef_principalSubmatrix hS I)
/-- `coordZeroPad S I` is positive semidefinite whenever `S` is positive semidefinite. -/
theorem posSemidef_coordZeroPad (hS : S.PosSemidef) (I : Finset (Fin k)) :
    (coordZeroPad S I).PosSemidef := by
  convert hS.conjTranspose_mul_mul_same (diagonal fun i : Fin k ↦ if i ∈ I then (1 : ℝ) else 0)
  ext i j; by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj]
@[simp] theorem hermitianPseudoInverse_coordZeroPad_eq (hS : S.PosDef) (I : Finset (Fin k)) :
    (coordZeroPad S I).hermitianPseudoInverse = submatrixInvPad S I :=
  hermitianPseudoInverse_coordRestrict_eq hS I
theorem isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad (hS : S.PosDef)
    (I : Finset (Fin k)) : IsCoordSupportedPosDef I (coordZeroPad S I).hermitianPseudoInverse :=
  isCoordSupportedPosDef_hermitianPseudoInverse_coordRestrict hS I
end CoordOps

/-! ### 2. Covariance distribution class and linear mean functional -/
section CovDistSet
variable {k : ℕ}
scoped instance instIsProbabilityMeasureMapCoordProj (P : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure P] (I : Finset (Fin k)) : IsProbabilityMeasure (P.map (coordProj I)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_coordProj I).aemeasurable).mpr inferInstance
/-- Class `𝒫_S` of Borel probability laws on `ℝ^k` with finite `L²` moment and covariance `S`. -/
def covDistSet (S : Matrix (Fin k) (Fin k) ℝ) : Set (Measure (EuclideanSpace ℝ (Fin k))) :=
  {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧ TauCeti.covMatrix P = S}
@[grind =] theorem mem_covDistSet_iff {S : Matrix (Fin k) (Fin k) ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} :
    P ∈ covDistSet S ↔ IsProbabilityMeasure P ∧ MemLp id 2 P ∧ TauCeti.covMatrix P = S := Iff.rfl
theorem multivariateGaussian_mem_covDistSet (μ : EuclideanSpace ℝ (Fin k))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) :
    multivariateGaussian μ S ∈ covDistSet S :=
  ⟨inferInstance, IsGaussian.memLp_two_id, TauCeti.Probability.covMatrix_multivariateGaussian μ hS⟩
/-- Population mean vector `(∫ x, x ∂P).ofLp : Fin k → ℝ` of a measure on `ℝ^k`. -/
noncomputable def meanVec (P : Measure (EuclideanSpace ℝ (Fin k))) : Fin k → ℝ := (∫ x, x ∂P).ofLp
theorem meanVec_def (P : Measure (EuclideanSpace ℝ (Fin k))) :
    meanVec P = (∫ x, x ∂P).ofLp := by rfl
theorem meanVec_apply {P : Measure (EuclideanSpace ℝ (Fin k))} (hP : Integrable id P)
    (i : Fin k) : meanVec P i = ∫ x, x.ofLp i ∂P :=
  eval_integral_piLp (q := 2) (fun j ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hP) i
@[simp] theorem meanVec_multivariateGaussian (μ : EuclideanSpace ℝ (Fin k))
    (S : Matrix (Fin k) (Fin k) ℝ) :
    meanVec (multivariateGaussian μ S) = μ.ofLp := by simp [meanVec]
@[simp] theorem meanVec_dirac (x : EuclideanSpace ℝ (Fin k)) :
    meanVec (Measure.dirac x) = x.ofLp := by simp [meanVec]
/-- Linear target functional `θ*(P) = a ⬝ᵥ meanVec P` of the population mean. -/
noncomputable def targetParam (a : Fin k → ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) : ℝ :=
  a ⬝ᵥ meanVec P
theorem targetParam_def (a : Fin k → ℝ) (P : Measure (EuclideanSpace ℝ (Fin k))) :
    targetParam a P = a ⬝ᵥ meanVec P := by rfl
@[simp] theorem targetParam_multivariateGaussian (a : Fin k → ℝ) (μ : EuclideanSpace ℝ (Fin k))
    (S : Matrix (Fin k) (Fin k) ℝ) :
    targetParam a (multivariateGaussian μ S) = a ⬝ᵥ μ.ofLp := by simp [targetParam]
@[simp] theorem targetParam_dirac (a : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    targetParam a (Measure.dirac x) = a ⬝ᵥ x.ofLp := by simp [targetParam]
private lemma inner_toLp_eq_dot (u : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    ⟪WithLp.toLp 2 u, x⟫ = u ⬝ᵥ x.ofLp := by
  simpa [PiLp.inner_apply, dotProduct] using Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma inner_toLp_coordEmbed (I : Finset (Fin k)) (w : I → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ⟪WithLp.toLp 2 (coordEmbed I w), x⟫ = w ⬝ᵥ coordProj I x := by
  rw [inner_toLp_eq_dot, coordEmbed_dotProduct]; rfl
variable {P : Measure (EuclideanSpace ℝ (Fin k))}
theorem memLp_dotProduct_map_coordProj (hP2 : MemLp id 2 P) (I : Finset (Fin k)) (w : I → ℝ) :
    MemLp (fun y : I → ℝ ↦ w ⬝ᵥ y) 2 (P.map (coordProj I)) := by
  rw [memLp_map_measure_iff (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    (measurable_coordProj I).aemeasurable]
  exact (show ((fun y : I → ℝ ↦ w ⬝ᵥ y) ∘ coordProj I) =
      innerSL ℝ (WithLp.toLp 2 (coordEmbed I w)) ∘ id by
    ext x; simp [inner_toLp_coordEmbed]).symm ▸ hP2.continuousLinearMap_comp _
theorem integral_dotProduct_map_coordProj (hP : Integrable id P) (I : Finset (Fin k)) (w : I → ℝ) :
    ∫ y, w ⬝ᵥ y ∂P.map (coordProj I) = coordEmbed I w ⬝ᵥ meanVec P := by
  rw [integral_map (measurable_coordProj I).aemeasurable
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable,
    show (fun x ↦ w ⬝ᵥ coordProj I x) = fun x ↦ innerSL ℝ (WithLp.toLp 2 (coordEmbed I w)) x by
      ext x; simp [inner_toLp_coordEmbed],
    (innerSL ℝ (WithLp.toLp 2 (coordEmbed I w))).integral_comp_id_comm hP]
  exact inner_toLp_eq_dot (coordEmbed I w) (∫ x, x ∂P)
theorem variance_dotProduct_map_coordProj [IsFiniteMeasure P] (hP2 : MemLp id 2 P)
    (I : Finset (Fin k)) (w : I → ℝ) : Var[fun y : I → ℝ ↦ w ⬝ᵥ y; P.map (coordProj I)] =
      w ⬝ᵥ principalSubmatrix (TauCeti.covMatrix P) I *ᵥ w := by
  rw [variance_map (Continuous.measurable (by fun_prop)).aemeasurable
    (measurable_coordProj I).aemeasurable,
    show ((fun y : I → ℝ ↦ w ⬝ᵥ y) ∘ coordProj I) = fun x ↦ ⟪WithLp.toLp 2 (coordEmbed I w), x⟫ by
      ext x; exact (inner_toLp_coordEmbed I w x).symm,
    ← covarianceBilin_self hP2 _, TauCeti.covarianceBilin_eq_covMatrix P hP2 _ _,
    inner_toLp_eq_dot, toLpLin_apply, dotProduct_coordEmbed_mulVec]
end CovDistSet

/-! ### 3. Budget constraints, support coverage, and feasible sets -/
section BudgetConstraints
variable {k m : ℕ}
/-- Multi-inequality integer budget constraint `∑ I ∈ ℐ, n_I c_I^{(ℓ)} ≤ B^{(ℓ)}` for all `ℓ`. -/
def SatisfiesBudget (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (n : Finset (Fin k) → ℕ) : Prop := ∀ ℓ : Fin m, ∑ I ∈ ℐ, (n I : ℝ) * c I ℓ ≤ B ℓ
/-- Continuous budget constraint `(∀ I ∈ ℐ, 0 ≤ ν I) ∧ ∀ ℓ, ∑ I ∈ ℐ, ν I * c I ℓ ≤ B ℓ`. -/
def SatisfiesContBudget (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ)
    (B : Fin m → ℝ) (ν : Finset (Fin k) → ℝ) : Prop :=
  (∀ I ∈ ℐ, 0 ≤ ν I) ∧ ∀ ℓ : Fin m, ∑ I ∈ ℐ, ν I * c I ℓ ≤ B ℓ
/-- Canonical continuous feasible polytope supported on `ℐ` (`ν I = 0` for `I ∉ ℐ`). -/
def contFeasibleSet (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → Fin m → ℝ)
    (B : Fin m → ℝ) : Set (Finset (Fin k) → ℝ) :=
  {ν | SatisfiesContBudget ℐ c B ν ∧ ∀ I ∉ ℐ, ν I = 0}
/-- Single-inequality integer budget constraint `∑ I ∈ ℐ, n_I c_I ≤ B`. -/
def SatisfiesSingleBudget (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ) (B : ℝ)
    (n : Finset (Fin k) → ℕ) : Prop := ∑ I ∈ ℐ, (n I : ℝ) * c I ≤ B
/-- Support-coverage predicate `supp(a) ⊆ ⋃ {I ∈ ℐ : 0 < n I}` for integer allocations. -/
def CoversSupport (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ) : Prop :=
  ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, 0 < n I ∧ i ∈ I
/-- Support-coverage predicate `supp(a) ⊆ ⋃ {I ∈ ℐ : 0 < ν I}` for real allocations. -/
def CoversSupportReal (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ) (ν : Finset (Fin k) → ℝ) :
    Prop := ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, 0 < ν I ∧ i ∈ I
section
variable {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ}
  {a : Fin k → ℝ}
@[grind =] theorem satisfiesBudget_iff {n : Finset (Fin k) → ℕ} :
    SatisfiesBudget ℐ c B n ↔ ∀ ℓ : Fin m, ∑ I ∈ ℐ, (n I : ℝ) * c I ℓ ≤ B ℓ := Iff.rfl
@[grind =] theorem satisfiesContBudget_iff {ν : Finset (Fin k) → ℝ} :
    SatisfiesContBudget ℐ c B ν ↔
      (∀ I ∈ ℐ, 0 ≤ ν I) ∧ ∀ ℓ : Fin m, ∑ I ∈ ℐ, ν I * c I ℓ ≤ B ℓ := Iff.rfl
@[grind =] theorem mem_contFeasibleSet_iff {ν : Finset (Fin k) → ℝ} :
    ν ∈ contFeasibleSet ℐ c B ↔ SatisfiesContBudget ℐ c B ν ∧ ∀ I ∉ ℐ, ν I = 0 := Iff.rfl
@[grind =] theorem satisfiesSingleBudget_iff {c₁ : Finset (Fin k) → ℝ} {B₁ : ℝ}
    {n : Finset (Fin k) → ℕ} :
    SatisfiesSingleBudget ℐ c₁ B₁ n ↔ ∑ I ∈ ℐ, (n I : ℝ) * c₁ I ≤ B₁ := Iff.rfl
@[grind =] theorem coversSupport_iff {n : Finset (Fin k) → ℕ} :
    CoversSupport ℐ a n ↔ ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, 0 < n I ∧ i ∈ I := Iff.rfl
@[grind =] theorem coversSupportReal_iff {ν : Finset (Fin k) → ℝ} :
    CoversSupportReal ℐ a ν ↔ ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, 0 < ν I ∧ i ∈ I := Iff.rfl
end
theorem satisfiesContBudget_natCast_iff (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) (n : Finset (Fin k) → ℕ) :
    SatisfiesContBudget ℐ c B (fun I ↦ (n I : ℝ)) ↔ SatisfiesBudget ℐ c B n :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun I _ ↦ Nat.cast_nonneg (n I), h⟩⟩
theorem satisfiesSingleBudget_iff_satisfiesBudget (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → ℝ) (B : ℝ) (n : Finset (Fin k) → ℕ) :
    SatisfiesSingleBudget ℐ c B n ↔ SatisfiesBudget ℐ (fun I _ ↦ c I) (fun _ : Fin 1 ↦ B) n :=
  ⟨fun h _ ↦ h, fun h ↦ h 0⟩
theorem coversSupportReal_natCast_iff (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ)
    (n : Finset (Fin k) → ℕ) :
    CoversSupportReal ℐ a (fun I ↦ (n I : ℝ)) ↔ CoversSupport ℐ a n := by
  simp [coversSupportReal_iff, coversSupport_iff]
private lemma coord_le_budget_div {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ, 0 ≤ c I ℓ) {B : Fin m → ℝ} {ν : Finset (Fin k) → ℝ}
    (hν : SatisfiesContBudget ℐ c B ν) {I : Finset (Fin k)} (hI : I ∈ ℐ) {ℓ : Fin m}
    (hℓ : 0 < c I ℓ) : ν I ≤ B ℓ / c I ℓ :=
  (le_div_iff₀ hℓ).mpr <| (Finset.single_le_sum
    (fun J hJ ↦ mul_nonneg (hν.1 J hJ) (hc_nonneg J hJ ℓ)) hI).trans (hν.2 ℓ)
/-- Under nonnegative costs with at least one positive cost coordinate per subset in `ℐ`,
`contFeasibleSet ℐ c B` is compact. -/
theorem isCompact_contFeasibleSet (ℐ : Finset (Finset (Fin k))) {c : Finset (Fin k) → Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ) (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (B : Fin m → ℝ) : IsCompact (contFeasibleSet ℐ c B) := by
  classical
  have hcl : IsClosed (contFeasibleSet ℐ c B) := by
    rw [show contFeasibleSet ℐ c B =
        ((⋂ I ∈ ℐ, {ν : Finset (Fin k) → ℝ | 0 ≤ ν I}) ∩
         (⋂ ℓ : Fin m, {ν : Finset (Fin k) → ℝ | ∑ I ∈ ℐ, ν I * c I ℓ ≤ B ℓ})) ∩
         (⋂ I, ⋂ (_ : I ∉ ℐ), {ν : Finset (Fin k) → ℝ | ν I = 0}) by
           ext; simp [mem_contFeasibleSet_iff, satisfiesContBudget_iff]]
    exact ((isClosed_biInter fun I _ ↦ isClosed_le continuous_const (continuous_apply I)).inter
      (isClosed_iInter fun ℓ ↦ isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun I ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply I) continuous_const)
  let ub : Finset (Fin k) → ℝ := fun I ↦
    if hI : I ∈ ℐ then max 0 (B (hc_pos I hI).choose / c I (hc_pos I hI).choose) else 0
  refine (isCompact_univ_pi fun I ↦ isCompact_Icc (a := (0 : ℝ)) (b := ub I)).of_isClosed_subset
    hcl fun ν hν I _ ↦ ?_
  by_cases hI : I ∈ ℐ
  · exact ⟨hν.1.1 I hI, by simpa only [ub, hI, ↓reduceDIte] using
      (coord_le_budget_div hc_nonneg hν.1 hI (hc_pos I hI).choose_spec).trans (le_max_right 0 _)⟩
  · simp [ub, hI, hν.2 I hI]
end BudgetConstraints

/-! ### 4. Sample space, budget-satisfying estimators, MultiPPI, and baselines -/
section Estimators
variable {k m : ℕ}
section
variable (ℐ : Finset (Finset (Fin k))) (n : Finset (Fin k) → ℕ)
/-- Canonical product sample space storing `n I` subvector observations in `I → ℝ` for `I ∈ ℐ`. -/
abbrev SampleSpace : Type := ∀ I : ℐ, Fin (n I.1) → (I.1 → ℝ)
/-- Joint product law on `SampleSpace ℐ n` of independent draws from `P.map (coordProj I)`. -/
noncomputable def sampleMeasure (P : Measure (EuclideanSpace ℝ (Fin k))) :
    Measure (SampleSpace ℐ n) :=
  Measure.pi fun I : ℐ ↦ Measure.pi fun _ : Fin (n I.1) ↦ P.map (coordProj I.1)
theorem sampleMeasure_def (P : Measure (EuclideanSpace ℝ (Fin k))) : sampleMeasure ℐ n P =
    Measure.pi fun I : ℐ ↦ Measure.pi fun _ : Fin (n I.1) ↦ P.map (coordProj I.1) := by rfl
scoped instance instIsProbabilityMeasureSampleMeasure (P : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (sampleMeasure ℐ n P) := by
  unfold sampleMeasure; infer_instance
/-- A measurable scalar estimator `Θ^{(n)}` on `SampleSpace ℐ n`. -/
@[ext] structure AllocEstimator where
  /-- Underlying estimator function on `SampleSpace ℐ n`. -/
  est : SampleSpace ℐ n → ℝ
  /-- Borel measurability of `est`. -/
  measurable_est : Measurable est
/-- Linear MultiPPI estimator `θ̂(n, λ)`. -/
noncomputable def multiPPIFun (lam : ∀ I : Finset (Fin k), I → ℝ) (z : SampleSpace ℐ n) : ℝ :=
  ∑ I : ℐ, if 0 < n I.1 then (n I.1 : ℝ)⁻¹ * ∑ j : Fin (n I.1), lam I.1 ⬝ᵥ z I j else 0
theorem multiPPIFun_def (lam : ∀ I : Finset (Fin k), I → ℝ) (z : SampleSpace ℐ n) :
    multiPPIFun ℐ n lam z = ∑ I : ℐ,
      if 0 < n I.1 then (n I.1 : ℝ)⁻¹ * ∑ j : Fin (n I.1), lam I.1 ⬝ᵥ z I j else 0 := by rfl
private lemma multiPPIFun_eq_sum (lam : ∀ I : Finset (Fin k), I → ℝ) : multiPPIFun ℐ n lam =
    fun z ↦ ∑ I : ℐ, (n I.1 : ℝ)⁻¹ * ∑ j : Fin (n I.1), lam I.1 ⬝ᵥ z I j := by
  ext z; refine Finset.sum_congr rfl fun I _ ↦ ?_
  exact if hn : 0 < n I.1 then by simp [hn] else by simp [Nat.eq_zero_of_not_pos hn]
@[fun_prop] theorem measurable_multiPPIFun (lam : ∀ I : Finset (Fin k), I → ℝ) :
    Measurable (multiPPIFun ℐ n lam) :=
  Continuous.measurable (multiPPIFun_eq_sum ℐ n lam ▸ by fun_prop)
/-- `multiPPIFun` packaged as a measurable `AllocEstimator`. -/
noncomputable def multiPPIAllocEst (lam : ∀ I : Finset (Fin k), I → ℝ) : AllocEstimator ℐ n where
  est := multiPPIFun ℐ n lam
  measurable_est := measurable_multiPPIFun ℐ n lam
@[simp] theorem multiPPIAllocEst_est (lam : ∀ I : Finset (Fin k), I → ℝ) :
    (multiPPIAllocEst ℐ n lam).est = multiPPIFun ℐ n lam := by rfl
end
/-- A budget-satisfying measurable estimator `Θ_B`. -/
structure BudgetEstimator (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) where
  /-- Integer query allocation across subsets. -/
  n : Finset (Fin k) → ℕ
  /-- Satisfaction of all `m` budget constraints. -/
  satisfies_budget : SatisfiesBudget ℐ c B n
  /-- Measurable estimator evaluated on `SampleSpace ℐ n`. -/
  estimator : AllocEstimator ℐ n
/-- Extended-real mean-squared error `∫⁻ z, ENNReal.ofReal ((T z - targetParam a P) ^ 2)`. -/
noncomputable def estimatorMSE (a : Fin k → ℝ) (P : Measure (EuclideanSpace ℝ (Fin k)))
    {ℐ : Finset (Finset (Fin k))} (n : Finset (Fin k) → ℕ) (T : SampleSpace ℐ n → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((T z - targetParam a P) ^ 2) ∂sampleMeasure ℐ n P
theorem estimatorMSE_def (a : Fin k → ℝ) (P : Measure (EuclideanSpace ℝ (Fin k)))
    {ℐ : Finset (Finset (Fin k))} (n : Finset (Fin k) → ℕ) (T : SampleSpace ℐ n → ℝ) :
    estimatorMSE a P n T =
      ∫⁻ z, ENNReal.ofReal ((T z - targetParam a P) ^ 2) ∂sampleMeasure ℐ n P := by rfl
/-- Single-subset specialization of `multiPPIFun` recovering the single-subset sample average. -/
theorem multiPPIFun_single_subset {ℐ : Finset (Finset (Fin k))} {I₀ : Finset (Fin k)}
    (hI₀ : I₀ ∈ ℐ) {n : Finset (Fin k) → ℕ} (hn₀ : 0 < n I₀)
    {lam : ∀ I : Finset (Fin k), I → ℝ} (hlam : ∀ I ∈ ℐ, I ≠ I₀ → lam I = 0)
    (z : SampleSpace ℐ n) :
    multiPPIFun ℐ n lam z = (n I₀ : ℝ)⁻¹ * ∑ j : Fin (n I₀), lam I₀ ⬝ᵥ z ⟨I₀, hI₀⟩ j := by
  rw [multiPPIFun_def, Finset.sum_eq_single ⟨I₀, hI₀⟩
    (fun ⟨I, hI⟩ _ hne ↦ by simp [hlam I hI fun h ↦ hne (Subtype.ext h)])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [hn₀]
private lemma sum_pair_sub {α : Type*} [DecidableEq α] {A B : α} (hAB : A ≠ B)
    (f : ({A, B} : Finset α) → ℝ) :
    ∑ x : ({A, B} : Finset α), f x = f ⟨A, by simp⟩ + f ⟨B, by simp⟩ := by
  rw [show (Finset.univ : Finset ({A, B} : Finset α)) = {⟨A, by simp⟩, ⟨B, by simp⟩} by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, true_iff] at hx ⊢; exact hx, Finset.sum_pair (by simp [hAB])]
private lemma dot_singleton_finset {α : Type*} (a : α) (u v : ({a} : Finset α) → ℝ) :
    u ⬝ᵥ v = u ⟨a, by simp⟩ * v ⟨a, by simp⟩ := by
  rw [dotProduct, Finset.sum_eq_single ⟨a, by simp⟩
    (fun x _ hx ↦ (hx <| Subtype.ext <| Finset.mem_singleton.mp x.2).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
/-- Classical single-coordinate sample mean specialization `θ̂_classic` (`background.tex`). -/
theorem multiPPIFun_classic {ℐ : Finset (Finset (Fin k))} {i₀ : Fin k}
    (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℐ) {n : Finset (Fin k) → ℕ} (hn₀ : 0 < n {i₀})
    (z : SampleSpace ℐ n) : multiPPIFun ℐ n (fun I ↦ if I = {i₀} then 1 else 0) z =
      (n {i₀} : ℝ)⁻¹ * ∑ j : Fin (n {i₀}), z ⟨{i₀}, hi₀⟩ j ⟨i₀, by simp⟩ := by
  rw [multiPPIFun_single_subset hi₀ hn₀ fun _ _ hne ↦ by simp [hne]]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [dot_singleton_finset]; simp)
/-- Scalar PPI++ specialization. -/
theorem multiPPIFun_ppiPlus {n : Finset (Fin 2) → ℕ} (h_lab : 0 < n Finset.univ)
    (h_unlab : 0 < n {1}) (γ : ℝ)
    (z : SampleSpace ({Finset.univ, {1}} : Finset (Finset (Fin 2))) n) :
    let lam : ∀ I : Finset (Fin 2), I → ℝ := fun I ↦
      if I = Finset.univ then fun i ↦ if i.1 = 0 then 1 else -γ
      else if I = {1} then fun _ ↦ γ else 0
    multiPPIFun ({Finset.univ, {1}} : Finset (Finset (Fin 2))) n lam z =
      (n Finset.univ : ℝ)⁻¹ * (∑ j : Fin (n Finset.univ),
        (z ⟨Finset.univ, by simp⟩ j ⟨0, by simp⟩ - γ * z ⟨Finset.univ, by simp⟩ j ⟨1, by simp⟩)) +
      (n {1} : ℝ)⁻¹ * (∑ j : Fin (n {1}), γ * z ⟨{1}, by simp⟩ j ⟨1, by simp⟩) := by
  intro lam; have hne : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
  rw [multiPPIFun_def, sum_pair_sub hne]; simp only [h_lab, h_unlab, ↓reduceIte]
  refine congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
    (congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [dot_singleton_finset]; simp [lam, hne.symm]))
  rw [dotProduct, show (Finset.univ : Finset (Finset.univ : Finset (Fin 2))) =
    {⟨0, by simp⟩, ⟨1, by simp⟩} by decide, Finset.sum_pair (by decide)]
  simp only [lam, ↓reduceIte, one_ne_zero, one_mul, neg_mul]; ring
/-- Vector PPI++ specialization. -/
theorem multiPPIFun_ppiVector {n : Finset (Fin (k + 1)) → ℕ} (h_lab : 0 < n Finset.univ)
    (h_unlab : 0 < n (Finset.univ.erase 0)) (γ : Fin k → ℝ)
    (z : SampleSpace ({Finset.univ, Finset.univ.erase 0} : Finset (Finset (Fin (k + 1)))) n) :
    let lam : ∀ I : Finset (Fin (k + 1)), I → ℝ := fun I ↦
      if I = Finset.univ then fun i ↦ if h0 : i.1 = 0 then 1 else -γ (Fin.pred i.1 h0)
      else if I = Finset.univ.erase 0 then fun i ↦ if h0 : i.1 = 0 then 0 else γ (Fin.pred i.1 h0)
      else 0
    multiPPIFun ({Finset.univ, Finset.univ.erase 0} : Finset (Finset (Fin (k + 1)))) n lam z =
      (n Finset.univ : ℝ)⁻¹ * (∑ j : Fin (n Finset.univ), (z ⟨Finset.univ, by simp⟩ j ⟨0, by simp⟩ -
        ∑ r : Fin k, γ r * z ⟨Finset.univ, by simp⟩ j ⟨r.succ, by simp⟩)) +
      (n (Finset.univ.erase 0) : ℝ)⁻¹ * (∑ j : Fin (n (Finset.univ.erase 0)), ∑ r : Fin k,
        γ r * z ⟨Finset.univ.erase 0, by simp⟩ j
          ⟨r.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero r, Finset.mem_univ _⟩⟩) := by
  intro lam; have hne : (Finset.univ : Finset (Fin (k + 1))) ≠ Finset.univ.erase 0 := fun h ↦
    (Finset.mem_erase.mp (h ▸ Finset.mem_univ (0 : Fin (k + 1)))).1 rfl
  rw [multiPPIFun_def, sum_pair_sub hne]; simp only [h_lab, h_unlab, ↓reduceIte]
  refine congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
    (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
  · let eU : Fin (k + 1) ≃ (Finset.univ : Finset (Fin (k + 1))) :=
      ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [dotProduct, ← Equiv.sum_comp eU, Fin.sum_univ_succ]
    simp only [eU, Equiv.coe_fn_mk, lam, ↓reduceIte, ↓reduceDIte, Fin.succ_ne_zero,
      Fin.pred_succ, one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  · let eP : Fin k ≃ (Finset.univ.erase (0 : Fin (k + 1)) : Finset (Fin (k + 1))) :=
      ⟨fun r ↦ ⟨r.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero r, Finset.mem_univ _⟩⟩,
       fun i ↦ Fin.pred i.1 (Finset.ne_of_mem_erase i.2), fun r ↦ Fin.pred_succ r,
       fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.succ_pred i (Finset.ne_of_mem_erase hi))⟩
    rw [dotProduct, ← Equiv.sum_comp eP]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [eP, lam, hne.symm, Fin.succ_ne_zero]
/-- Cascaded PPI++ specialization. -/
theorem multiPPIFun_ppiCascade {n : Finset (Fin 3) → ℕ} (h12 : 0 < n {0, 1})
    (h23 : 0 < n {1, 2}) (h3 : 0 < n {2}) (γ γ' : ℝ)
    (z : SampleSpace ({{0, 1}, {1, 2}, {2}} : Finset (Finset (Fin 3))) n) :
    let ℐ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {2}}
    let lam : ∀ I : Finset (Fin 3), I → ℝ := fun I ↦
      if I = {0, 1} then fun i ↦ if i.1 = 0 then 1 else -γ
      else if I = {1, 2} then fun i ↦ if i.1 = 1 then γ else -γ'
      else if I = {2} then fun _ ↦ γ' else 0
    multiPPIFun ℐ n lam z =
      (n {0, 1} : ℝ)⁻¹ * (∑ j : Fin (n {0, 1}),
        (z ⟨{0, 1}, by simp⟩ j ⟨0, by simp⟩ - γ * z ⟨{0, 1}, by simp⟩ j ⟨1, by simp⟩)) +
      (n {1, 2} : ℝ)⁻¹ * (∑ j : Fin (n {1, 2}),
        (γ * z ⟨{1, 2}, by simp⟩ j ⟨1, by simp⟩ - γ' * z ⟨{1, 2}, by simp⟩ j ⟨2, by simp⟩)) +
      (n {2} : ℝ)⁻¹ * (∑ j : Fin (n {2}), γ' * z ⟨{2}, by simp⟩ j ⟨2, by simp⟩) := by
  intro ℐ lam; rw [multiPPIFun_def, show (Finset.univ : Finset ℐ) =
      {⟨{0, 1}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{2}, by decide⟩} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), ← add_assoc]
  simp only [h12, h23, h3, ↓reduceIte]
  refine congrArg₂ _ (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_)
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [dotProduct, sum_pair_sub (by decide)]
      simp only [lam, ↓reduceIte, one_ne_zero, one_mul, neg_mul]; ring
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [dotProduct, sum_pair_sub (by decide)]
      simp only [lam, (by decide : ({1, 2} : Finset (Fin 3)) ≠ {0, 1}),
        (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte, neg_mul]; ring
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [dot_singleton_finset]; simp [lam, (by decide : ({2} : Finset (Fin 3)) ≠ {0, 1}),
        (by decide : ({2} : Finset (Fin 3)) ≠ {1, 2})]
end Estimators

/-! ### 5. Unbiasedness, variance/MSE formula, and closed-form MultiAllocate optimality -/
section Optimality
variable {k m : ℕ}
private lemma measurePreserving_sample_eval {ℐ : Finset (Finset (Fin k))} {n : Finset (Fin k) → ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure P] (I : ℐ) (j : Fin (n I.1)) :
    MeasurePreserving (fun z : SampleSpace ℐ n ↦ z I j)
      (sampleMeasure ℐ n P) (P.map (coordProj I.1)) :=
  (measurePreserving_eval (fun _ : Fin (n I.1) ↦ P.map (coordProj I.1)) j).comp
    (measurePreserving_eval
      (fun I' : ℐ ↦ Measure.pi fun _ : Fin (n I'.1) ↦ P.map (coordProj I'.1)) I)
private lemma filter_pos_natCast (ℐ : Finset (Finset (Fin k))) (n : Finset (Fin k) → ℕ) :
    ℐ.filter (fun I ↦ (0 : ℝ) < (n I : ℝ)) = ℐ.filter (fun I ↦ 0 < n I) := by ext; simp
private lemma variance_avg_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (r : ℕ) {f : α → ℝ} (hf : MemLp f 2 μ) :
    Var[fun z : Fin r → α ↦ (r : ℝ)⁻¹ * ∑ j : Fin r, f (z j); Measure.pi fun _ ↦ μ] =
      (r : ℝ)⁻¹ * Var[f; μ] := by
  rw [variance_const_mul (r : ℝ)⁻¹ (fun z : Fin r → α ↦ ∑ j : Fin r, f (z j)),
    show (fun z : Fin r → α ↦ ∑ j : Fin r, f (z j)) = ∑ j : Fin r, fun z : Fin r → α ↦ f (z j)
      by ext; simp,
    variance_sum_pi fun _ ↦ hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [sq, mul_assoc, ← mul_assoc (r : ℝ)⁻¹ (r : ℝ),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr), one_mul]
section
variable (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ)
  (lam : ∀ I : Finset (Fin k), I → ℝ)
/-- Distributional unbiasedness condition `\mathbf{U}` across finite-second-moment laws. -/
def IsUnbiased : Prop :=
  ∀ P : Measure (EuclideanSpace ℝ (Fin k)), IsProbabilityMeasure P → MemLp id 2 P →
    ∫ z, multiPPIFun ℐ n lam z ∂sampleMeasure ℐ n P = targetParam a P
theorem isUnbiased_def : IsUnbiased ℐ a n lam ↔
    ∀ P : Measure (EuclideanSpace ℝ (Fin k)), IsProbabilityMeasure P → MemLp id 2 P →
      ∫ z, multiPPIFun ℐ n lam z ∂sampleMeasure ℐ n P = targetParam a P := Iff.rfl
/-- Algebraic unbiasedness condition `∑_{I ∈ ℐ : 0 < n I} coordEmbed I (lam I) = a`. -/
def IsAlgUnbiased : Prop := ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), coordEmbed I (lam I) = a
theorem isAlgUnbiased_def :
    IsAlgUnbiased ℐ a n lam ↔ ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), coordEmbed I (lam I) = a := Iff.rfl
/-- `multiPPIFun ℐ n lam` belongs to `L²(sampleMeasure ℐ n P)` when `MemLp id 2 P`. -/
theorem memLp_multiPPIFun {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) : MemLp (multiPPIFun ℐ n lam) 2 (sampleMeasure ℐ n P) :=
  multiPPIFun_eq_sum ℐ n lam ▸ memLp_finsetSum Finset.univ fun I _ ↦
    (memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_dotProduct_map_coordProj hP2 I.1 (lam I.1)).comp_measurePreserving
        (measurePreserving_sample_eval P I j)).const_mul _
/-- Exact expectation formula for `multiPPIFun ℐ n lam` under finite-second-moment `P`. -/
theorem integral_multiPPIFun (P : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) : ∫ z, multiPPIFun ℐ n lam z ∂sampleMeasure ℐ n P =
      (∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), coordEmbed I (lam I)) ⬝ᵥ meanVec P := by
  have hI (I : ℐ) (j : Fin (n I.1)) :
      Integrable (fun z : SampleSpace ℐ n ↦ lam I.1 ⬝ᵥ z I j) (sampleMeasure ℐ n P) :=
    ((memLp_dotProduct_map_coordProj hP2 I.1 (lam I.1)).comp_measurePreserving
      (measurePreserving_sample_eval P I j)).integrable one_le_two
  rw [multiPPIFun_eq_sum, integral_finsetSum Finset.univ fun I _ ↦
    (integrable_finsetSum _ fun j _ ↦ hI I j).const_mul _]
  have hterm (I : ℐ) : (∫ z, (n I.1 : ℝ)⁻¹ * ∑ j : Fin (n I.1), lam I.1 ⬝ᵥ z I j
      ∂sampleMeasure ℐ n P) = if 0 < n I.1 then coordEmbed I.1 (lam I.1) ⬝ᵥ meanVec P else 0 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hI I j,
      Finset.sum_congr rfl fun j _ ↦ by
        have hmp := measurePreserving_sample_eval P I j
        rw [← integral_map hmp.measurable.aemeasurable
          (Continuous.measurable (by fun_prop)).aestronglyMeasurable, hmp.map_eq,
          integral_dotProduct_map_coordProj (hP2.integrable one_le_two)],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact if hn : 0 < n I.1 then
        by simp [hn, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hn.ne')]
      else by simp [Nat.eq_zero_of_not_pos hn]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort ℐ (fun I ↦ if 0 < n I then coordEmbed I (lam I) ⬝ᵥ meanVec P else 0),
    ← Finset.sum_filter, sum_dotProduct]
/-- Distributional unbiasedness `IsUnbiased` is equivalent to `IsAlgUnbiased`. -/
theorem isUnbiased_iff_isAlgUnbiased : IsUnbiased ℐ a n lam ↔ IsAlgUnbiased ℐ a n lam := by
  refine ⟨fun h ↦ ?_, fun h P _ hP2 ↦ by rw [integral_multiPPIFun ℐ n lam P hP2, h, targetParam]⟩
  ext i; let e_i : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single i 1)
  have hP2 : MemLp id 2 (Measure.dirac e_i) := memLp_dirac (by simp)
  have hi := h (Measure.dirac e_i) inferInstance hP2
  rw [integral_multiPPIFun ℐ n lam (Measure.dirac e_i) hP2, targetParam_dirac, meanVec_dirac] at hi
  simpa [e_i, dotProduct, Pi.single_apply] using hi
/-- An algebraically unbiased `lam` exists for `(ℐ, a, n)` iff `CoversSupport ℐ a n`. -/
theorem exists_isAlgUnbiased_iff : (∃ lam, IsAlgUnbiased ℐ a n lam) ↔ CoversSupport ℐ a n := by
  classical
  refine ⟨fun ⟨lam, hlam⟩ i hai ↦ ?_, fun hcov ↦ ?_⟩
  · obtain ⟨I, hIf, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rwa [← hlam, Finset.sum_apply] at hai)
    exact ⟨I, (Finset.mem_filter.mp hIf).1, (Finset.mem_filter.mp hIf).2,
      by_contra fun hiI ↦ hval (coordEmbed_apply_of_notMem (lam I) hiI)⟩
  · let cnt : Fin k → ℕ := fun i ↦ (ℐ.filter (fun I ↦ 0 < n I ∧ i ∈ I)).card
    refine ⟨fun I i ↦ a i.1 / (cnt i.1 : ℝ), ?_⟩; ext i; rw [Finset.sum_apply]
    if hai : a i = 0 then simp [hai, coordEmbed] else
      obtain ⟨I₀, hI₀, hn₀, hi₀⟩ := hcov i hai
      have hcnt : 0 < cnt i := Finset.card_pos.mpr ⟨I₀, Finset.mem_filter.mpr ⟨hI₀, hn₀, hi₀⟩⟩
      rw [show (∑ I ∈ ℐ.filter (fun I ↦ 0 < n I),
            coordEmbed I (fun j : I ↦ a j.1 / (cnt j.1 : ℝ)) i) =
            ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), if i ∈ I then a i / (cnt i : ℝ) else 0 from
          Finset.sum_congr rfl fun I _ ↦ by by_cases hi : i ∈ I <;> simp [hi],
        ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ (a i) (Nat.cast_ne_zero.mpr hcnt.ne')]
end
section
variable (ℐ : Finset (Finset (Fin k))) (S : Matrix (Fin k) (Fin k) ℝ)
/-- Quadratic variance/risk functional `R_S(n, λ) = ∑_{I ∈ ℐ : 0 < n I} n_I⁻¹ λ_Iᵀ S_I λ_I`. -/
noncomputable def multiPPIRisk (n : Finset (Fin k) → ℕ) (lam : ∀ I : Finset (Fin k), I → ℝ) : ℝ :=
  ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I), (n I : ℝ)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)
theorem multiPPIRisk_def (n : Finset (Fin k) → ℕ) (lam : ∀ I : Finset (Fin k), I → ℝ) :
    multiPPIRisk ℐ S n lam = ∑ I ∈ ℐ.filter (fun I ↦ 0 < n I),
      (n I : ℝ)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) := by rfl
/-- Weighted information matrix `∑ I ∈ ℐ, ν I • (coordZeroPad S I).hermitianPseudoInverse`. -/
noncomputable def infoMatrix (ν : Finset (Fin k) → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ I ∈ ℐ, ν I • (coordZeroPad S I).hermitianPseudoInverse
theorem infoMatrix_def (ν : Finset (Fin k) → ℝ) :
    infoMatrix ℐ S ν = ∑ I ∈ ℐ, ν I • (coordZeroPad S I).hermitianPseudoInverse := by rfl
theorem isHermitian_infoMatrix (ν : Finset (Fin k) → ℝ) : (infoMatrix ℐ S ν).IsHermitian := by
  rw [IsHermitian, infoMatrix, conjTranspose_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [conjTranspose_smul, star_trivial, (isHermitian_hermitianPseudoInverse _).eq]
theorem infoMatrix_eq_sum_filter_pos {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I) :
    infoMatrix ℐ S ν =
      ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), ν I • (coordZeroPad S I).hermitianPseudoInverse :=
  (Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ by
    simp [le_antisymm (not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hI, hp⟩)) (hν I hI)]).symm
/-- Closed-form MultiAllocate optimal weight vectors `λ*_I(ν) = ν_I S_I⁻¹ P_I (infoMatrix)⁺ a`. -/
noncomputable def optWeights (a : Fin k → ℝ) (ν : Finset (Fin k) → ℝ) (I : Finset (Fin k)) :
    I → ℝ := ν I • ((principalSubmatrix S I)⁻¹ *ᵥ
      coordProjVec I ((infoMatrix ℐ S ν).hermitianPseudoInverse *ᵥ a))
theorem optWeights_def (a : Fin k → ℝ) (ν : Finset (Fin k) → ℝ) (I : Finset (Fin k)) :
    optWeights ℐ S a ν I = ν I • ((principalSubmatrix S I)⁻¹ *ᵥ
      coordProjVec I ((infoMatrix ℐ S ν).hermitianPseudoInverse *ᵥ a)) := by rfl
/-- Minimum variance `V(ν) = a ⬝ᵥ (infoMatrix ℐ S ν)⁺ *ᵥ a`. -/
noncomputable def allocMinVar (a : Fin k → ℝ) (ν : Finset (Fin k) → ℝ) : ℝ :=
  a ⬝ᵥ (infoMatrix ℐ S ν).hermitianPseudoInverse *ᵥ a
theorem allocMinVar_def (a : Fin k → ℝ) (ν : Finset (Fin k) → ℝ) :
    allocMinVar ℐ S a ν = a ⬝ᵥ (infoMatrix ℐ S ν).hermitianPseudoInverse *ᵥ a := by rfl
end
section
variable (ℐ : Finset (Finset (Fin k))) {S : Matrix (Fin k) (Fin k) ℝ}
theorem multiPPIRisk_nonneg (hS : S.PosSemidef) (n : Finset (Fin k) → ℕ)
    (lam : ∀ I : Finset (Fin k), I → ℝ) : 0 ≤ multiPPIRisk ℐ S n lam :=
  Finset.sum_nonneg fun I _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    ((posSemidef_principalSubmatrix hS I).dotProduct_mulVec_nonneg (lam I))
/-- Exact variance of `multiPPIFun ℐ n lam` under `sampleMeasure ℐ n P` for `P ∈ covDistSet S`. -/
theorem variance_multiPPIFun {P : Measure (EuclideanSpace ℝ (Fin k))} (hP : P ∈ covDistSet S)
    (n : Finset (Fin k) → ℕ) (lam : ∀ I : Finset (Fin k), I → ℝ) :
    Var[multiPPIFun ℐ n lam; sampleMeasure ℐ n P] = multiPPIRisk ℐ S n lam := by
  obtain ⟨hPprob, hP2, hcov⟩ := hP
  let XI (I : ℐ) (zI : Fin (n I.1) → (I.1 → ℝ)) : ℝ :=
    (n I.1 : ℝ)⁻¹ * ∑ j : Fin (n I.1), lam I.1 ⬝ᵥ zI j
  have hXI (I : ℐ) : MemLp (XI I) 2 (Measure.pi fun _ : Fin (n I.1) ↦ P.map (coordProj I.1)) :=
    (memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_dotProduct_map_coordProj hP2 I.1 (lam I.1)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin (n I.1) ↦ P.map (coordProj I.1)) j)).const_mul _
  rw [show multiPPIFun ℐ n lam = ∑ I : ℐ, fun z : SampleSpace ℐ n ↦ XI I (z I) by
      ext z; simp [multiPPIFun_eq_sum, XI],
    sampleMeasure_def, variance_sum_pi hXI,
    Finset.sum_congr rfl fun I _ ↦ (variance_avg_pi (P.map (coordProj I.1)) (n I.1)
      (memLp_dotProduct_map_coordProj hP2 I.1 (lam I.1))).trans
      (by rw [variance_dotProduct_map_coordProj hP2 I.1 (lam I.1), hcov]),
    Finset.sum_coe_sort ℐ (fun I ↦ (n I : ℝ)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)),
    multiPPIRisk_def]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ by
    simp [Nat.eq_zero_of_not_pos fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hI, hp⟩)]).symm
/-- Bochner MSE identity `∫ (multiPPIFun - targetParam)^2 = multiPPIRisk` for unbiased `lam`. -/
theorem integral_sub_targetParam_sq_multiPPIFun {a : Fin k → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} (hP : P ∈ covDistSet S) {n : Finset (Fin k) → ℕ}
    {lam : ∀ I : Finset (Fin k), I → ℝ} (hlam : IsAlgUnbiased ℐ a n lam) :
    ∫ z, (multiPPIFun ℐ n lam z - targetParam a P) ^ 2 ∂sampleMeasure ℐ n P =
      multiPPIRisk ℐ S n lam := by
  obtain ⟨hPprob, hP2, hcov⟩ := hP
  rw [← variance_multiPPIFun ℐ ⟨hPprob, hP2, hcov⟩ n lam,
    variance_eq_integral (measurable_multiPPIFun ℐ n lam).aemeasurable,
    (isUnbiased_iff_isAlgUnbiased ℐ a n lam).mpr hlam P hPprob hP2]
/-- Extended-real `estimatorMSE` of unbiased `multiPPIFun` equals `ofReal (multiPPIRisk)`. -/
theorem estimatorMSE_multiPPIFun_eq {a : Fin k → ℝ} {P : Measure (EuclideanSpace ℝ (Fin k))}
    (hP : P ∈ covDistSet S) {n : Finset (Fin k) → ℕ} {lam : ∀ I : Finset (Fin k), I → ℝ}
    (hlam : IsAlgUnbiased ℐ a n lam) :
    estimatorMSE a P n (multiPPIFun ℐ n lam) = ENNReal.ofReal (multiPPIRisk ℐ S n lam) := by
  obtain ⟨hPprob, hP2, hcov⟩ := hP
  rw [estimatorMSE, ← (isUnbiased_iff_isAlgUnbiased ℐ a n lam).mpr hlam P hPprob hP2,
    ← evariance_eq_lintegral_ofReal,
    ← ENNReal.ofReal_toReal (evariance_ne_top (memLp_multiPPIFun ℐ n lam hP2)),
    ← variance, variance_multiPPIFun ℐ ⟨hPprob, hP2, hcov⟩ n lam]
theorem posSemidef_infoMatrix (hS : S.PosSemidef) {ν : Finset (Fin k) → ℝ}
    (hν : ∀ I ∈ ℐ, 0 ≤ ν I) : (infoMatrix ℐ S ν).PosSemidef :=
  posSemidef_sum ℐ fun I hI ↦
    (posSemidef_hermitianPseudoInverse (posSemidef_coordZeroPad hS I)).smul (hν I hI)
theorem allocMinVar_nonneg (hS : S.PosSemidef) (a : Fin k → ℝ) {ν : Finset (Fin k) → ℝ}
    (hν : ∀ I ∈ ℐ, 0 ≤ ν I) : 0 ≤ allocMinVar ℐ S a ν :=
  (posSemidef_hermitianPseudoInverse (posSemidef_infoMatrix ℐ hS hν)).dotProduct_mulVec_nonneg a
/-- Optimal MultiPPI variance `𝒱_B` over feasible covering allocations. -/
noncomputable def optimalVariance (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) : ℝ :=
  sInf ((fun n : Finset (Fin k) → ℕ ↦ allocMinVar ℐ S a (fun I ↦ (n I : ℝ))) ''
    {n | SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n})
theorem optimalVariance_def (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) : optimalVariance ℐ c B S a =
      sInf ((fun n : Finset (Fin k) → ℕ ↦ allocMinVar ℐ S a (fun I ↦ (n I : ℝ))) ''
        {n | SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n}) := by rfl
theorem optimalVariance_nonneg (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (hS : S.PosSemidef) (a : Fin k → ℝ) : 0 ≤ optimalVariance ℐ c B S a :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ allocMinVar_nonneg ℐ hS a fun _ _ ↦ Nat.cast_nonneg _
end
variable {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → Fin m → ℝ} {B : Fin m → ℝ}
  {S : Matrix (Fin k) (Fin k) ℝ}
/-- Column-space range characterization of `infoMatrix ℐ S ν` for `S.PosDef` and `ν ≥ 0` on `ℐ`. -/
theorem mem_range_infoMatrix_mulVec_iff (hS : S.PosDef) {ν : Finset (Fin k) → ℝ}
    (hν : ∀ I ∈ ℐ, 0 ≤ ν I) (a : Fin k → ℝ) :
    a ∈ Set.range (infoMatrix ℐ S ν).mulVec ↔ CoversSupportReal ℐ a ν := by
  rw [infoMatrix_eq_sum_filter_pos ℐ S hν, range_mulVec_sum_coordSupportedPosDef fun I hI ↦
    (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hS I).smul
      (Finset.mem_filter.mp hI).2]
  simp only [Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_filter, id_eq, CoversSupportReal]
  exact ⟨fun h i hai ↦ by_contra fun hno ↦ hai (h i fun ⟨I, ⟨hI, hp⟩, hi⟩ ↦ hno ⟨I, hI, hp, hi⟩),
    fun h i hi ↦ by_contra fun hai ↦ let ⟨I, hI, hp, hiI⟩ := h i hai; hi ⟨I, ⟨hI, hp⟩, hiI⟩⟩
/-- When `S.PosDef`, `ν ≥ 0` on `ℐ`, and `CoversSupportReal ℐ a ν`, `optWeights` sums to `a`. -/
theorem sum_coordEmbed_optWeights (hS : S.PosDef) {a : Fin k → ℝ} {ν : Finset (Fin k) → ℝ}
    (hν : ∀ I ∈ ℐ, 0 ≤ ν I) (hcov : CoversSupportReal ℐ a ν) :
    ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), coordEmbed I (optWeights ℐ S a ν I) = a := by
  obtain ⟨y, hy⟩ := (mem_range_infoMatrix_mulVec_iff hS hν a).mpr hcov
  simp_rw [show ∀ I, coordEmbed I (optWeights ℐ S a ν I) =
      (ν I • (coordZeroPad S I).hermitianPseudoInverse) *ᵥ
        ((infoMatrix ℐ S ν).hermitianPseudoInverse *ᵥ a) from
    fun I ↦ by rw [optWeights, coordEmbed_smul, hermitianPseudoInverse_coordZeroPad_eq hS I,
      ← submatrixInvPad_mulVec, smul_mulVec]]
  rw [← sum_mulVec, ← infoMatrix_eq_sum_filter_pos ℐ S hν, ← hy, mulVec_mulVec, mulVec_mulVec,
    mul_hermitianPseudoInverse_mul (isHermitian_infoMatrix ℐ S ν)]
/-- When `S.PosDef` and `CoversSupport ℐ a n`, `optWeights` satisfies `IsAlgUnbiased ℐ a n`. -/
theorem isAlgUnbiased_optWeights (hS : S.PosDef) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    (hcov : CoversSupport ℐ a n) :
    IsAlgUnbiased ℐ a n (optWeights ℐ S a (fun I ↦ (n I : ℝ))) := by
  rw [isAlgUnbiased_def, ← filter_pos_natCast]
  exact sum_coordEmbed_optWeights hS (fun _ _ ↦ Nat.cast_nonneg _)
    ((coversSupportReal_natCast_iff ℐ a n).mpr hcov)
/-- Exact Pythagorean risk decomposition over all continuous weights `lam` summing to `a`. -/
theorem sum_quadForm_eq_allocMinVar_add (hS : S.PosDef) {a : Fin k → ℝ} {ν : Finset (Fin k) → ℝ}
    (hν : ∀ I ∈ ℐ, 0 ≤ ν I) {lam : ∀ I : Finset (Fin k), I → ℝ}
    (hlam : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), coordEmbed I (lam I) = a) :
    (∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), (ν I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) =
      allocMinVar ℐ S a ν + ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), (ν I)⁻¹ *
        ((lam I - optWeights ℐ S a ν I) ⬝ᵥ principalSubmatrix S I *ᵥ
          (lam I - optWeights ℐ S a ν I)) := by
  have hcov : CoversSupportReal ℐ a ν := fun i hai ↦ by
    obtain ⟨I, hIf, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rwa [← hlam, Finset.sum_apply] at hai)
    exact ⟨I, (Finset.mem_filter.mp hIf).1, (Finset.mem_filter.mp hIf).2,
      by_contra fun hiI ↦ hval (coordEmbed_apply_of_notMem _ hiI)⟩
  set w := optWeights ℐ S a ν; set u := (infoMatrix ℐ S ν).hermitianPseudoInverse *ᵥ a
  have hw_sum := sum_coordEmbed_optWeights hS hν hcov
  have hquad (I : Finset (Fin k)) (hI : I ∈ ℐ.filter (fun I ↦ 0 < ν I)) :
      (ν I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) =
        coordEmbed I (w I) ⬝ᵥ u + 2 * ((coordEmbed I (lam I) - coordEmbed I (w I)) ⬝ᵥ u) +
          (ν I)⁻¹ * ((lam I - w I) ⬝ᵥ principalSubmatrix S I *ᵥ (lam I - w I)) := by
    set SI := principalSubmatrix S I; set d := lam I - w I
    have hu := SI.isUnit_iff_isUnit_det.mp (posDef_principalSubmatrix hS I).isUnit
    have hdot (v : I → ℝ) : (ν I)⁻¹ * (v ⬝ᵥ SI *ᵥ w I) = coordEmbed I v ⬝ᵥ u := by
      rw [show SI *ᵥ w I = ν I • coordProjVec I u by
          dsimp [w]; rw [optWeights, mulVec_smul, mulVec_mulVec, mul_nonsing_inv SI hu, one_mulVec],
        dotProduct_smul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Finset.mem_filter.mp hI).2.ne', one_mul, coordEmbed_dotProduct]
    have hsym : w I ⬝ᵥ SI *ᵥ d = d ⬝ᵥ SI *ᵥ w I := by
      rw [dotProduct_mulVec, ← mulVec_transpose,
        show SIᵀ = SI by simpa only [SI, principalSubmatrix, conjTranspose_eq_transpose_of_trivial]
          using (hS.isHermitian.submatrix Subtype.val).eq, dotProduct_comm]
    have h3 : lam I ⬝ᵥ SI *ᵥ lam I = w I ⬝ᵥ SI *ᵥ w I + 2 * (d ⬝ᵥ SI *ᵥ w I) + d ⬝ᵥ SI *ᵥ d := by
      rw [show lam I = w I + d by simp [d]]
      simp only [mulVec_add, dotProduct_add, add_dotProduct, hsym]; ring
    have hd := hdot d; rw [coordEmbed_sub] at hd; rw [h3]; linear_combination hdot (w I) + 2 * hd
  rw [Finset.sum_congr rfl hquad, Finset.sum_add_distrib, Finset.sum_add_distrib, ← sum_dotProduct,
    hw_sum, ← Finset.mul_sum, ← sum_dotProduct, Finset.sum_sub_distrib, hlam, hw_sum, sub_self,
    zero_dotProduct, mul_zero, add_zero, allocMinVar]
/-- Continuous weighted risk identity for `optWeights ℐ S a ν`. -/
theorem sum_optWeights_quadForm_eq_allocMinVar (hS : S.PosDef) {a : Fin k → ℝ}
    {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I) (hcov : CoversSupportReal ℐ a ν) :
    (∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
        (ν I)⁻¹ * (optWeights ℐ S a ν I ⬝ᵥ principalSubmatrix S I *ᵥ optWeights ℐ S a ν I)) =
      allocMinVar ℐ S a ν := by
  simpa using sum_quadForm_eq_allocMinVar_add hS hν (sum_coordEmbed_optWeights hS hν hcov)
/-- When `S.PosDef` and `CoversSupport ℐ a n`, `optWeights` achieves `allocMinVar`. -/
theorem multiPPIRisk_optWeights (hS : S.PosDef) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    (hcov : CoversSupport ℐ a n) :
    multiPPIRisk ℐ S n (optWeights ℐ S a (fun I ↦ (n I : ℝ))) =
      allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) := by
  rw [multiPPIRisk_def, ← filter_pos_natCast]
  exact sum_optWeights_quadForm_eq_allocMinVar hS (fun _ _ ↦ Nat.cast_nonneg _)
    ((coversSupportReal_natCast_iff ℐ a n).mpr hcov)
/-- `optWeights` minimizes `multiPPIRisk ℐ S n lam` over all `IsAlgUnbiased ℐ a n lam`. -/
theorem allocMinVar_le_multiPPIRisk (hS : S.PosDef) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    {lam : ∀ I : Finset (Fin k), I → ℝ} (hlam : IsAlgUnbiased ℐ a n lam) :
    allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) ≤ multiPPIRisk ℐ S n lam := by
  have hdec := sum_quadForm_eq_allocMinVar_add (a := a) hS (ν := fun I ↦ (n I : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (by rw [filter_pos_natCast]; exact hlam)
  rw [multiPPIRisk_def, ← filter_pos_natCast, hdec]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun I _ ↦ mul_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg _))
    ((posSemidef_principalSubmatrix hS.posSemidef I).dotProduct_mulVec_nonneg _))
theorem optimalVariance_le_allocMinVar (hS : S.PosSemidef) {a : Fin k → ℝ}
    {n : Finset (Fin k) → ℕ} (hB : SatisfiesBudget ℐ c B n) (hcov : CoversSupport ℐ a n) :
    optimalVariance ℐ c B S a ≤ allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ allocMinVar_nonneg ℐ hS a fun _ _ ↦ Nat.cast_nonneg _⟩
    ⟨n, ⟨hB, hcov⟩, rfl⟩
theorem le_optimalVariance {a : Fin k → ℝ} {b : ℝ}
    (hne : ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n)
    (hb : ∀ n, SatisfiesBudget ℐ c B n → CoversSupport ℐ a n →
      b ≤ allocMinVar ℐ S a (fun I ↦ (n I : ℝ))) : b ≤ optimalVariance ℐ c B S a :=
  let ⟨n₀, hn₀⟩ := hne
  le_csInf ⟨_, ⟨n₀, hn₀, rfl⟩⟩ fun _ ⟨n, ⟨hBn, hcovn⟩, hEq⟩ ↦ hEq ▸ hb n hBn hcovn
/-- Under nonnegative costs with at least one positive cost coordinate per subset in `ℐ` and
existence of a feasible covering integer allocation, an `ℐ`-supported allocation attains `𝒱_B`. -/
theorem exists_eq_optimalVariance (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ)
    (hne : ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n) :
    ∃ n : Finset (Fin k) → ℕ, (∀ I ∉ ℐ, n I = 0) ∧ SatisfiesBudget ℐ c B n ∧
      CoversSupport ℐ a n ∧ allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) = optimalVariance ℐ c B S a ∧
      ∀ n', SatisfiesBudget ℐ c B n' → CoversSupport ℐ a n' →
        allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) ≤ allocMinVar ℐ S a (fun I ↦ (n' I : ℝ)) := by
  classical
  let ub : Finset (Fin k) → ℕ := fun I ↦
    if hI : I ∈ ℐ then ⌊B (hc_pos I hI).choose / c I (hc_pos I hI).choose⌋₊ else 0
  let S_fin := {n : Finset (Fin k) → ℕ | (∀ I ∉ ℐ, n I = 0) ∧
    SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n}
  have hS_fin : S_fin.Finite := (Set.Finite.pi fun I ↦ Set.finite_Iic (ub I)).subset
    fun n hn I _ ↦ if hI : I ∈ ℐ then by
      simpa only [Set.mem_Iic, ub, hI, ↓reduceDIte] using Nat.le_floor (coord_le_budget_div
        hc_nonneg ((satisfiesContBudget_natCast_iff ℐ c B n).mpr hn.2.1) hI
          (hc_pos I hI).choose_spec)
    else by simp [ub, hI, hn.1 I hI]
  let f : (Finset (Fin k) → ℕ) → ℝ := fun n ↦ allocMinVar ℐ S a (fun I ↦ (n I : ℝ))
  have himg_eq : f '' S_fin = f '' {n | SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n} := by
    refine Set.Subset.antisymm (Set.image_mono fun _ h ↦ h.2) fun _ ⟨n, ⟨hBn, hcovn⟩, hr⟩ ↦ ?_
    let n₀ : Finset (Fin k) → ℕ := fun I ↦ if I ∈ ℐ then n I else 0
    have hinfo : infoMatrix ℐ S (fun I ↦ (n₀ I : ℝ)) = infoMatrix ℐ S (fun I ↦ (n I : ℝ)) :=
      Finset.sum_congr rfl fun I hI ↦ by simp [n₀, hI]
    refine ⟨n₀, ⟨fun I hI ↦ by simp [n₀, hI],
      fun ℓ ↦ (Finset.sum_congr rfl fun I hI ↦ by simp [n₀, hI]).le.trans (hBn ℓ),
      fun i hai ↦ let ⟨I, hI, hp, hiI⟩ := hcovn i hai; ⟨I, hI, by simpa [n₀, hI] using hp, hiI⟩⟩,
      hr ▸ by simp [f, allocMinVar, hinfo]⟩
  obtain ⟨n₁, hn₁⟩ := hne; have himg_fin : (f '' S_fin).Finite := hS_fin.image f
  obtain ⟨n_opt, ⟨hzero, hB_opt, hcov_opt⟩, hval⟩ :=
    himg_fin.isClosed.csInf_mem (himg_eq ▸ ⟨f n₁, ⟨n₁, hn₁, rfl⟩⟩) himg_fin.bddBelow
  rw [himg_eq] at hval
  exact ⟨n_opt, hzero, hB_opt, hcov_opt, hval, fun n' hBn' hcovn' ↦
    hval.le.trans (csInf_le (himg_eq ▸ himg_fin.bddBelow) ⟨n', ⟨hBn', hcovn'⟩, rfl⟩)⟩
end Optimality
end Papers.arxiv_2603_27414
