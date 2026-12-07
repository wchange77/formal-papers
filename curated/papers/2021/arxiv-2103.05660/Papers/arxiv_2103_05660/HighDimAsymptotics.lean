module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05660.HighDimAsymptoticsCore

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# High-Dimensional ICIS Asymptotics, GOE Instantiation, Weyl Invariance, and Examples

This module builds on `Papers.«arxiv-2103.05660».HighDimAsymptoticsCore` to complete the
high-dimensional random-matrix identifiability analysis of Qiu, Xu, Soltanalizadeh, and Wu
(`arXiv:2103.05660v1`):

1. **High-dimensional vanishing of ICIS for orthogonally invariant symmetric ensembles**:
   fixed-dimension expectation upper bound (`integral_matrixIcis_sq_le_of_orthogonal_invariant`)
   and exact factorization under almost-sure simple spectrum
   (`integral_matrixIcis_sq_eq_of_orthogonal_invariant`), $L^2$ convergence to $0$
   (`tendsto_integral_matrixIcis_sq_zero`), and convergence in probability to $0$
   (`tendsto_probReal_matrixIcis_ge_zero`) whenever $\mathbb{E}\|\mathbf{x}_0\|^2 / d^3 \to 0$.
2. **Explicit $O(d^{-2})$ rate, GOE ensemble instantiation, and Weyl trace invariance**:
   uniform $O(d^{-2})$ bound under bounded coordinate second moments
   (`exists_integral_matrixIcis_sq_le_div_sq`,
   `tendsto_integral_matrixIcis_sq_zero_of_bounded_coord_sq`), the canonical Gaussian Orthogonal
   Ensemble law (`goeMeasure`) proved symmetric, orthogonally invariant, and almost surely
   separable with non-vacuous $L^2$ convergence
   (`tendsto_integral_matrixIcis_sq_goe_gaussian`), and orthogonal invariance of Lebesgue
   densities factoring through matrix-power traces
   (`trace_conj_orthogonal_pow`, `conj_orthogonal_invariant_of_trace_factor`,
   `map_conj_orthogonal_withDensity_of_trace_factor`).
3. **Asymmetric GinOE conjecture**: formal `Prop` predicate `GinOEIcisConjecture` (not an axiom).
4. **Concrete $100$-dimensional diagonal illustration**: exact diagonal ICIS formula
   (`matrixIcis_diagonal_of_injective`), standard half-normal expectation
   (`integral_abs_stdGaussianReal`, `halfNormal_mean_bounds`), and the explicit bound
   $\mathbb{E}[\mathrm{ICIS}(A, \mathbf{x}_0)] < 0.02$ at $d = 100$
   (`integral_matrixIcis_diagonal_fin100_lt`).

## Main declarations

- `integral_matrixIcis_sq_le_of_orthogonal_invariant`,
  `integral_matrixIcis_sq_eq_of_orthogonal_invariant`, `tendsto_integral_matrixIcis_sq_zero`,
  `tendsto_probReal_matrixIcis_ge_zero`.
- `exists_integral_matrixIcis_sq_le_div_sq`,
  `tendsto_integral_matrixIcis_sq_zero_of_bounded_coord_sq`, `goeMeasure`, `goeMeasure_def`,
  `instIsProbabilityMeasureGoeMeasure`, `ae_isSymm_goeMeasure`, `map_conj_orthogonal_goeMeasure`,
  `ae_charpoly_separable_goeMeasure`, `tendsto_integral_matrixIcis_sq_goe_gaussian`,
  `trace_conj_orthogonal_pow`, `conj_orthogonal_invariant_of_trace_factor`,
  `map_conj_orthogonal_withDensity_of_trace_factor`.
- `GinOEIcisConjecture`, `ginOEIcisConjecture_def`, `ginOEIcisConjecture_iff`.
- `matrixIcis_diagonal_of_injective`, `integral_abs_stdGaussianReal`, `halfNormal_mean_bounds`,
  `integral_matrixIcis_diagonal_fin100_lt`.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
- `main.tex`, Section 3.2, Theorem 3.1 (Eqs. (21)–(23)) and `supp.tex`, Section S2 (Eq. (S.8)):
  `integral_matrixIcis_sq_le_of_orthogonal_invariant`,
  `integral_matrixIcis_sq_eq_of_orthogonal_invariant`, `tendsto_integral_matrixIcis_sq_zero`,
  `tendsto_probReal_matrixIcis_ge_zero`.
- `main.tex`, Section 3.2, Remarks 3 (Eq. (24)):
  `exists_integral_matrixIcis_sq_le_div_sq`, `goeMeasure`, `ae_isSymm_goeMeasure`,
  `map_conj_orthogonal_goeMeasure`, `ae_charpoly_separable_goeMeasure`,
  `tendsto_integral_matrixIcis_sq_goe_gaussian`, `trace_conj_orthogonal_pow`,
  `conj_orthogonal_invariant_of_trace_factor`, `map_conj_orthogonal_withDensity_of_trace_factor`.
- `supp.tex`, Section S2, Conjecture S2.1: `GinOEIcisConjecture`.
- `main.tex`, Section 3.2, Example 3: `matrixIcis_diagonal_of_injective`,
  `integral_abs_stdGaussianReal`, `halfNormal_mean_bounds`,
  `integral_matrixIcis_diagonal_fin100_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_05660

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators Convex ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. High-dimensional ICIS vanishing for orthogonally invariant symmetric ensembles -/

section OrthogonalInvariantEnsembles

private lemma continuous_matrix_transpose' (d : ℕ) :
    Continuous (Matrix.transpose : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

private lemma measurable_matrix_transpose' {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f : α → Matrix (Fin d) (Fin d) ℝ} (hf : Measurable f) :
    Measurable (fun a ↦ (f a)ᵀ) :=
  (continuous_matrix_transpose' d).measurable.comp hf

private lemma isSymm_conj_orthogonal {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : A.IsSymm) : (T * A * Tᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSymm, Matrix.mul_assoc]

private lemma integral_matrixIcis_sq_haar_symm_le {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hSymm : A.IsSymm) (x₀ : Fin d → ℝ) :
    (∫ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (if (orthMatrixOfEquiv g * A * (orthMatrixOfEquiv g)ᵀ).IsSymm then
          matrixIcis (orthMatrixOfEquiv g * A * (orthMatrixOfEquiv g)ᵀ) x₀ else 0) ^ 2
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))) ≤
      (∑ i : Fin d, (x₀ i) ^ 2) *
        ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  by_cases hsep : A.charpoly.Separable
  · have hcongr : ∀ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (if (orthMatrixOfEquiv g * A * (orthMatrixOfEquiv g)ᵀ).IsSymm then
          matrixIcis (orthMatrixOfEquiv g * A * (orthMatrixOfEquiv g)ᵀ) x₀ else 0) ^ 2 =
        (matrixIcis A (fun i ↦ (g.symm (WithLp.toLp 2 x₀)) i)) ^ 2 := fun g ↦ by
      simp only [isSymm_conj_orthogonal hSymm, ↓reduceIte]
      rw [matrixIcis_conj_orthogonal A (orthMatrixOfEquiv_mem g) x₀,
        orthMatrixOfEquiv_transpose, orthMatrixOfEquiv_mulVec]
    simp_rw [hcongr]
    exact (integral_matrixIcis_sq_orthogonalHaarMeasure hSymm hsep x₀).le
  · have hzero : ∀ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (if (orthMatrixOfEquiv g * A * (orthMatrixOfEquiv g)ᵀ).IsSymm then
          matrixIcis (orthMatrixOfEquiv g * A * (orthMatrixOfEquiv g)ᵀ) x₀ else 0) ^ 2 = 0 :=
      fun g ↦ by
        simp only [isSymm_conj_orthogonal hSymm, ↓reduceIte,
          matrixIcis_conj_orthogonal A (orthMatrixOfEquiv_mem g) x₀,
          matrixIcis_eq_zero_of_not_separable hsep, zero_pow two_ne_zero]
    simp_rw [hzero, integral_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (integral_nonneg fun u ↦ sphereMinCoordSq_nonneg u)

private lemma integrable_conj_symm_sq_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {x₀ : Ω → Fin d → ℝ}
    (hA_meas : Measurable A) (hx_meas : Measurable x₀)
    (hx_int : Integrable (fun ω ↦ ∑ i : Fin d, (x₀ ω i) ^ 2) P) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) × Ω ↦
        (if (orthMatrixOfEquiv q.1 * A q.2 * (orthMatrixOfEquiv q.1)ᵀ).IsSymm then
          matrixIcis (orthMatrixOfEquiv q.1 * A q.2 * (orthMatrixOfEquiv q.1)ᵀ) (x₀ q.2)
          else 0) ^ 2)
      ((Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))).prod P) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) → ℝ := fun p ↦
    (if p.1.IsSymm then matrixIcis p.1 p.2 else 0) ^ 2
  have hF_meas : Measurable F := measurable_matrixIcis_on_symm.pow_const 2
  have hT : Measurable (fun q : (E ≃ₗᵢ[ℝ] E) × Ω ↦ orthMatrixOfEquiv q.1) :=
    (continuous_orthMatrixOfEquiv d).measurable.comp measurable_fst
  have hconj : Measurable (fun q : (E ≃ₗᵢ[ℝ] E) × Ω ↦
      (orthMatrixOfEquiv q.1 * A q.2 * (orthMatrixOfEquiv q.1)ᵀ, x₀ q.2)) :=
    ((hT.mul (hA_meas.comp measurable_snd)).mul (measurable_matrix_transpose' hT)).prodMk
      (hx_meas.comp measurable_snd)
  have hdom : Integrable (fun q : (E ≃ₗᵢ[ℝ] E) × Ω ↦ ∑ i : Fin d, (x₀ q.2 i) ^ 2)
      ((Convex.orthogonalHaarMeasure E).prod P) :=
    hx_int.comp_snd (Convex.orthogonalHaarMeasure E)
  exact hdom.mono' (hF_meas.comp hconj).aestronglyMeasurable (ae_of_all _ fun q ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    split_ifs with h
    · exact matrixIcis_sq_le_sum_sq_of_isSymm h (x₀ q.2)
    · rw [zero_pow two_ne_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma integral_matrixIcis_sq_haar_eq_fubini {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {x₀ : Ω → Fin d → ℝ}
    (hA_meas : Measurable A) (hx_meas : Measurable x₀)
    (hA_symm : ∀ᵐ ω ∂P, (A ω).IsSymm)
    (hA_orth : ∀ T ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      P.map (fun ω ↦ T * A ω * Tᵀ) = P.map A)
    (hindep : IndepFun A x₀ P)
    (hx_int : Integrable (fun ω ↦ ∑ i : Fin d, (x₀ ω i) ^ 2) P) :
    Integrable (fun ω ↦ (matrixIcis (A ω) (x₀ ω)) ^ 2) P ∧
    (∫ ω, (matrixIcis (A ω) (x₀ ω)) ^ 2 ∂P) =
      ∫ ω, (∫ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (if (orthMatrixOfEquiv g * A ω * (orthMatrixOfEquiv g)ᵀ).IsSymm then
          matrixIcis (orthMatrixOfEquiv g * A ω * (orthMatrixOfEquiv g)ᵀ) (x₀ ω) else 0) ^ 2
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))) ∂P := by
  let E := EuclideanSpace ℝ (Fin d)
  let μH : Measure (E ≃ₗᵢ[ℝ] E) := Convex.orthogonalHaarMeasure E
  let F : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) → ℝ := fun p ↦
    (if p.1.IsSymm then matrixIcis p.1 p.2 else 0) ^ 2
  have hF_meas : Measurable F := measurable_matrixIcis_on_symm.pow_const 2
  have hFA_int : Integrable (fun ω ↦ F (A ω, x₀ ω)) P :=
    hx_int.mono' (hF_meas.comp (hA_meas.prodMk hx_meas)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        by_cases hM : (A ω).IsSymm
        · simp only [F, hM, ↓reduceIte]; exact matrixIcis_sq_le_sum_sq_of_isSymm hM (x₀ ω)
        · simp only [F, hM, ↓reduceIte, zero_pow two_ne_zero]
          exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hae_eq : (fun ω ↦ (matrixIcis (A ω) (x₀ ω)) ^ 2) =ᵐ[P] (fun ω ↦ F (A ω, x₀ ω)) :=
    hA_symm.mono fun ω hω ↦ by simp only [F, hω, ↓reduceIte]
  refine ⟨hFA_int.congr hae_eq.symm, ?_⟩
  let conjMap : (E ≃ₗᵢ[ℝ] E) × Ω → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) := fun q ↦
    (orthMatrixOfEquiv q.1 * A q.2 * (orthMatrixOfEquiv q.1)ᵀ, x₀ q.2)
  have hprod_int : Integrable (fun q : (E ≃ₗᵢ[ℝ] E) × Ω ↦ F (conjMap q)) (μH.prod P) :=
    integrable_conj_symm_sq_prod hA_meas hx_meas hx_int
  have hprod_indep : P.map (fun ω ↦ (A ω, x₀ ω)) = (P.map A).prod (P.map x₀) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA_meas.aemeasurable hx_meas.aemeasurable).mp hindep
  have : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map x₀) :=
    (Measure.isProbabilityMeasure_map_iff hx_meas.aemeasurable).mpr inferInstance
  have hlaw_eq : ∀ g : E ≃ₗᵢ[ℝ] E,
      P.map (fun ω ↦ conjMap (g, ω)) = P.map (fun ω ↦ (A ω, x₀ ω)) := fun g ↦ by
    let T := orthMatrixOfEquiv g
    have hT_mem : T ∈ Matrix.orthogonalGroup (Fin d) ℝ := orthMatrixOfEquiv_mem g
    have hconjT : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ T * M * Tᵀ) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
    have hcomp : (fun ω ↦ conjMap (g, ω)) =
        Prod.map (fun M ↦ T * M * Tᵀ) id ∘ (fun ω ↦ (A ω, x₀ ω)) := rfl
    rw [hcomp, ← Measure.map_map (hconjT.prodMap measurable_id) (hA_meas.prodMk hx_meas),
      hprod_indep, ← Measure.map_prod_map (P.map A) (P.map x₀) hconjT measurable_id,
      Measure.map_id, Measure.map_map hconjT hA_meas]
    have hEq : (P.map ((fun M ↦ T * M * Tᵀ) ∘ A)) = P.map A := hA_orth T hT_mem
    rw [hEq, ← hprod_indep]
  have hslice : ∀ g : E ≃ₗᵢ[ℝ] E,
      (∫ ω, F (conjMap (g, ω)) ∂P) = ∫ ω, F (A ω, x₀ ω) ∂P := fun g ↦ by
    let T := orthMatrixOfEquiv g
    have hconjT : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ T * M * Tᵀ) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
    have hmg : Measurable (fun ω ↦ conjMap (g, ω)) :=
      (hconjT.comp hA_meas).prodMk hx_meas
    rw [← integral_map hmg.aemeasurable hF_meas.aestronglyMeasurable, hlaw_eq g,
      integral_map (hA_meas.prodMk hx_meas).aemeasurable hF_meas.aestronglyMeasurable]
  have hconst_int : (∫ ω, F (A ω, x₀ ω) ∂P) =
      ∫ _ : E ≃ₗᵢ[ℝ] E, (∫ ω, F (A ω, x₀ ω) ∂P) ∂μH := by
    rw [integral_const, probReal_univ, one_smul]
  calc ∫ ω, (matrixIcis (A ω) (x₀ ω)) ^ 2 ∂P
      = ∫ ω, F (A ω, x₀ ω) ∂P := integral_congr_ae hae_eq
    _ = ∫ _ : E ≃ₗᵢ[ℝ] E, (∫ ω, F (A ω, x₀ ω) ∂P) ∂μH := hconst_int
    _ = ∫ g : E ≃ₗᵢ[ℝ] E, (∫ ω, F (conjMap (g, ω)) ∂P) ∂μH := by simp_rw [hslice]
    _ = ∫ ω, (∫ g : E ≃ₗᵢ[ℝ] E, F (conjMap (g, ω)) ∂μH) ∂P :=
        integral_integral_swap hprod_int

/-- Fixed-dimension ICIS second-moment upper bound for an orthogonally invariant symmetric random
matrix independent of `x₀`. -/
theorem integral_matrixIcis_sq_le_of_orthogonal_invariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {x₀ : Ω → Fin d → ℝ}
    (hA_meas : Measurable A) (hx_meas : Measurable x₀)
    (hA_symm : ∀ᵐ ω ∂P, (A ω).IsSymm)
    (hA_orth : ∀ T ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      P.map (fun ω ↦ T * A ω * Tᵀ) = P.map A)
    (hindep : IndepFun A x₀ P)
    (hx_int : Integrable (fun ω ↦ ∑ i : Fin d, (x₀ ω i) ^ 2) P) :
    (∫ ω, (matrixIcis (A ω) (x₀ ω)) ^ 2 ∂P) ≤
      (∫ ω, (∑ i : Fin d, (x₀ ω i) ^ 2) ∂P) *
        ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨_, hfub⟩ :=
    integral_matrixIcis_sq_haar_eq_fubini hA_meas hx_meas hA_symm hA_orth hindep hx_int
  rw [hfub, ← integral_mul_const]
  refine integral_mono_ae (integrable_conj_symm_sq_prod hA_meas hx_meas hx_int).integral_prod_right
    (hx_int.mul_const _) ?_
  exact hA_symm.mono fun ω hω ↦ integral_matrixIcis_sq_haar_symm_le hω (x₀ ω)

/-- Exact fixed-dimension ICIS second-moment factorization when `A` additionally has almost surely
separable characteristic polynomial. -/
theorem integral_matrixIcis_sq_eq_of_orthogonal_invariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {x₀ : Ω → Fin d → ℝ}
    (hA_meas : Measurable A) (hx_meas : Measurable x₀)
    (hA_symm : ∀ᵐ ω ∂P, (A ω).IsSymm)
    (hA_sep : ∀ᵐ ω ∂P, (A ω).charpoly.Separable)
    (hA_orth : ∀ T ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      P.map (fun ω ↦ T * A ω * Tᵀ) = P.map A)
    (hindep : IndepFun A x₀ P)
    (hx_int : Integrable (fun ω ↦ ∑ i : Fin d, (x₀ ω i) ^ 2) P) :
    (∫ ω, (matrixIcis (A ω) (x₀ ω)) ^ 2 ∂P) =
      (∫ ω, (∑ i : Fin d, (x₀ ω i) ^ 2) ∂P) *
        ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨_, hfub⟩ :=
    integral_matrixIcis_sq_haar_eq_fubini hA_meas hx_meas hA_symm hA_orth hindep hx_int
  rw [hfub, ← integral_mul_const]
  refine integral_congr_ae ((hA_symm.and hA_sep).mono fun ω ⟨hω_symm, hω_sep⟩ ↦ ?_)
  have hcongr : ∀ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (if (orthMatrixOfEquiv g * A ω * (orthMatrixOfEquiv g)ᵀ).IsSymm then
        matrixIcis (orthMatrixOfEquiv g * A ω * (orthMatrixOfEquiv g)ᵀ) (x₀ ω) else 0) ^ 2 =
      (matrixIcis (A ω) (fun i ↦ (g.symm (WithLp.toLp 2 (x₀ ω))) i)) ^ 2 := fun g ↦ by
    simp only [isSymm_conj_orthogonal hω_symm, ↓reduceIte]
    rw [matrixIcis_conj_orthogonal (A ω) (orthMatrixOfEquiv_mem g) (x₀ ω),
      orthMatrixOfEquiv_transpose, orthMatrixOfEquiv_mulVec]
  simp_rw [hcongr]
  exact integral_matrixIcis_sq_orthogonalHaarMeasure hω_symm hω_sep (x₀ ω)

/-- High-dimensional $L^2$ vanishing of ICIS for orthogonally invariant symmetric random matrix
ensembles with independent initial conditions satisfying `E‖x₀‖² / d³ → 0`. -/
theorem tendsto_integral_matrixIcis_sq_zero {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (P d)]
    (A : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ) (x₀ : ∀ d, Ω d → Fin d → ℝ)
    (hA_meas : ∀ d, Measurable (A d)) (hx_meas : ∀ d, Measurable (x₀ d))
    (hA_symm : ∀ d, ∀ᵐ ω ∂P d, (A d ω).IsSymm)
    (hA_orth : ∀ d, ∀ T ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      (P d).map (fun ω ↦ T * A d ω * Tᵀ) = (P d).map (A d))
    (hindep : ∀ d, IndepFun (A d) (x₀ d) (P d))
    (hx_int : ∀ d, Integrable (fun ω ↦ ∑ i : Fin d, (x₀ d ω i) ^ 2) (P d))
    (hx_growth : Tendsto (fun d : ℕ ↦ (∫ ω, (∑ i : Fin d, (x₀ d ω i) ^ 2) ∂P d) / (d : ℝ) ^ 3)
      atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ ∫ ω, (matrixIcis (A d ω) (x₀ d ω)) ^ 2 ∂P d) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_integral_sphereMinCoordSq_le
  have hupper : Tendsto (fun d : ℕ ↦
      C * ((∫ ω, (∑ i : Fin d, (x₀ d ω i) ^ 2) ∂P d) / (d : ℝ) ^ 3)) atTop (𝓝 0) := by
    simpa using hx_growth.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun d ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : NeZero d := ⟨by omega⟩
  have h1 := integral_matrixIcis_sq_le_of_orthogonal_invariant (hA_meas d) (hx_meas d)
    (hA_symm d) (hA_orth d) (hindep d) (hx_int d)
  have h2 := hC d
  have hx_nn : 0 ≤ ∫ ω, (∑ i : Fin d, (x₀ d ω i) ^ 2) ∂P d :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  calc ∫ ω, (matrixIcis (A d ω) (x₀ d ω)) ^ 2 ∂P d
      ≤ (∫ ω, (∑ i : Fin d, (x₀ d ω i) ^ 2) ∂P d) *
          ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := h1
    _ ≤ (∫ ω, (∑ i : Fin d, (x₀ d ω i) ^ 2) ∂P d) * (C / (d : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left h2 hx_nn
    _ = C * ((∫ ω, (∑ i : Fin d, (x₀ d ω i) ^ 2) ∂P d) / (d : ℝ) ^ 3) := by ring

/-- High-dimensional convergence in probability of ICIS to `0` for orthogonally invariant
symmetric random matrix ensembles with independent initial conditions satisfying
`E‖x₀‖² / d³ → 0`. -/
theorem tendsto_probReal_matrixIcis_ge_zero {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (P d)]
    (A : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ) (x₀ : ∀ d, Ω d → Fin d → ℝ)
    (hA_meas : ∀ d, Measurable (A d)) (hx_meas : ∀ d, Measurable (x₀ d))
    (hA_symm : ∀ d, ∀ᵐ ω ∂P d, (A d ω).IsSymm)
    (hA_orth : ∀ d, ∀ T ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      (P d).map (fun ω ↦ T * A d ω * Tᵀ) = (P d).map (A d))
    (hindep : ∀ d, IndepFun (A d) (x₀ d) (P d))
    (hx_int : ∀ d, Integrable (fun ω ↦ ∑ i : Fin d, (x₀ d ω i) ^ 2) (P d))
    (hx_growth : Tendsto (fun d : ℕ ↦ (∫ ω, (∑ i : Fin d, (x₀ d ω i) ^ 2) ∂P d) / (d : ℝ) ^ 3)
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d : ℕ ↦ (P d).real {ω | ε ≤ matrixIcis (A d ω) (x₀ d ω)}) atTop (𝓝 0) := by
  have hL2 := tendsto_integral_matrixIcis_sq_zero P A x₀ hA_meas hx_meas hA_symm hA_orth hindep
    hx_int hx_growth
  have hupper : Tendsto (fun d : ℕ ↦ (∫ ω, (matrixIcis (A d ω) (x₀ d ω)) ^ 2 ∂P d) / ε ^ 2)
      atTop (𝓝 0) := by
    simpa using hL2.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun d ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : NeZero d := ⟨by omega⟩
  have hint := (integral_matrixIcis_sq_haar_eq_fubini (hA_meas d) (hx_meas d) (hA_symm d)
    (hA_orth d) (hindep d) (hx_int d)).1
  have hset : {ω : Ω d | ε ≤ matrixIcis (A d ω) (x₀ d ω)} =
      {ω : Ω d | ε ^ 2 ≤ (matrixIcis (A d ω) (x₀ d ω)) ^ 2} := by
    ext ω
    exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2, fun h ↦ by
      have hsq := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq hε.le, Real.sqrt_sq (matrixIcis_nonneg _ _)] at hsq⟩
  rw [hset, le_div_iff₀ (pow_pos hε 2), mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) hint (ε ^ 2)

end OrthogonalInvariantEnsembles

/-! ### 2. Uniform `O(d⁻²)` rate, GOE instantiation, and Weyl trace invariance -/

section GOEAndWeyl

/-- Explicit $O(d^{-2})$ decay rate for the ICIS second moment when the coordinate second moments
`E[x_{0,i}²]` are uniformly bounded across dimensions and coordinates. -/
theorem exists_integral_matrixIcis_sq_le_div_sq {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (P d)]
    (A : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ) (x₀ : ∀ d, Ω d → Fin d → ℝ)
    (hA_meas : ∀ d, Measurable (A d)) (hx_meas : ∀ d, Measurable (x₀ d))
    (hA_symm : ∀ d, ∀ᵐ ω ∂P d, (A d ω).IsSymm)
    (hA_orth : ∀ d, ∀ T ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      (P d).map (fun ω ↦ T * A d ω * Tᵀ) = (P d).map (A d))
    (hindep : ∀ d, IndepFun (A d) (x₀ d) (P d))
    (hx_int : ∀ d (i : Fin d), Integrable (fun ω ↦ (x₀ d ω i) ^ 2) (P d))
    (hbound : ∃ μ₂ : ℝ, ∀ d (i : Fin d), ∫ ω, (x₀ d ω i) ^ 2 ∂P d ≤ μ₂) :
    ∃ C > 0, ∀ (d : ℕ) [NeZero d],
      (∫ ω, (matrixIcis (A d ω) (x₀ d ω)) ^ 2 ∂P d) ≤ C / (d : ℝ) ^ 2 := by
  obtain ⟨μ₂, hμ₂⟩ := hbound
  have hμ₂_nn : 0 ≤ μ₂ :=
    le_trans (integral_nonneg fun ω ↦ sq_nonneg _) (hμ₂ 1 0)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_sphereMinCoordSq_le
  refine ⟨C₀ * (μ₂ + 1), by positivity, fun d _ ↦ ?_⟩
  have hx_sum_int : Integrable (fun ω ↦ ∑ i : Fin d, (x₀ d ω i) ^ 2) (P d) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hx_int d i
  have hx_sum_le : (∫ ω, (∑ i : Fin d, (x₀ d ω i) ^ 2) ∂P d) ≤ (d : ℝ) * μ₂ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hx_int d i]
    calc ∑ i : Fin d, ∫ ω, (x₀ d ω i) ^ 2 ∂P d
        ≤ ∑ _i : Fin d, μ₂ := Finset.sum_le_sum fun i _ ↦ hμ₂ d i
      _ = (d : ℝ) * μ₂ := by simp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsph_nn : 0 ≤ ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    integral_nonneg fun u ↦ sphereMinCoordSq_nonneg u
  calc ∫ ω, (matrixIcis (A d ω) (x₀ d ω)) ^ 2 ∂P d
      ≤ (∫ ω, (∑ i : Fin d, (x₀ d ω i) ^ 2) ∂P d) *
          ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
        integral_matrixIcis_sq_le_of_orthogonal_invariant (hA_meas d) (hx_meas d) (hA_symm d)
          (hA_orth d) (hindep d) hx_sum_int
    _ ≤ ((d : ℝ) * μ₂) * (C₀ / (d : ℝ) ^ 3) :=
        mul_le_mul hx_sum_le (hC₀ d) hsph_nn (by positivity)
    _ = (C₀ * μ₂) / (d : ℝ) ^ 2 := by field_simp
    _ ≤ (C₀ * (μ₂ + 1)) / (d : ℝ) ^ 2 := by
        gcongr; linarith

/-- Under uniformly bounded coordinate second moments, `E‖x₀‖² / d³ → 0` and therefore the ICIS
second moment converges to `0` at rate `O(d⁻²)`. -/
theorem tendsto_integral_matrixIcis_sq_zero_of_bounded_coord_sq {Ω : ℕ → Type*}
    [∀ d, MeasurableSpace (Ω d)] (P : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (P d)]
    (A : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ) (x₀ : ∀ d, Ω d → Fin d → ℝ)
    (hA_meas : ∀ d, Measurable (A d)) (hx_meas : ∀ d, Measurable (x₀ d))
    (hA_symm : ∀ d, ∀ᵐ ω ∂P d, (A d ω).IsSymm)
    (hA_orth : ∀ d, ∀ T ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      (P d).map (fun ω ↦ T * A d ω * Tᵀ) = (P d).map (A d))
    (hindep : ∀ d, IndepFun (A d) (x₀ d) (P d))
    (hx_int : ∀ d (i : Fin d), Integrable (fun ω ↦ (x₀ d ω i) ^ 2) (P d))
    (hbound : ∃ μ₂ : ℝ, ∀ d (i : Fin d), ∫ ω, (x₀ d ω i) ^ 2 ∂P d ≤ μ₂) :
    Tendsto (fun d : ℕ ↦ ∫ ω, (matrixIcis (A d ω) (x₀ d ω)) ^ 2 ∂P d) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_integral_matrixIcis_sq_le_div_sq P A x₀ hA_meas hx_meas hA_symm
    hA_orth hindep hx_int hbound
  have hupper : Tendsto (fun d : ℕ ↦ C / (d : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun d ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : NeZero d := ⟨by omega⟩
  exact hC d

/-- The Gaussian Orthogonal Ensemble (GOE) law on real `d × d` matrices, realized as the pushforward
of `stdGaussianMatrix d d` under symmetrization `G ↦ (1 / √2) • (G + Gᵀ)`. -/
def goeMeasure (d : ℕ) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (stdGaussianMatrix d d).map (fun G : Matrix (Fin d) (Fin d) ℝ ↦ (1 / Real.sqrt 2) • (G + Gᵀ))

/-- Definitional unfolding of `goeMeasure`. -/
theorem goeMeasure_def (d : ℕ) :
    goeMeasure d =
      (stdGaussianMatrix d d).map
        (fun G : Matrix (Fin d) (Fin d) ℝ ↦ (1 / Real.sqrt 2) • (G + Gᵀ)) := by rfl

private lemma continuous_symmetrize (d : ℕ) :
    Continuous (fun G : Matrix (Fin d) (Fin d) ℝ ↦ (1 / Real.sqrt 2) • (G + Gᵀ)) :=
  Continuous.const_smul (continuous_id.add (continuous_matrix_transpose' d)) (1 / Real.sqrt 2)

/-- `goeMeasure d` is a probability measure for every dimension `d`. -/
instance instIsProbabilityMeasureGoeMeasure (d : ℕ) : IsProbabilityMeasure (goeMeasure d) := by
  rw [goeMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (continuous_symmetrize d).measurable.aemeasurable).mpr
    inferInstance

/-- `goeMeasure d` is supported almost surely on symmetric matrices. -/
theorem ae_isSymm_goeMeasure (d : ℕ) : ∀ᵐ A ∂goeMeasure d, A.IsSymm := by
  have hclosed : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm} :=
    isClosed_eq (continuous_matrix_transpose' d) continuous_id
  rw [goeMeasure_def, ae_map_iff (continuous_symmetrize d).measurable.aemeasurable
    hclosed.measurableSet]
  refine ae_of_all _ fun G ↦ ?_
  rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- Orthogonal conjugation invariance of `goeMeasure d`:
`(goeMeasure d).map (fun A ↦ T * A * Tᵀ) = goeMeasure d` for all `T ∈ O(d)`. -/
theorem map_conj_orthogonal_goeMeasure {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (goeMeasure d).map (fun A ↦ T * A * Tᵀ) = goeMeasure d := by
  let sym : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun G ↦ (1 / Real.sqrt 2) • (G + Gᵀ)
  let conjT : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ T * A * Tᵀ
  have hconj_meas : Measurable conjT :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hcomm : conjT ∘ sym = sym ∘ conjT := by
    funext G
    simp only [Function.comp_apply, conjT, sym, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hmp_left : MeasurePreserving (fun G : Matrix (Fin d) (Fin d) ℝ ↦ T * G)
      (stdGaussianMatrix d d) (stdGaussianMatrix d d) :=
    measurePreserving_mul_left_stdGaussianMatrix ((mem_orthogonalGroup_iff' (Fin d) ℝ).mp hT)
  have hmp_right : MeasurePreserving (fun G : Matrix (Fin d) (Fin d) ℝ ↦ G * Tᵀ)
      (stdGaussianMatrix d d) (stdGaussianMatrix d d) :=
    measurePreserving_mul_right_stdGaussianMatrix (by
      rw [transpose_transpose]; exact (mem_orthogonalGroup_iff (Fin d) ℝ).mp hT)
  have hmp_conj : MeasurePreserving conjT (stdGaussianMatrix d d) (stdGaussianMatrix d d) :=
    hmp_right.comp hmp_left
  rw [goeMeasure_def]
  change ((stdGaussianMatrix d d).map sym).map conjT = (stdGaussianMatrix d d).map sym
  rw [Measure.map_map hconj_meas (continuous_symmetrize d).measurable, hcomm,
    ← Measure.map_map (continuous_symmetrize d).measurable hconj_meas, hmp_conj.map_eq]

/-- Almost every GOE matrix has a separable characteristic polynomial (distinct eigenvalues). -/
theorem ae_charpoly_separable_goeMeasure (d : ℕ) :
    ∀ᵐ A ∂goeMeasure d, A.charpoly.Separable := by
  let sym : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun G ↦ (1 / Real.sqrt 2) • (G + Gᵀ)
  let Dpoly : MvPolynomial (Fin d × Fin d) ℝ := (Matrix.charpoly.univ ℝ (Fin d)).discr
  let fEntry : Fin d × Fin d → MvPolynomial (Fin d × Fin d) ℝ := fun p ↦
    MvPolynomial.C (1 / Real.sqrt 2) * (MvPolynomial.X p + MvPolynomial.X p.swap)
  let Psym : MvPolynomial (Fin d × Fin d) ℝ := MvPolynomial.eval₂ MvPolynomial.C fEntry Dpoly
  have heval_D : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      MvPolynomial.eval (fun p : Fin d × Fin d ↦ M p.1 p.2) Dpoly = M.charpoly.discr := fun M ↦ by
    let ψ : MvPolynomial (Fin d × Fin d) ℝ →+* ℝ :=
      MvPolynomial.eval₂Hom (RingHom.id ℝ) fun p : Fin d × Fin d ↦ M p.1 p.2
    have hmap : (Matrix.charpoly.univ ℝ (Fin d)).map ψ = M.charpoly := by
      dsimp only [ψ]; rw [Matrix.charpoly.univ_map_eval₂Hom]; congr 1
    have hdiscr := (Matrix.charpoly.univ_monic ℝ (Fin d)).discr_map ψ
    rw [hmap] at hdiscr
    exact hdiscr.symm
  have heval_Psym : ∀ G : Matrix (Fin d) (Fin d) ℝ,
      MvPolynomial.eval (fun p : Fin d × Fin d ↦ G p.1 p.2) Psym = (sym G).charpoly.discr :=
    fun G ↦ by
      rw [← heval_D (sym G)]
      change MvPolynomial.eval (fun p ↦ G p.1 p.2)
        (MvPolynomial.eval₂ MvPolynomial.C fEntry Dpoly) = _
      rw [MvPolynomial.eval_eval₂]
      have hring : (MvPolynomial.eval fun p : Fin d × Fin d ↦ G p.1 p.2).comp MvPolynomial.C =
          RingHom.id ℝ := by
        ext r; simp
      rw [hring, MvPolynomial.eval₂_id]
      congr 2
      funext ⟨i, j⟩
      simp only [fEntry, sym, map_mul, MvPolynomial.eval_C, map_add, MvPolynomial.eval_X,
        Prod.swap_prod_mk, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]
  have hPsym_ne : Psym ≠ 0 := by
    let G₀ : Matrix (Fin d) (Fin d) ℝ :=
      (1 / Real.sqrt 2) • Matrix.diagonal (fun i : Fin d ↦ (i : ℝ))
    have hsymG₀ : sym G₀ = Matrix.diagonal (fun i : Fin d ↦ (i : ℝ)) := by
      ext i j
      simp only [sym, G₀, Matrix.smul_apply, Matrix.add_apply, transpose_apply, diagonal_apply,
        smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]
        rw [Real.sq_sqrt (by norm_num)]; ring
      · simp [hij, Ne.symm hij]
    have hsep : (sym G₀).charpoly.Separable := by
      rw [hsymG₀, Matrix.charpoly_diagonal]
      refine Polynomial.separable_prod' (fun i _ j _ hij ↦ ?_)
        (fun _ _ ↦ Polynomial.separable_X_sub_C)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 _ (sub_ne_zero.mpr fun hEq ↦ hij (Fin.ext (Nat.cast_injective hEq))))
    intro h0
    have hne0 : (sym G₀).charpoly.discr ≠ 0 := (sym G₀).charpoly_monic.discr_ne_zero_iff.mpr hsep
    rw [← heval_Psym G₀, h0, map_zero] at hne0
    exact hne0 rfl
  rw [ae_iff, goeMeasure_def]
  have hmeas_compl : MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ | ¬ A.charpoly.Separable} :=
    isOpen_setOf_charpoly_separable.measurableSet.compl
  rw [Measure.map_apply (continuous_symmetrize d).measurable hmeas_compl]
  have hpre : sym ⁻¹' {A : Matrix (Fin d) (Fin d) ℝ | ¬ A.charpoly.Separable} =
      (fun G : Matrix (Fin d) (Fin d) ℝ ↦ fun p : Fin d × Fin d ↦ G p.1 p.2) ⁻¹'
        {x : Fin d × Fin d → ℝ | MvPolynomial.eval x Psym = 0} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← (sym G).charpoly_monic.discr_ne_zero_iff,
      not_not, heval_Psym G]
  rw [hpre, (measurePreserving_entry_stdGaussianMatrix d d).measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero Psym).nullMeasurableSet]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero
    (fun _ : Fin d × Fin d ↦ gaussianReal 0 1) Psym hPsym_ne

/-- Non-vacuity instantiation on the canonical GOE ensemble paired with an independent standard
Gaussian initial condition: `E[ICIS(A, x₀)²] → 0` as `d → ∞`. -/
theorem tendsto_integral_matrixIcis_sq_goe_gaussian :
    Tendsto (fun d : ℕ ↦
        ∫ p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ), (matrixIcis p.1 p.2) ^ 2
          ∂(goeMeasure d).prod (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))
      atTop (𝓝 0) := by
  let P : ∀ d, Measure (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) := fun d ↦
    (goeMeasure d).prod (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
  have : ∀ d, IsProbabilityMeasure (P d) := fun d ↦ inferInstance
  refine tendsto_integral_matrixIcis_sq_zero_of_bounded_coord_sq P (fun _ ↦ Prod.fst)
    (fun _ ↦ Prod.snd) (fun _ ↦ measurable_fst) (fun _ ↦ measurable_snd) ?_ ?_ ?_ ?_ ⟨1, ?_⟩
  · intro d
    have hmp := measurePreserving_fst (μ := goeMeasure d)
      (ν := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
    exact hmp.quasiMeasurePreserving.ae (ae_isSymm_goeMeasure d)
  · intro d T hT
    have hmp := measurePreserving_fst (μ := goeMeasure d)
      (ν := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
    have hconj : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ T * M * Tᵀ) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
    rw [show (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ T * p.1 * Tᵀ) =
        (fun M ↦ T * M * Tᵀ) ∘ Prod.fst from rfl,
      ← Measure.map_map hconj measurable_fst, hmp.map_eq, map_conj_orthogonal_goeMeasure hT]
  · intro d
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [P, Measure.map_fst_prod, Measure.map_snd_prod]
  · intro d i
    have hmp := (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).comp
      (measurePreserving_snd (μ := goeMeasure d) (ν := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))
    exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ (memLp_id_gaussianReal 2).integrable_sq)
  · intro d i
    have hmp := (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).comp
      (measurePreserving_snd (μ := goeMeasure d) (ν := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))
    change ∫ p, (fun x : ℝ ↦ x ^ 2) ((Function.eval i ∘ Prod.snd) p) ∂P d ≤ 1
    rw [← integral_map hmp.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hmp.map_eq]
    simpa using (integral_sq_gaussianReal 0 1).le

/-- Orthogonal conjugation preserves the trace of every matrix power:
`tr((T * H * Tᵀ)^k) = tr(H^k)` for all `T ∈ O(d)` and `k ∈ ℕ`. -/
theorem trace_conj_orthogonal_pow {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) (k : ℕ) :
    ((T * H * Tᵀ) ^ k).trace = (H ^ k).trace := by
  have hTTt : T * Tᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hT
  have hTtT : Tᵀ * T = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hT
  have hpow : (T * H * Tᵀ) ^ k = T * H ^ k * Tᵀ := by
    induction k with
    | zero => simp [hTTt]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc T * H ^ k * Tᵀ * (T * H * Tᵀ)
          = T * H ^ k * (Tᵀ * T) * H * Tᵀ := by simp only [Matrix.mul_assoc]
        _ = T * (H ^ k * H) * Tᵀ := by rw [hTtT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpow, Matrix.trace_mul_cycle, hTtT, Matrix.one_mul]

/-- Any density factoring through matrix-power traces `H ↦ φ(tr H, tr H², …, tr H^m)` is
invariant under orthogonal conjugation. -/
theorem conj_orthogonal_invariant_of_trace_factor {d m : ℕ} {α : Type*}
    (p : Matrix (Fin d) (Fin d) ℝ → α) (φ : (Fin m → ℝ) → α)
    (hfac : ∀ H, p H = φ (fun k : Fin m ↦ (H ^ (k.1 + 1)).trace))
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : p (T * H * Tᵀ) = p H := by
  rw [hfac, hfac]
  congr 1
  funext k
  exact trace_conj_orthogonal_pow H hT (k.1 + 1)

private lemma measurePreserving_conj_orthogonal_volume {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (fun H : Matrix (Fin d) (Fin d) ℝ ↦ T * H * Tᵀ) volume volume := by
  have hTTt : T * Tᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hT
  have hTtT : Tᵀ * T = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hT
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin d) (n := Fin d) (α := ℝ) 2
  have hmp_e : MeasurePreserving e volume volume :=
    TauCeti.volume_preserving_matrixVecMeasurableEquiv
  let L : EuclideanSpace ℝ (Fin d × Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) :=
    { toFun := fun v ↦ e (T * e.symm v * Tᵀ)
      invFun := fun v ↦ e (Tᵀ * e.symm v * T)
      left_inv := fun v ↦ by
        simp only [MeasurableEquiv.symm_apply_apply]
        have h : Tᵀ * (T * e.symm v * Tᵀ) * T = e.symm v := by
          calc Tᵀ * (T * e.symm v * Tᵀ) * T
              = (Tᵀ * T) * e.symm v * (Tᵀ * T) := by simp only [Matrix.mul_assoc]
            _ = e.symm v := by rw [hTtT, Matrix.one_mul, Matrix.mul_one]
        rw [h, MeasurableEquiv.apply_symm_apply]
      right_inv := fun v ↦ by
        simp only [MeasurableEquiv.symm_apply_apply]
        have h : T * (Tᵀ * e.symm v * T) * Tᵀ = e.symm v := by
          calc T * (Tᵀ * e.symm v * T) * Tᵀ
              = (T * Tᵀ) * e.symm v * (T * Tᵀ) := by simp only [Matrix.mul_assoc]
            _ = e.symm v := by rw [hTTt, Matrix.one_mul, Matrix.mul_one]
        rw [h, MeasurableEquiv.apply_symm_apply]
      map_add' := fun u v ↦ by
        have hadd : e.symm (u + v) = e.symm u + e.symm v := by
          ext i j; simp [e, TauCeti.matrixVecMeasurableEquiv_symm_apply]
        rw [hadd, Matrix.mul_add, Matrix.add_mul]
        ext ⟨j, i⟩; simp [e, TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec]
      map_smul' := fun c v ↦ by
        have hsmul : e.symm (c • v) = c • e.symm v := by
          ext i j; simp [e, TauCeti.matrixVecMeasurableEquiv_symm_apply]
        rw [hsmul, Matrix.mul_smul, Matrix.smul_mul]
        ext ⟨j, i⟩; simp [e, TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec]
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp only [Real.norm_eq_abs, sq_abs]
        let M : Matrix (Fin d) (Fin d) ℝ := e.symm v
        have hsum : ∀ N : Matrix (Fin d) (Fin d) ℝ,
            ∑ p : Fin d × Fin d, (e N).ofLp p ^ 2 = (Nᵀ * N).trace := fun N ↦ by
          rw [Fintype.sum_prod_type, Matrix.trace]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.diag_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [e, TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec, sq]
        have h1 : ∑ p : Fin d × Fin d, v.ofLp p ^ 2 = (Mᵀ * M).trace := by
          simpa [M] using hsum M
        change ∑ p : Fin d × Fin d, (e (T * M * Tᵀ)).ofLp p ^ 2 =
          ∑ p : Fin d × Fin d, v.ofLp p ^ 2
        rw [hsum (T * M * Tᵀ), h1]
        rw [transpose_mul, transpose_mul, transpose_transpose]
        calc (T * (Mᵀ * Tᵀ) * (T * M * Tᵀ)).trace
            = (T * (Mᵀ * (Tᵀ * T) * M) * Tᵀ).trace := by simp only [Matrix.mul_assoc]
          _ = (T * (Mᵀ * M) * Tᵀ).trace := by rw [hTtT, Matrix.mul_one]
          _ = (Tᵀ * T * (Mᵀ * M)).trace := by rw [Matrix.trace_mul_cycle]
          _ = (Mᵀ * M).trace := by rw [hTtT, Matrix.one_mul] }
  have hmp_L : MeasurePreserving L volume volume := L.measurePreserving
  have hcomp := ((hmp_e.symm e).comp hmp_L).comp hmp_e
  refine hcomp.congr
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable)
    (ae_of_all _ fun H ↦ ?_)
  simp [L]

/-- Weyl trace invariance for density measures: if `p : M_{d × d}(ℝ) → ℝ≥0∞` factors through the
traces `tr H, tr H², …, tr H^m`, then the Lebesgue density measure `volume.withDensity p` is
orthogonally invariant. -/
theorem map_conj_orthogonal_withDensity_of_trace_factor {d m : ℕ}
    (p : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞) (φ : (Fin m → ℝ) → ℝ≥0∞)
    (hfac : ∀ H, p H = φ (fun k : Fin m ↦ (H ^ (k.1 + 1)).trace))
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ((volume : Measure (Matrix (Fin d) (Fin d) ℝ)).withDensity p).map (fun H ↦ T * H * Tᵀ) =
      (volume : Measure (Matrix (Fin d) (Fin d) ℝ)).withDensity p := by
  let c : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun H ↦ T * H * Tᵀ
  let cInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun H ↦ Tᵀ * H * T
  have hTTt : T * Tᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hT
  have hTtT : Tᵀ * T = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hT
  have hc_meas : Measurable c :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hmp_c : MeasurePreserving c volume volume := measurePreserving_conj_orthogonal_volume hT
  ext s hs
  rw [Measure.map_apply hc_meas hs, withDensity_apply _ (hc_meas hs), withDensity_apply _ hs]
  have hp_inv : ∀ H, p (c H) = p H := conj_orthogonal_invariant_of_trace_factor p φ hfac hT
  have hlint : ∫⁻ H in c ⁻¹' s, p H ∂volume = ∫⁻ H in c ⁻¹' s, p (c H) ∂volume :=
    setLIntegral_congr_fun (hc_meas hs) fun H _ ↦ (hp_inv H).symm
  rw [hlint, ← hmp_c.setLIntegral_comp_preimage_emb
    ({ toFun := c, invFun := cInv
       left_inv := fun H ↦ by
         simp only [c, cInv]
         calc Tᵀ * (T * H * Tᵀ) * T = (Tᵀ * T) * H * (Tᵀ * T) := by simp only [Matrix.mul_assoc]
           _ = H := by rw [hTtT, Matrix.one_mul, Matrix.mul_one]
       right_inv := fun H ↦ by
         simp only [c, cInv]
         calc T * (Tᵀ * H * T) * Tᵀ = (T * Tᵀ) * H * (T * Tᵀ) := by simp only [Matrix.mul_assoc]
           _ = H := by rw [hTTt, Matrix.one_mul, Matrix.mul_one]
       measurable_toFun := hc_meas
       measurable_invFun :=
         ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable } :
      Matrix (Fin d) (Fin d) ℝ ≃ᵐ Matrix (Fin d) (Fin d) ℝ).measurableEmbedding p s]

end GOEAndWeyl

/-! ### 3. Asymmetric GinOE ICIS conjecture -/

section GinOEConjecture

universe u

/-- Conjectured high-dimensional $L^2$ vanishing of ICIS for asymmetric real Ginibre (GinOE)
random matrices paired with independent initial conditions having uniformly bounded coordinate
second moments: eventually `(matrixIcis (A d ω) (x₀ d ω)) ^ 2` is integrable and its expectation
converges to `0`. Stated as a `Prop` predicate rather than an axiom. -/
def GinOEIcisConjecture : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ d, MeasurableSpace (Ω d)]
    (P : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (P d)]
    (A : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ) (x₀ : ∀ d, Ω d → Fin d → ℝ),
    (∀ d, HasLaw (A d) (stdGaussianMatrix d d) (P d)) →
    (∀ d, Measurable (x₀ d)) →
    (∀ d, IndepFun (A d) (x₀ d) (P d)) →
    (∀ d (i : Fin d), Integrable (fun ω ↦ (x₀ d ω i) ^ 2) (P d)) →
    (∃ μ₂ : ℝ, ∀ d (i : Fin d), ∫ ω, (x₀ d ω i) ^ 2 ∂P d ≤ μ₂) →
    (∀ᶠ d in atTop, Integrable (fun ω ↦ (matrixIcis (A d ω) (x₀ d ω)) ^ 2) (P d)) ∧
      Tendsto (fun d : ℕ ↦ ∫ ω, (matrixIcis (A d ω) (x₀ d ω)) ^ 2 ∂P d) atTop (𝓝 0)

/-- Definitional unfolding of `GinOEIcisConjecture`. -/
theorem ginOEIcisConjecture_def :
    GinOEIcisConjecture.{u} =
      (∀ (Ω : ℕ → Type u) [∀ d, MeasurableSpace (Ω d)]
        (P : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (P d)]
        (A : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ) (x₀ : ∀ d, Ω d → Fin d → ℝ),
        (∀ d, HasLaw (A d) (stdGaussianMatrix d d) (P d)) →
        (∀ d, Measurable (x₀ d)) →
        (∀ d, IndepFun (A d) (x₀ d) (P d)) →
        (∀ d (i : Fin d), Integrable (fun ω ↦ (x₀ d ω i) ^ 2) (P d)) →
        (∃ μ₂ : ℝ, ∀ d (i : Fin d), ∫ ω, (x₀ d ω i) ^ 2 ∂P d ≤ μ₂) →
        (∀ᶠ d in atTop, Integrable (fun ω ↦ (matrixIcis (A d ω) (x₀ d ω)) ^ 2) (P d)) ∧
          Tendsto (fun d : ℕ ↦ ∫ ω, (matrixIcis (A d ω) (x₀ d ω)) ^ 2 ∂P d) atTop (𝓝 0)) := by rfl

@[simp] theorem ginOEIcisConjecture_iff :
    GinOEIcisConjecture.{u} ↔
      ∀ (Ω : ℕ → Type u) [∀ d, MeasurableSpace (Ω d)]
        (P : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (P d)]
        (A : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ) (x₀ : ∀ d, Ω d → Fin d → ℝ),
        (∀ d, HasLaw (A d) (stdGaussianMatrix d d) (P d)) →
        (∀ d, Measurable (x₀ d)) →
        (∀ d, IndepFun (A d) (x₀ d) (P d)) →
        (∀ d (i : Fin d), Integrable (fun ω ↦ (x₀ d ω i) ^ 2) (P d)) →
        (∃ μ₂ : ℝ, ∀ d (i : Fin d), ∫ ω, (x₀ d ω i) ^ 2 ∂P d ≤ μ₂) →
        (∀ᶠ d in atTop, Integrable (fun ω ↦ (matrixIcis (A d ω) (x₀ d ω)) ^ 2) (P d)) ∧
          Tendsto (fun d : ℕ ↦ ∫ ω, (matrixIcis (A d ω) (x₀ d ω)) ^ 2 ∂P d) atTop (𝓝 0) :=
  Iff.rfl

end GinOEConjecture

/-! ### 4. Concrete diagonal high-dimensional illustration (`d = 100`) -/

section DiagonalExample

/-- For a diagonal matrix `Matrix.diagonal c` with pairwise distinct diagonal entries `c`,
`matrixIcis (Matrix.diagonal c) x₀ = min_i |x₀ i|`. -/
theorem matrixIcis_diagonal_of_injective {d : ℕ} [NeZero d] {c : Fin d → ℝ}
    (hc : Function.Injective c) (x₀ : Fin d → ℝ) :
    matrixIcis (Matrix.diagonal c) x₀ =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ |x₀ i|) := by
  have hd0 : d + 2 * 0 = d := by omega
  let e0 := RealJordanDecomp.mkDimEquiv d 0 hd0
  have hJ : RealJordanDecomp.mkJordanMatrix d 0 hd0 c Fin.elim0 Fin.elim0 = Matrix.diagonal c := by
    ext r₁ r₂
    obtain ⟨x₁, rfl⟩ := e0.surjective r₁; obtain ⟨x₂, rfl⟩ := e0.surjective r₂
    rcases x₁ with i₁ | ⟨j₁, _⟩
    · rcases x₂ with i₂ | ⟨j₂, _⟩
      · have h1 : e0 (Sum.inl i₁) = i₁ := by ext; simp [e0]
        have h2 : e0 (Sum.inl i₂) = i₂ := by ext; simp [e0]
        rw [RealJordanDecomp.mkJordanMatrix_def, reindex_apply, submatrix_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, h1, h2]
      · exact Fin.elim0 j₂
    · exact Fin.elim0 j₁
  let D : RealJordanDecomp (Matrix.diagonal c) :=
    { kReal := d, kComplex := 0, dim_eq := hd0, realEig := c, complexRe := Fin.elim0,
      complexIm := Fin.elim0, Q := 1, isUnit_Q := isUnit_one,
      eq_conj := by simp [hJ] }
  have hsep : (Matrix.diagonal c).charpoly.Separable := by
    rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    exact hc
  have hQ : D.Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := by simp [D]
  simpa [D] using matrixIcis_eq_of_orthogonal_real hsep D rfl hQ x₀

/-- Mean of the standard half-normal distribution: `E|Z| = √(2 / π)` for `Z ~ N(0, 1)`. -/
theorem integral_abs_stdGaussianReal :
    (∫ x : ℝ, |x| ∂gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  simpa using integral_abs_gaussianReal (1 : ℝ≥0)

/-- Tight numerical bounds `0.79 < √(2 / π) < 0.80` on the standard half-normal mean. -/
theorem halfNormal_mean_bounds :
    (0.79 : ℝ) < Real.sqrt (2 / Real.pi) ∧ Real.sqrt (2 / Real.pi) < 0.80 := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ Real.pi_pos]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]; nlinarith

/-- Concrete high-dimensional sharpness illustration: for `d = 100`, `A = diag(0, 1, …, 99)`, and
`x₀ ~ N(0, I_100)`, `E[ICIS(A, x₀)] < 0.02` (far below the coordinate mean `√(2/π) > 0.79`). -/
theorem integral_matrixIcis_diagonal_fin100_lt :
    (∫ v : Fin 100 → ℝ, matrixIcis (Matrix.diagonal (fun i : Fin 100 ↦ (i : ℝ))) v
        ∂(Measure.pi fun _ : Fin 100 ↦ gaussianReal 0 1)) < 0.02 := by
  let μ : Measure (Fin 100 → ℝ) := Measure.pi fun _ : Fin 100 ↦ gaussianReal 0 1
  let f : (Fin 100 → ℝ) → ℝ := fun v ↦
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 100 ↦ |v i|)
  have hinj : Function.Injective (fun i : Fin 100 ↦ (i : ℝ)) :=
    fun i j h ↦ Fin.ext (Nat.cast_injective h)
  have hfeq : (fun v : Fin 100 → ℝ ↦
      matrixIcis (Matrix.diagonal (fun i : Fin 100 ↦ (i : ℝ))) v) = f :=
    funext fun v ↦ matrixIcis_diagonal_of_injective hinj v
  rw [hfeq]
  have hf_cont : Continuous f := by
    have h : f = Finset.univ.inf' Finset.univ_nonempty
        (fun (i : Fin 100) (v : Fin 100 → ℝ) ↦ |v i|) := by funext v; simp [f]
    rw [h]
    exact Continuous.finset_inf' Finset.univ_nonempty fun i _ ↦ (continuous_apply i).abs
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ Finset.le_inf' _ _ fun i _ ↦ abs_nonneg (v i)
  have hf_int : Integrable f μ := by
    have h0 : Integrable (fun v : Fin 100 → ℝ ↦ |v 0|) μ :=
      ((measurePreserving_eval (fun _ : Fin 100 ↦ gaussianReal 0 1) 0).integrable_comp
        continuous_abs.aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)
    exact h0.mono' hf_cont.aestronglyMeasurable (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn v)]
      exact Finset.inf'_le (fun i : Fin 100 ↦ |v i|) (Finset.mem_univ 0))
  let S : ℝ → ℝ := fun t ↦ (gaussianReal 0 1).real {y : ℝ | t < |y|}
  have hlayer := hf_int.integral_eq_integral_meas_lt (ae_of_all _ hf_nn)
  have htail : ∀ t : ℝ, μ.real {v : Fin 100 → ℝ | t < f v} = S t ^ 100 := fun t ↦ by
    have hset : {v : Fin 100 → ℝ | t < f v} = Set.univ.pi fun _ : Fin 100 ↦ {y : ℝ | t < |y|} := by
      ext v; simp [f]
    rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp [S, measureReal_def]
  have hS_int_val : ∫ t in Ioi (0 : ℝ), S t = Real.sqrt (2 / Real.pi) := by
    have hl1 := (integrable_abs_gaussianReal 0 1).integral_eq_integral_meas_lt
      (ae_of_all _ fun y ↦ abs_nonneg y)
    exact hl1.symm.trans integral_abs_stdGaussianReal
  have hS_intble : IntegrableOn S (Ioi 0) volume := by
    by_contra hnot
    have h0 : Real.sqrt (2 / Real.pi) = 0 := hS_int_val.symm.trans (integral_undef hnot)
    linarith [halfNormal_mean_bounds.1]
  have hsqrt_eq : (2 : ℝ) / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp
  have hS_le_of_le : ∀ {t : ℝ}, 0 ≤ t → t ≤ 0.2 → S t ≤ 1 - 0.75 * t := fun {t} ht0 ht2 ↦ by
    have hset_le : {y : ℝ | |y| ≤ t} = {y : ℝ | y ^ 2 ≤ t ^ 2} := by
      ext y; simp [sq_le_sq, abs_of_nonneg ht0]
    have hcompl : {y : ℝ | t < |y|} = {y : ℝ | |y| ≤ t}ᶜ := by ext y; simp
    have hm : MeasurableSet {y : ℝ | |y| ≤ t} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hb := (gaussianReal_sq_le_bounds (sq_nonneg t)).1
    rw [Real.sqrt_sq ht0, hsqrt_eq, ← hset_le] at hb
    have hexp_ge : (0.98 : ℝ) ≤ Real.exp (-t ^ 2 / 2) := by
      calc (0.98 : ℝ) = -0.02 + 1 := by norm_num
        _ ≤ Real.exp (-0.02) := Real.add_one_le_exp (-0.02)
        _ ≤ Real.exp (-t ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hge : 0.75 * t ≤ (gaussianReal 0 1).real {y : ℝ | |y| ≤ t} := by
      calc 0.75 * t ≤ 0.79 * t * 0.98 := by nlinarith
        _ ≤ Real.sqrt (2 / Real.pi) * t * Real.exp (-t ^ 2 / 2) := by
            have h1 : 0.79 * t ≤ Real.sqrt (2 / Real.pi) * t :=
              mul_le_mul_of_nonneg_right halfNormal_mean_bounds.1.le ht0
            exact mul_le_mul h1 hexp_ge (by norm_num) (by positivity)
        _ ≤ (gaussianReal 0 1).real {y : ℝ | |y| ≤ t} := hb
    have hSt_eq : S t = 1 - (gaussianReal 0 1).real {y : ℝ | |y| ≤ t} := by
      dsimp [S]; rw [hcompl, probReal_compl_eq_one_sub hm]
    linarith
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      S t ^ 100 ≤ Real.exp (-75 * t) + (0.85 : ℝ) ^ 99 * S t := fun t ht ↦ by
    have hS_nn : 0 ≤ S t := measureReal_nonneg
    rcases le_or_gt t 0.2 with ht2 | ht2
    · have hle : S t ≤ Real.exp (-(0.75 * t)) :=
        (hS_le_of_le (le_of_lt ht) ht2).trans (by linarith [Real.add_one_le_exp (-(0.75 * t))])
      refine (pow_le_pow_left₀ hS_nn hle 100).trans ?_
      rw [← Real.exp_nat_mul]
      push_cast
      rw [show (100 : ℝ) * -(0.75 * t) = -75 * t by ring]
      exact le_add_of_nonneg_right (by positivity)
    · have hS_le : S t ≤ 0.85 := by
        have hmono : S t ≤ S 0.2 := by
          dsimp [S]; exact measureReal_mono fun y (hy : t < |y|) ↦ ht2.trans hy
        exact hmono.trans (by linarith [hS_le_of_le (by norm_num : (0 : ℝ) ≤ 0.2) le_rfl])
      refine le_add_of_nonneg_of_le (Real.exp_nonneg _) ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS_nn hS_le 99) hS_nn
  have hexp_intble : IntegrableOn (fun t : ℝ ↦ Real.exp (-75 * t)) (Ioi 0) volume := by
    simpa using integrableOn_exp_mul_Ioi (a := -75) (by norm_num) 0
  have hexp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-75 * t) = 1 / 75 := by
    have h := integral_exp_mul_Ioi (a := -75) (by norm_num) 0
    simpa [div_eq_mul_inv] using h
  have hRHS_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-75 * t) + (0.85 : ℝ) ^ 99 * S t)
      (Ioi 0) volume := hexp_intble.add (hS_intble.const_mul _)
  have hS100_anti : Antitone (fun t : ℝ ↦ S t ^ 100) := fun a b hab ↦
    pow_le_pow_left₀ measureReal_nonneg
      (by dsimp [S]; exact measureReal_mono fun y (hy : b < |y|) ↦ hab.trans_lt hy) 100
  have hLHS_int : IntegrableOn (fun t : ℝ ↦ S t ^ 100) (Ioi 0) volume :=
    hRHS_int.mono' hS100_anti.measurable.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg measureReal_nonneg 100)]; exact hpt t ht)
  rw [hlayer]
  simp_rw [htail]
  calc ∫ t in Ioi (0 : ℝ), S t ^ 100
      ≤ ∫ t in Ioi (0 : ℝ), (Real.exp (-75 * t) + (0.85 : ℝ) ^ 99 * S t) :=
        setIntegral_mono_on hLHS_int hRHS_int measurableSet_Ioi hpt
    _ = 1 / 75 + (0.85 : ℝ) ^ 99 * Real.sqrt (2 / Real.pi) := by
        rw [integral_add hexp_intble (hS_intble.const_mul _), integral_const_mul,
          hexp_val, hS_int_val]
    _ < 1 / 75 + (0.85 : ℝ) ^ 99 * 0.80 := by
        have hpos : (0 : ℝ) < (0.85 : ℝ) ^ 99 := by positivity
        linarith [mul_lt_mul_of_pos_left halfNormal_mean_bounds.2 hpos]
    _ < 0.02 := by norm_num

end DiagonalExample

end Papers.arxiv_2103_05660
