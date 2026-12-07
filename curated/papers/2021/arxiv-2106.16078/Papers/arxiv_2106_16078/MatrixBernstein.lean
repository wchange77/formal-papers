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

public import PaperLib.Probability.Concentration.MatrixChernoff
public import PaperLib.Probability.RandomMatrix.Hermitization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2106_16078.MatrixPerturbation

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Rectangular Matrix Bernstein Inequality via Girko Hermitization

This module formalizes the rectangular Matrix Bernstein inequality (Lemma 3) and its empirical
sample-mean corollary (Corollary 2) from Appendix E of Yu Xing, Benjamin Gravell, Xingkang He,
Karl Henrik Johansson, and Tyler Summers, *Identification of Linear Systems with Multiplicative
Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`):

1. **Girko hermitization spectral reduction**: symmetry of `Matrix.hermitize A`, chiral grading
   symmetry `(-Matrix.hermitize A).lambdaMax = (Matrix.hermitize A).lambdaMax`, and exact
   identification `(Matrix.hermitize A).lambdaMax = ‖A‖` for real rectangular matrices `A`.
2. **Rectangular Matrix Bernstein inequality (Lemma 3)**: proved from the
   self-adjoint Lieb-concavity trace-MGF bound (`Matrix.integral_trace_exp_sum_sub_one_le`) applied
   to the Girko hermitizations `Matrix.hermitize (X i ω)`, giving both the standard denominator
   `2 * (v + b * t / 3)` form (`rect_matrix_bernstein_div`) and the paper's algebraically
   equivalent `-(3 / 2) * t ^ 2 / (3 * v + b * t)` form (`rect_matrix_bernstein`), including the
   degenerate variance boundary `v = 0` via continuity in `v' ↓ 0`.
3. **Empirical-average Matrix Bernstein corollary (Corollary 2)**:
   specialization to sample means `(s.card : ℝ)⁻¹ • ∑ i ∈ s, Y i ω` of mutually independent,
   centered, a.e.-bounded random matrices (`‖Y i ω‖ ≤ M`), yielding the tail bound
   `(Fintype.card d₁ + Fintype.card d₂) * exp (-(3 / 2) * (s.card * ε ^ 2) / (3 * M ^ 2 + M * ε))`.

## Main declarations

* `Papers.arxiv_2106_16078.isSymm_hermitize`,
  `Papers.arxiv_2106_16078.lambdaMax_neg_hermitize`,
  `Papers.arxiv_2106_16078.lambdaMax_hermitize_eq_l2_opNorm`.
* `Papers.arxiv_2106_16078.rect_matrix_bernstein_div`,
  `Papers.arxiv_2106_16078.rect_matrix_bernstein`,
  `Papers.arxiv_2106_16078.rect_matrix_bernstein_avg`.

## Source correspondence

* Appendix E (`arxiv.tex`, lines 1909–1949):
  - Lemma 3 (`\label{lem:bernstein}`, lines 1909–1915): `rect_matrix_bernstein_div`,
    `rect_matrix_bernstein`.
  - Corollary 2 (`\label{cor:bernstein}`, lines 1917–1949): `rect_matrix_bernstein_avg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

/-! ### 1. Girko Hermitization Spectral Reduction -/

section HermitizationReduction

/-- For every real rectangular matrix `A : Matrix d₁ d₂ ℝ`, its Girko hermitization
`Matrix.hermitize A` is symmetric. -/
theorem isSymm_hermitize {d₁ d₂ : Type*} (A : Matrix d₁ d₂ ℝ) :
    (PaperLib.Matrix.hermitize A).IsSymm :=
  isHermitian_iff_isSymm.mp (PaperLib.Matrix.isHermitian_hermitize A)

/-- Chiral symmetry equates the largest eigenvalue of `-Matrix.hermitize A` with that of
`Matrix.hermitize A`. -/
theorem lambdaMax_neg_hermitize {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (A : Matrix d₁ d₂ ℝ) :
    (-PaperLib.Matrix.hermitize A).lambdaMax = (PaperLib.Matrix.hermitize A).lambdaMax := by
  have hle (B : Matrix d₁ d₂ ℝ) :
      (-PaperLib.Matrix.hermitize B).lambdaMax ≤ (PaperLib.Matrix.hermitize B).lambdaMax := by
    by_cases hd : Nonempty (d₁ ⊕ d₂)
    · have : Nonempty (d₁ ⊕ d₂) := hd
      set t := (PaperLib.Matrix.hermitize B).lambdaMax
      have hBt :
          (t • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) - PaperLib.Matrix.hermitize B).PosSemidef :=
        Matrix.le_iff.mp (((isSymm_hermitize B).lambdaMax_le_iff_le_smul_one t).mp le_rfl)
      set J := PaperLib.Matrix.chiralGrading d₁ d₂ ℝ
      have hJ : Jᴴ = J := PaperLib.Matrix.isHermitian_chiralGrading d₁ d₂ ℝ
      have hconj :
          Jᴴ * (t • 1 - PaperLib.Matrix.hermitize B) * J =
            t • 1 - (-PaperLib.Matrix.hermitize B) := by
        calc Jᴴ * (t • 1 - PaperLib.Matrix.hermitize B) * J
            = t • (J * J) - J * PaperLib.Matrix.hermitize B * J := by
              rw [hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one]
          _ = t • 1 - (-PaperLib.Matrix.hermitize B) := by
              rw [PaperLib.Matrix.chiralGrading_mul_self,
                PaperLib.Matrix.chiralGrading_mul_hermitize_mul_chiralGrading]
      rw [((isSymm_hermitize B).neg.lambdaMax_le_iff_le_smul_one t), Matrix.le_iff, ← hconj]
      exact hBt.conjTranspose_mul_mul_same J
    · have : IsEmpty (d₁ ⊕ d₂) := not_nonempty_iff.mp hd
      simp
  refine le_antisymm (hle A) ?_
  simpa only [PaperLib.Matrix.hermitize_neg, neg_neg] using hle (-A)

/-- For every real rectangular matrix `A : Matrix d₁ d₂ ℝ`, the largest eigenvalue of its Girko
hermitization equals its Euclidean operator norm: `(Matrix.hermitize A).lambdaMax = ‖A‖`. -/
theorem lambdaMax_hermitize_eq_l2_opNorm {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (A : Matrix d₁ d₂ ℝ) :
    (PaperLib.Matrix.hermitize A).lambdaMax = ‖A‖ := by
  rw [← PaperLib.Matrix.l2_opNorm_hermitize A, (isSymm_hermitize A).l2_opNorm_eq_max_lambdaMax,
    lambdaMax_neg_hermitize, max_self]

end HermitizationReduction

/-! ### 2. Rectangular Matrix Bernstein Inequality and Empirical-Average Corollary -/

section RectangularMatrixBernstein

private lemma hermitize_finsetSum {d₁ d₂ ι : Type*} (s : Finset ι) (f : ι → Matrix d₁ d₂ ℝ) :
    PaperLib.Matrix.hermitize (∑ i ∈ s, f i) = ∑ i ∈ s, PaperLib.Matrix.hermitize (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [PaperLib.Matrix.hermitize_zero]
  | @insert a s' ha ih => rw [sum_insert ha, PaperLib.Matrix.hermitize_add, ih, sum_insert ha]

private lemma continuous_hermitize_real {d₁ d₂ : Type*} :
    Continuous (PaperLib.Matrix.hermitize : Matrix d₁ d₂ ℝ → Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  cases i <;> cases j
  · simpa [PaperLib.Matrix.hermitize_inl_inl] using continuous_const
  · simp only [PaperLib.Matrix.hermitize_inl_inr]
    exact (continuous_apply _).comp (continuous_apply _)
  · simp only [PaperLib.Matrix.hermitize_inr_inl, star_trivial]
    exact (continuous_apply _).comp (continuous_apply _)
  · simpa [PaperLib.Matrix.hermitize_inr_inr] using continuous_const

private lemma posSemidef_fromBlocks_diag {d₁ d₂ : Type*} [Finite d₁] [Finite d₂]
    {P : Matrix d₁ d₁ ℝ} {Q : Matrix d₂ d₂ ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P 0 0 Q).PosSemidef := by
  have := Fintype.ofFinite d₁
  have := Fintype.ofFinite d₂
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (IsHermitian.fromBlocks hP.isHermitian (by simp) hQ.isHermitian) fun w ↦ ?_
  have hdot : star w ⬝ᵥ (Matrix.fromBlocks P 0 0 Q) *ᵥ w =
      star (w ∘ Sum.inl) ⬝ᵥ P *ᵥ (w ∘ Sum.inl) +
        star (w ∘ Sum.inr) ⬝ᵥ Q *ᵥ (w ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec]
  rw [hdot]
  have h1 : 0 ≤ star (w ∘ Sum.inl) ⬝ᵥ P *ᵥ (w ∘ Sum.inl) := by
    simpa only [RCLike.re_to_real] using hP.re_dotProduct_nonneg (w ∘ Sum.inl)
  have h2 : 0 ≤ star (w ∘ Sum.inr) ⬝ᵥ Q *ᵥ (w ∘ Sum.inr) := by
    simpa only [RCLike.re_to_real] using hQ.re_dotProduct_nonneg (w ∘ Sum.inr)
  exact add_nonneg h1 h2

private lemma isSymm_le_smul_one_of_norm_le {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsSymm) {v : ℝ} (hv : ‖M‖ ≤ v) :
    M ≤ v • (1 : Matrix d d ℝ) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    exact (hM.lambdaMax_le_iff_le_smul_one v).mp (hM.lambdaMax_le_norm.trans hv)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    rw [Matrix.le_iff, Subsingleton.elim (v • (1 : Matrix d d ℝ) - M) 0]
    exact PosSemidef.zero

private lemma integrable_mul_transpose_self {d₁ d₂ Ω : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix d₁ d₂ ℝ} (hA_meas : AEMeasurable A μ) {b : ℝ}
    (hA_bdd : ∀ᵐ ω ∂μ, ‖A ω‖ ≤ b) :
    Integrable (fun ω ↦ A ω * (A ω)ᵀ) μ := by
  have hcont : Continuous fun M : Matrix d₁ d₂ ℝ ↦ M * Mᵀ :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  have hm : AEMeasurable (fun ω ↦ A ω * (A ω)ᵀ) μ :=
    hcont.measurable.comp_aemeasurable hA_meas
  refine Integrable.of_bound hm.aestronglyMeasurable (b ^ 2) ?_
  filter_upwards [hA_bdd] with ω hω
  rw [l2_opNorm_mul_transpose_self]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma integrable_transpose_mul_self {d₁ d₂ Ω : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₂] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix d₁ d₂ ℝ} (hA_meas : AEMeasurable A μ) {b : ℝ}
    (hA_bdd : ∀ᵐ ω ∂μ, ‖A ω‖ ≤ b) :
    Integrable (fun ω ↦ (A ω)ᵀ * A ω) μ := by
  have hcont : Continuous fun M : Matrix d₁ d₂ ℝ ↦ Mᵀ * M :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  have hm : AEMeasurable (fun ω ↦ (A ω)ᵀ * A ω) μ :=
    hcont.measurable.comp_aemeasurable hA_meas
  refine Integrable.of_bound hm.aestronglyMeasurable (b ^ 2) ?_
  filter_upwards [hA_bdd] with ω hω
  rw [l2_opNorm_transpose_mul_self]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma isSymm_sum_integral_gram₁ {d₁ d₂ ι Ω : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix d₁ d₂ ℝ} (s : Finset ι)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {b : ℝ}
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) :
    (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.IsSymm]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    refine IsSymm.add ?_ (ih fun i hi ↦ hX_bdd i (mem_insert_of_mem hi))
    have hint : Integrable (fun ω ↦ X a ω * (X a ω)ᵀ) μ :=
      integrable_mul_transpose_self (hX_meas a) (hX_bdd a (mem_insert_self a s'))
    let T : Matrix d₁ d₁ ℝ →L[ℝ] Matrix d₁ d₁ ℝ := LinearMap.toContinuousLinearMap
      { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
    change T (∫ ω, X a ω * (X a ω)ᵀ ∂μ) = ∫ ω, X a ω * (X a ω)ᵀ ∂μ
    rw [(T.integral_comp_comm hint).symm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ isSymm_mul_transpose_self (X a ω))

private lemma isSymm_sum_integral_gram₂ {d₁ d₂ ι Ω : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₂] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix d₁ d₂ ℝ} (s : Finset ι)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {b : ℝ}
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) :
    (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ).IsSymm := by
  classical
  have h := isSymm_sum_integral_gram₁ (X := fun i ω ↦ (X i ω)ᵀ) s
    (fun i ↦ continuous_id.matrix_transpose.measurable.comp_aemeasurable (hX_meas i))
    (b := b) (fun i hi ↦ by
      filter_upwards [hX_bdd i hi] with ω hω; rwa [l2_opNorm_transpose])
  simpa only [transpose_transpose] using h

private lemma sum_integral_hermitize_sq_le_smul_one {d₁ d₂ ι Ω : Type*} [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → Matrix d₁ d₂ ℝ} {s : Finset ι}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {b : ℝ}
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) {v : ℝ}
    (hv₁ : ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ‖ ≤ v)
    (hv₂ : ‖∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ‖ ≤ v) :
    ∑ i ∈ s, ∫ ω, (PaperLib.Matrix.hermitize (X i ω)) ^ 2 ∂μ ≤
      v • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) := by
  let F₁ : Matrix d₁ d₁ ℝ →L[ℝ] Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun P ↦ Matrix.fromBlocks P 0 0 0
        map_add' := fun P₁ P₂ ↦ by simp [Matrix.fromBlocks_add]
        map_smul' := fun c P ↦ by simp [Matrix.fromBlocks_smul] }
  let F₂ : Matrix d₂ d₂ ℝ →L[ℝ] Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Q ↦ Matrix.fromBlocks 0 0 0 Q
        map_add' := fun Q₁ Q₂ ↦ by simp [Matrix.fromBlocks_add]
        map_smul' := fun c Q ↦ by simp [Matrix.fromBlocks_smul] }
  have hterm (i : ι) (hi : i ∈ s) :
      ∫ ω, (PaperLib.Matrix.hermitize (X i ω)) ^ 2 ∂μ =
        F₁ (∫ ω, X i ω * (X i ω)ᵀ ∂μ) + F₂ (∫ ω, (X i ω)ᵀ * X i ω ∂μ) := by
    have h1 : Integrable (fun ω ↦ X i ω * (X i ω)ᵀ) μ :=
      integrable_mul_transpose_self (hX_meas i) (hX_bdd i hi)
    have h2 : Integrable (fun ω ↦ (X i ω)ᵀ * X i ω) μ :=
      integrable_transpose_mul_self (hX_meas i) (hX_bdd i hi)
    have hsq : (fun ω ↦ (PaperLib.Matrix.hermitize (X i ω)) ^ 2) =
        fun ω ↦ F₁ (X i ω * (X i ω)ᵀ) + F₂ ((X i ω)ᵀ * X i ω) := by
      funext ω
      rw [PaperLib.Matrix.hermitize_sq (X i ω)]
      simp only [F₁, F₂, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_add, add_zero, zero_add]
    rw [hsq, integral_add (F₁.integrable_comp h1) (F₂.integrable_comp h2),
      F₁.integral_comp_comm h1, F₂.integral_comp_comm h2]
  have hsum : ∑ i ∈ s, ∫ ω, (PaperLib.Matrix.hermitize (X i ω)) ^ 2 ∂μ =
      Matrix.fromBlocks (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ) 0 0
        (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ) := by
    calc ∑ i ∈ s, ∫ ω, (PaperLib.Matrix.hermitize (X i ω)) ^ 2 ∂μ
        = ∑ i ∈ s, (F₁ (∫ ω, X i ω * (X i ω)ᵀ ∂μ) + F₂ (∫ ω, (X i ω)ᵀ * X i ω ∂μ)) :=
          Finset.sum_congr rfl hterm
      _ = (∑ i ∈ s, F₁ (∫ ω, X i ω * (X i ω)ᵀ ∂μ)) +
            ∑ i ∈ s, F₂ (∫ ω, (X i ω)ᵀ * X i ω ∂μ) :=
          Finset.sum_add_distrib
      _ = F₁ (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ) +
            F₂ (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ) := by
          rw [← map_sum F₁, ← map_sum F₂]
      _ = Matrix.fromBlocks (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ) 0 0
            (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ) := by
          change Matrix.fromBlocks _ 0 0 0 + Matrix.fromBlocks 0 0 0 _ = _
          simp only [Matrix.fromBlocks_add, add_zero, zero_add]
  rw [hsum, Matrix.le_iff]
  have hdiff : v • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) -
      Matrix.fromBlocks (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ) 0 0
        (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ) =
      Matrix.fromBlocks (v • 1 - ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ) 0 0
        (v • 1 - ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  rw [hdiff]
  exact posSemidef_fromBlocks_diag
    (Matrix.le_iff.mp (isSymm_le_smul_one_of_norm_le
      (isSymm_sum_integral_gram₁ s hX_meas hX_bdd) hv₁))
    (Matrix.le_iff.mp (isSymm_le_smul_one_of_norm_le
      (isSymm_sum_integral_gram₂ s hX_meas hX_bdd) hv₂))

private lemma cfc_real_exp_eq_exp_sum {D : Type*} [Fintype D] [DecidableEq D]
    {A : Matrix D D ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix D D ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma trace_exp_smul_eq_sum_eigenvalues {D : Type*} [Fintype D] [DecidableEq D]
    {A : Matrix D D ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (exp (c • A)).trace = ∑ i : D, Real.exp (c * hA.eigenvalues i) := by
  have hcA : (c • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [← cfc_real_exp_eq_exp_sum hcA,
    ← cfc_comp_smul c Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  rfl

private lemma exp_mul_le_trace_exp_of_lambdaMax_ge_local {D : Type*} [Fintype D] [DecidableEq D]
    [Nonempty D] {A : Matrix D D ℝ} (hA : A.IsHermitian) {θ t : ℝ} (hθ : 0 ≤ θ)
    (ht : t ≤ A.lambdaMax) :
    Real.exp (θ * t) ≤ (exp (θ • A)).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_smul_eq_sum_eigenvalues hA θ]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ ht) hθ)).trans
    (single_le_sum (f := fun i : D ↦ Real.exp (θ * hA.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀))

private lemma continuous_exp_matrix_local {D : Type*} [Fintype D] [DecidableEq D] :
    Continuous (exp : Matrix D D ℝ → Matrix D D ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix D D ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix D D ℝ) := .restrictScalars ℚ ℝ (Matrix D D ℝ)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_isSymm_local {D : Type*} [Fintype D] [DecidableEq D]
    {A : Matrix D D ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix D D ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← cfc_real_exp_eq_exp_sum hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

/-- **Rectangular Matrix Bernstein inequality** (`-t ^ 2 / (2 * (v + b * t / 3))` form,
with `0 ≤ v` and `0 < t`): for mutually independent, centered, a.e.-bounded rectangular random
matrices `X : ι → Ω → Matrix d₁ d₂ ℝ` (`‖X i ω‖ ≤ b` a.e. for `i ∈ s`, `0 < b`) with row and column
variance norms bounded by `v ≥ 0`, and any `t > 0`,
`μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
  (Fintype.card d₁ + Fintype.card d₂ : ℝ) * Real.exp (-t ^ 2 / (2 * (v + b * t / 3)))`. -/
theorem rect_matrix_bernstein_div {d₁ d₂ ι Ω : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix d₁ d₂ ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) {b : ℝ} (hb : 0 < b)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) {v : ℝ} (hv : 0 ≤ v)
    (hv₁ : ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ‖ ≤ v)
    (hv₂ : ‖∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ‖ ≤ v)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      (Fintype.card d₁ + Fintype.card d₂ : ℝ) * Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
  by_cases hd : Nonempty (d₁ ⊕ d₂)
  · have : Nonempty (d₁ ⊕ d₂) := hd
    have hcore : ∀ v' : ℝ, 0 < v' → v ≤ v' →
        μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
          (Fintype.card d₁ + Fintype.card d₂ : ℝ) *
            Real.exp (-t ^ 2 / (2 * (v' + b * t / 3))) := by
      intro v' hv' hvv'
      set Z : ι → Ω → Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ := fun i ω ↦ PaperLib.Matrix.hermitize (X i ω)
      have hZ_ind : iIndepFun Z μ :=
        hX_ind.comp (fun _ ↦ PaperLib.Matrix.hermitize)
          (fun _ ↦ continuous_hermitize_real.measurable)
      have hZ_meas (i : ι) : AEMeasurable (Z i) μ :=
        continuous_hermitize_real.measurable.comp_aemeasurable (hX_meas i)
      have hZ_symm (i : ι) (_hi : i ∈ s) : ∀ᵐ ω ∂μ, (Z i ω).IsSymm :=
        Filter.Eventually.of_forall fun ω ↦ isSymm_hermitize (X i ω)
      have hZ_mean (i : ι) (hi : i ∈ s) : ∫ ω, Z i ω ∂μ = 0 := by
        let H : Matrix d₁ d₂ ℝ →L[ℝ] Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ :=
          LinearMap.toContinuousLinearMap
            { toFun := PaperLib.Matrix.hermitize
              map_add' := PaperLib.Matrix.hermitize_add
              map_smul' := PaperLib.Matrix.hermitize_real_smul }
        have hint : Integrable (X i) μ :=
          Integrable.of_bound (hX_meas i).aestronglyMeasurable b (hX_bdd i hi)
        change ∫ ω, H (X i ω) ∂μ = 0
        rw [H.integral_comp_comm hint, hX_mean i hi, map_zero]
      have hZ_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b := by
        filter_upwards [hX_bdd i hi] with ω hω
        rwa [PaperLib.Matrix.l2_opNorm_hermitize]
      have hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤
          v' • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) :=
        sum_integral_hermitize_sq_le_smul_one hX_meas hX_bdd (hv₁.trans hvv') (hv₂.trans hvv')
      set denom : ℝ := v' + b * t / 3
      have hdenom : 0 < denom := by positivity
      set θ : ℝ := t / denom
      have hθ : 0 ≤ θ := div_nonneg ht.le hdenom.le
      have hθb : θ * b < 3 := by
        rw [show θ * b = t * b / denom by simp [θ, div_mul_eq_mul_div], div_lt_iff₀ hdenom]
        simp only [denom]; linarith
      set g : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
      have hmgf : ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω) - 1).trace ∂μ ≤
          (exp (g • (v' • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ))) - 1).trace :=
        Matrix.integral_trace_exp_sum_sub_one_le hZ_ind hZ_meas hZ_symm hZ_mean hZ_bdd
          hV_le hθ hθb
      have hsum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
        have hXm : ∀ t₀ : Finset ι, AEMeasurable (fun ω ↦ ∑ i ∈ t₀, X i ω) μ := by
          intro t₀
          classical
          induction t₀ using Finset.induction with
          | empty => exact aemeasurable_const
          | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hX_meas a).add ih
        have hrew :
            (fun ω ↦ ∑ i ∈ s, Z i ω) = fun ω ↦ PaperLib.Matrix.hermitize (∑ i ∈ s, X i ω) := by
          funext ω
          exact (hermitize_finsetSum s (fun i ↦ X i ω)).symm
        rw [hrew]
        exact continuous_hermitize_real.measurable.comp_aemeasurable (hXm s)
      have htr_cont : Continuous fun M : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ ↦ (exp (θ • M)).trace :=
        ((continuous_exp_matrix_local (D := d₁ ⊕ d₂)).comp (continuous_const_smul θ)).matrix_trace
      have hint_exp : Integrable (fun ω ↦ (exp (θ • ∑ i ∈ s, Z i ω)).trace) μ := by
        refine Integrable.of_bound
          (htr_cont.measurable.comp_aemeasurable hsum_meas).aestronglyMeasurable
          ((Fintype.card (d₁ ⊕ d₂) : ℝ) * Real.exp (θ * ((s.card : ℝ) * b))) ?_
        filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ_bdd] with ω hω
        have hsymm : (θ • ∑ i ∈ s, Z i ω).IsSymm := by
          rw [← hermitize_finsetSum]
          exact (isSymm_hermitize _).smul θ
        have hnorm : ‖θ • ∑ i ∈ s, Z i ω‖ ≤ θ * ((s.card : ℝ) * b) := by
          rw [norm_smul, Real.norm_of_nonneg hθ]
          exact mul_le_mul_of_nonneg_left
            ((norm_sum_le s fun i ↦ Z i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp)))
            hθ
        exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_exp_le_of_isSymm_local hsymm hnorm)
            (Nat.cast_nonneg _))
      have hrhs : (exp (g • (v' • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ))) - 1).trace ≤
          (Fintype.card (d₁ ⊕ d₂) : ℝ) * (Real.exp (g * v') - 1) := by
        rw [smul_smul]
        have h1 := Matrix.PosDef.one.posSemidef.trace_exp_smul_sub_one_le
          (d := d₁ ⊕ d₂) (g * v')
        rwa [Matrix.intrinsicDim_one, ← Matrix.PosDef.one.posSemidef.lambdaMax_eq_norm,
          Matrix.lambdaMax_one, mul_one] at h1
      have hint_le : ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ ≤
          (Fintype.card d₁ + Fintype.card d₂ : ℝ) * Real.exp (g * v') := by
        have hsub_eq : ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω) - 1).trace ∂μ =
            (∫ ω, (exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ) - (Fintype.card (d₁ ⊕ d₂) : ℝ) := by
          simp_rw [Matrix.trace_sub, Matrix.trace_one]
          rw [integral_sub hint_exp (integrable_const _), integral_const, probReal_univ, one_smul]
        have hcard_sum : (Fintype.card (d₁ ⊕ d₂) : ℝ) =
            (Fintype.card d₁ + Fintype.card d₂ : ℝ) := by
          exact_mod_cast Fintype.card_sum
        have hcomb := hmgf.trans hrhs
        rw [hsub_eq, hcard_sum] at hcomb
        linarith
      have hmarkov : Real.exp (θ * t) * μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
          ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ := by
        have hsub : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ⊆
            {ω | Real.exp (θ * t) ≤ (exp (θ • ∑ i ∈ s, Z i ω)).trace} := by
          intro ω hω
          change t ≤ ‖∑ i ∈ s, X i ω‖ at hω
          rw [← lambdaMax_hermitize_eq_l2_opNorm (∑ i ∈ s, X i ω), hermitize_finsetSum] at hω
          have hH : (∑ i ∈ s, Z i ω).IsHermitian := by
            rw [← hermitize_finsetSum]
            exact PaperLib.Matrix.isHermitian_hermitize _
          exact exp_mul_le_trace_exp_of_lambdaMax_ge_local hH hθ hω
        refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans ?_
        refine mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω ↦ ?_)
          hint_exp (Real.exp (θ * t))
        have hH : (∑ i ∈ s, Z i ω).IsHermitian := by
          rw [← hermitize_finsetSum]
          exact PaperLib.Matrix.isHermitian_hermitize _
        rw [trace_exp_smul_eq_sum_eigenvalues hH θ]
        exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le
      have hdiv := (le_div_iff₀' (Real.exp_pos (θ * t))).mpr (hmarkov.trans hint_le)
      refine hdiv.trans_eq ?_
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      have h1sub : 1 - θ * b / 3 = v' / denom := by
        simp only [θ, denom]; field_simp [hdenom.ne']; ring
      have hgv : g * v' = t ^ 2 / (2 * denom) := by
        simp only [g, h1sub, θ]; field_simp [hdenom.ne', hv'.ne']
      have hθt : θ * t = t ^ 2 / denom := by
        simp only [θ]; ring
      rw [hgv, hθt]
      field_simp [hdenom.ne']
      ring
    rcases hv.eq_or_lt with rfl | hv_pos
    · have hseq : ∀ n : ℕ, μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
          (Fintype.card d₁ + Fintype.card d₂ : ℝ) *
            Real.exp (-t ^ 2 / (2 * (((n : ℝ) + 1)⁻¹ + b * t / 3))) := fun n ↦
        hcore ((n : ℝ) + 1)⁻¹ (by positivity) (by positivity)
      have htend : Filter.Tendsto (fun n : ℕ ↦
          (Fintype.card d₁ + Fintype.card d₂ : ℝ) *
            Real.exp (-t ^ 2 / (2 * (((n : ℝ) + 1)⁻¹ + b * t / 3))))
          Filter.atTop
          (nhds ((Fintype.card d₁ + Fintype.card d₂ : ℝ) *
            Real.exp (-t ^ 2 / (2 * (0 + b * t / 3))))) := by
        refine Filter.Tendsto.const_mul _ (Real.continuous_exp.tendsto _ |>.comp ?_)
        refine Filter.Tendsto.div tendsto_const_nhds ?_ (by positivity)
        exact tendsto_const_nhds.mul
          ((tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1
            tendsto_natCast_atTop_atTop)).add tendsto_const_nhds)
      exact ge_of_tendsto' htend hseq
    · exact hcore v hv_pos le_rfl
  · have : IsEmpty (d₁ ⊕ d₂) := not_nonempty_iff.mp hd
    have : IsEmpty d₁ := Function.isEmpty (Sum.inl : d₁ → d₁ ⊕ d₂)
    have h0 : ∀ ω, ∑ i ∈ s, X i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    have hempty : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = ∅ := by
      ext ω; simp [h0 ω, not_le.mpr ht]
    rw [hempty, measureReal_empty]
    positivity

/-- **Rectangular Matrix Bernstein inequality (Lemma 3)**: for mutually independent, centered,
a.e.-bounded rectangular random matrices `X : ι → Ω → Matrix d₁ d₂ ℝ` (`‖X i ω‖ ≤ b` a.e. for
`i ∈ s`, `0 < b`) with row and column variance norms bounded by `v ≥ 0`, and any `t > 0`,
`μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
  (Fintype.card d₁ + Fintype.card d₂ : ℝ) * Real.exp (-(3 / 2 : ℝ) * t ^ 2 / (3 * v + b * t))`. -/
theorem rect_matrix_bernstein {d₁ d₂ ι Ω : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix d₁ d₂ ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) {b : ℝ} (hb : 0 < b)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) {v : ℝ} (hv : 0 ≤ v)
    (hv₁ : ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ‖ ≤ v)
    (hv₂ : ‖∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ‖ ≤ v)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      (Fintype.card d₁ + Fintype.card d₂ : ℝ) *
        Real.exp (-(3 / 2 : ℝ) * t ^ 2 / (3 * v + b * t)) := by
  refine (rect_matrix_bernstein_div hX_ind hX_meas hX_mean hb hX_bdd hv hv₁ hv₂ ht).trans_eq ?_
  congr 2
  have h1 : 2 * (v + b * t / 3) ≠ 0 := by positivity
  have h2 : 3 * v + b * t ≠ 0 := by positivity
  field_simp [h1, h2]

/-- **Empirical-average Rectangular Matrix Bernstein inequality (Corollary 2)**: for mutually
independent, centered, a.e.-bounded rectangular random matrices `Y : ι → Ω → Matrix d₁ d₂ ℝ`
(`‖Y i ω‖ ≤ M` a.e. for `i ∈ s`, `0 < M`) indexed by a nonempty finite set `s`, and any `ε > 0`,
`μ.real {ω | ε ≤ ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, Y i ω‖} ≤
  (Fintype.card d₁ + Fintype.card d₂ : ℝ) *
    Real.exp (-(3 / 2 : ℝ) * ((s.card : ℝ) * ε ^ 2) / (3 * M ^ 2 + M * ε))`. -/
theorem rect_matrix_bernstein_avg {d₁ d₂ ι Ω : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₂] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d₁ d₂ ℝ}
    (hY_ind : iIndepFun Y μ) (hY_meas : ∀ i, AEMeasurable (Y i) μ) {s : Finset ι}
    (hs : s.Nonempty) (hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0) {M : ℝ} (hM : 0 < M)
    (hY_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, Y i ω‖} ≤
      (Fintype.card d₁ + Fintype.card d₂ : ℝ) *
        Real.exp (-(3 / 2 : ℝ) * ((s.card : ℝ) * ε ^ 2) / (3 * M ^ 2 + M * ε)) := by
  classical
  set N : ℝ := (s.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hs.card_pos
  set X : ι → Ω → Matrix d₁ d₂ ℝ := fun i ω ↦ N⁻¹ • Y i ω
  have hX_ind : iIndepFun X μ :=
    hY_ind.comp (fun _ A ↦ N⁻¹ • A) (fun _ ↦ measurable_const_smul N⁻¹)
  have hX_meas (i : ι) : AEMeasurable (X i) μ := (hY_meas i).const_smul N⁻¹
  have hX_mean (i : ι) (hi : i ∈ s) : ∫ ω, X i ω ∂μ = 0 := by
    change ∫ ω, N⁻¹ • Y i ω ∂μ = 0
    rw [integral_smul, hY_mean i hi, smul_zero]
  have hX_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M / N := by
    filter_upwards [hY_bdd i hi] with ω hω
    rw [div_eq_inv_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    exact mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hN_pos.le)
  have hv₁ : ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ‖ ≤ M ^ 2 / N := by
    calc ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ‖
        ≤ ∑ i ∈ s, ‖∫ ω, X i ω * (X i ω)ᵀ ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, (M / N) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hbnd : ∀ᵐ ω ∂μ, ‖X i ω * (X i ω)ᵀ‖ ≤ (M / N) ^ 2 := by
            filter_upwards [hX_bdd i hi] with ω hω
            rw [l2_opNorm_mul_transpose_self]
            exact pow_le_pow_left₀ (norm_nonneg _) hω 2
          simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbnd
      _ = M ^ 2 / N := by
          rw [Finset.sum_const, nsmul_eq_mul]
          change N * (M / N) ^ 2 = M ^ 2 / N
          field_simp [hN_pos.ne']
  have hv₂ : ‖∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ‖ ≤ M ^ 2 / N := by
    calc ‖∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ‖
        ≤ ∑ i ∈ s, ‖∫ ω, (X i ω)ᵀ * X i ω ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, (M / N) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hbnd : ∀ᵐ ω ∂μ, ‖(X i ω)ᵀ * X i ω‖ ≤ (M / N) ^ 2 := by
            filter_upwards [hX_bdd i hi] with ω hω
            rw [l2_opNorm_transpose_mul_self]
            exact pow_le_pow_left₀ (norm_nonneg _) hω 2
          simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbnd
      _ = M ^ 2 / N := by
          rw [Finset.sum_const, nsmul_eq_mul]
          change N * (M / N) ^ 2 = M ^ 2 / N
          field_simp [hN_pos.ne']
  have hsum_eq (ω : Ω) : N⁻¹ • ∑ i ∈ s, Y i ω = ∑ i ∈ s, X i ω := Finset.smul_sum
  change μ.real {ω | ε ≤ ‖N⁻¹ • ∑ i ∈ s, Y i ω‖} ≤
    (Fintype.card d₁ + Fintype.card d₂ : ℝ) *
      Real.exp (-(3 / 2 : ℝ) * (N * ε ^ 2) / (3 * M ^ 2 + M * ε))
  simp_rw [hsum_eq]
  refine (rect_matrix_bernstein hX_ind hX_meas hX_mean (div_pos hM hN_pos) hX_bdd
    (by positivity) hv₁ hv₂ hε).trans_eq ?_
  congr 2
  have h1 : 3 * (M ^ 2 / N) + M / N * ε ≠ 0 := by positivity
  have h2 : 3 * M ^ 2 + M * ε ≠ 0 := by positivity
  field_simp [hN_pos.ne', h1, h2]

end RectangularMatrixBernstein

end Papers.arxiv_2106_16078
