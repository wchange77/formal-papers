module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengying Zhu, Jinchi Chen, Weiguo Gao,
   "Blind super-resolution of point sources via fast iterative hard thresholding",
   arXiv:2109.11414 (v3), https://arxiv.org/abs/2109.11414. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import PaperLib.Probability.RandomMatrix.Hermitization
public import Papers.arxiv_2109_11414.HankelLift
public import TauCeti.Analysis.Matrix.Realify

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex Matrix Bernstein Inequalities and Statistical Sensing Assumptions

This module formalizes the complex Hermitian and rectangular Matrix Bernstein inequalities, the
standing isotropic bounded sensing and Hankel incoherence assumptions, and shared Gram/tail
concentration helpers for `arXiv:2109.11414v3`:

1. **Complex Hermitian and Rectangular Matrix Bernstein inequalities**:
   - Exact Euclidean operator-norm preservation `l2_opNorm_realify` under `Matrix.realify`.
   - Complex Hermitian Matrix Bernstein inequality `complex_hermitian_matrix_bernstein_norm` with
     dimension prefactor `4 * Fintype.card d` via `Matrix.realify` and
     `Matrix.matrix_bernstein_norm_of_pos`.
   - Complex Rectangular Matrix Bernstein inequalities `complex_rect_matrix_bernstein_norm` and
     `complex_rect_matrix_bernstein_norm_of_norm_le` with prefactor
     `4 * (Fintype.card m + Fintype.card n)` via Girko hermitization `Matrix.hermitize`.
2. **Isotropic bounded sensing and Hankel incoherence**:
   - Standing sensing model `IsIsotropicBoundedSensing` and lower bound
     `one_le_mu0_of_isIsotropicBoundedSensing` (`1 ≤ μ₀`).
   - Hankel singular-vector incoherence `IsHankelIncoherent` and lower bound
     `one_le_mu1_of_isHankelIncoherent` (`1 ≤ μ₁`).

## Main declarations

- `Papers.arxiv_2109_11414.l2_opNorm_realify`
- `Papers.arxiv_2109_11414.complex_hermitian_matrix_bernstein_norm`
- `Papers.arxiv_2109_11414.complex_rect_matrix_bernstein_norm`
- `Papers.arxiv_2109_11414.complex_rect_matrix_bernstein_norm_of_norm_le`
- `Papers.arxiv_2109_11414.IsIsotropicBoundedSensing`,
  `Papers.arxiv_2109_11414.isIsotropicBoundedSensing_def`,
  `Papers.arxiv_2109_11414.one_le_mu0_of_isIsotropicBoundedSensing`
- `Papers.arxiv_2109_11414.IsHankelIncoherent`,
  `Papers.arxiv_2109_11414.isHankelIncoherent_def`,
  `Papers.arxiv_2109_11414.one_le_mu1_of_isHankelIncoherent`

## Source correspondence

- `main.tex` (`arXiv:2109.11414v3`):
  - Section 3, Assumption 3.1: `IsIsotropicBoundedSensing`,
    `one_le_mu0_of_isIsotropicBoundedSensing`.
  - Section 3, Assumption 3.2: `IsHankelIncoherent`,
    `one_le_mu1_of_isHankelIncoherent`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_11414

section Helpers

private lemma mul_star_self_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, mul_star_self_re]

private lemma re_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

private lemma re_star_dotProduct_self {d : Type*} [Fintype d] (z : d → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i : d, ‖z i‖ ^ 2 := by
  simp only [dotProduct, re_finsetSum, Pi.star_apply, star_mul_self_re]

/-- A finite sum of continuous functions is continuous. -/
lemma continuous_finsetSum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_matrix_entry {m n R : Type*} [TopologicalSpace R] (i : m) (j : n) :
    Continuous (fun A : Matrix m n R ↦ A i j) :=
  (continuous_apply j).comp (continuous_apply i : Continuous (fun A : m → n → R ↦ A i))

private lemma continuous_ofLp_euclidean {s : ℕ} :
    Continuous (WithLp.ofLp : EuclideanSpace ℂ (Fin s) → (Fin s → ℂ)) :=
  continuous_pi fun ℓ ↦ PiLp.continuous_apply 2 (fun _ ↦ ℂ) ℓ

private lemma one_sub_vecMulVec_mulVec_apply {s : ℕ} (b u : Fin s → ℂ) (ℓ : Fin s) :
    ((1 - Matrix.vecMulVec b (star b)) *ᵥ u) ℓ = u ℓ - (∑ j : Fin s, star (b j) * u j) * b ℓ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Continuity of `v ↦ (1 - v vᴴ) u` on `EuclideanSpace ℂ (Fin s)`. -/
lemma continuous_one_sub_vecMulVec_mulVec {s : ℕ} (u : Fin s → ℂ) :
    Continuous (fun v : EuclideanSpace ℂ (Fin s) ↦
      (1 - Matrix.vecMulVec v.ofLp (star v.ofLp)) *ᵥ u) := by
  refine continuous_pi fun ℓ ↦ ?_
  simp_rw [one_sub_vecMulVec_mulVec_apply]
  refine continuous_const.sub (Continuous.mul ?_
    ((continuous_apply ℓ).comp continuous_ofLp_euclidean))
  exact continuous_finsetSum _ fun j _ ↦
    (continuous_star.comp ((continuous_apply j).comp continuous_ofLp_euclidean)).mul
      continuous_const

end Helpers

/-! ### 1. Complex Hermitian and Rectangular Matrix Bernstein Inequalities -/

section ComplexMatrixBernstein

private lemma norm_complexToRealEuclidean {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖TauCeti.complexToRealEuclidean ι z‖ = ‖WithLp.toLp 2 z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  simp only [TauCeti.complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
    Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Realification preserves the Euclidean (`ℓ²`) operator norm for arbitrary rectangular complex
matrices, including empty index types. -/
theorem l2_opNorm_realify {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ‖A.realify‖ = ‖A‖ := by
  classical
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    let z : n → ℂ := (TauCeti.complexToRealEuclidean n).symm x
    have hx : TauCeti.complexToRealEuclidean n z = x :=
      (TauCeti.complexToRealEuclidean n).apply_symm_apply x
    change ‖A.realify.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖
    rw [← hx, ← TauCeti.complexToRealEuclidean_mulVec A z,
      norm_complexToRealEuclidean, norm_complexToRealEuclidean]
    exact A.l2_opNorm_mulVec (WithLp.toLp 2 z)
  · rw [Matrix.l2_opNorm_def A]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A.realify) fun v ↦ ?_
    change ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A.realify‖ * ‖v‖
    rw [← norm_complexToRealEuclidean, TauCeti.complexToRealEuclidean_mulVec A v.ofLp]
    have hv : ‖TauCeti.complexToRealEuclidean n v.ofLp‖ = ‖v‖ := by
      simpa using norm_complexToRealEuclidean v.ofLp
    rw [← hv, Matrix.l2_opNorm_def A.realify]
    exact ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A.realify).le_opNorm _

private lemma continuous_realify {m n : Type*} :
    Continuous (Matrix.realify : Matrix m n ℂ → Matrix (m ⊕ m) (n ⊕ n) ℝ) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  rcases p with i | i <;> rcases q with j | j <;> simp only [Matrix.realify_apply_inl_inl,
    Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
    RCLike.re_to_complex, RCLike.im_to_complex]
  · exact Complex.continuous_re.comp (continuous_matrix_entry i j)
  · exact (Complex.continuous_im.comp (continuous_matrix_entry i j)).neg
  · exact Complex.continuous_im.comp (continuous_matrix_entry i j)
  · exact Complex.continuous_re.comp (continuous_matrix_entry i j)

private lemma continuous_hermitize {m n : Type*} :
    Continuous (PaperLib.Matrix.hermitize : Matrix m n ℂ → Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  rcases p with i | i <;> rcases q with j | j
  · simp [PaperLib.Matrix.hermitize_inl_inl, continuous_const]
  · simpa [PaperLib.Matrix.hermitize_inl_inr] using continuous_matrix_entry (R := ℂ) i j
  · simp only [PaperLib.Matrix.hermitize_inr_inl]
    exact continuous_star.comp (continuous_matrix_entry (R := ℂ) j i)
  · simp [PaperLib.Matrix.hermitize_inr_inr, continuous_const]

private lemma integral_realify {m n Ω : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix m n ℂ} (hf : Integrable f μ) :
    ∫ ω, (f ω).realify ∂μ = (∫ ω, f ω ∂μ).realify := by
  let T : Matrix m n ℂ →L[ℝ] Matrix (m ⊕ m) (n ⊕ n) ℝ :=
    { toFun := Matrix.realify
      map_add' := Matrix.realify_add
      map_smul' := fun r A ↦ Matrix.realify_smul r A
      cont := continuous_realify }
  exact T.integral_comp_comm hf

private lemma integral_hermitize {m n Ω : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix m n ℂ} (hf : Integrable f μ) :
    ∫ ω, PaperLib.Matrix.hermitize (f ω) ∂μ = PaperLib.Matrix.hermitize (∫ ω, f ω ∂μ) := by
  let T : Matrix m n ℂ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    { toFun := PaperLib.Matrix.hermitize
      map_add' := PaperLib.Matrix.hermitize_add
      map_smul' := fun r A ↦ PaperLib.Matrix.hermitize_real_smul r A
      cont := continuous_hermitize }
  exact T.integral_comp_comm hf

private lemma integral_fromBlocks_diag {m n Ω : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix m m ℂ} {g : Ω → Matrix n n ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ ω, Matrix.fromBlocks (f ω) 0 0 (g ω) ∂μ =
      Matrix.fromBlocks (∫ ω, f ω ∂μ) 0 0 (∫ ω, g ω ∂μ) := by
  have hcont : Continuous (fun p : Matrix m m ℂ × Matrix n n ℂ ↦
      Matrix.fromBlocks p.1 0 0 p.2) := by
    refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
    rcases r with i | i <;> rcases c with j | j
    · simp only [Matrix.fromBlocks_apply₁₁]
      exact (continuous_matrix_entry (R := ℂ) i j).comp continuous_fst
    · simp [continuous_const]
    · simp [continuous_const]
    · simp only [Matrix.fromBlocks_apply₂₂]
      exact (continuous_matrix_entry (R := ℂ) i j).comp continuous_snd
  let T : Matrix m m ℂ × Matrix n n ℂ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    { toFun := fun p ↦ Matrix.fromBlocks p.1 0 0 p.2
      map_add' := fun p q ↦ by simp [Matrix.fromBlocks_add]
      map_smul' := fun r p ↦ by simp [Matrix.fromBlocks_smul]
      cont := hcont }
  have h1 := T.integral_comp_comm (hf.prodMk hg)
  have hfst : (∫ ω, (f ω, g ω) ∂μ).1 = ∫ ω, f ω ∂μ :=
    ((ContinuousLinearMap.fst ℝ (Matrix m m ℂ) (Matrix n n ℂ)).integral_comp_comm
      (hf.prodMk hg)).symm
  have hsnd : (∫ ω, (f ω, g ω) ∂μ).2 = ∫ ω, g ω ∂μ :=
    ((ContinuousLinearMap.snd ℝ (Matrix m m ℂ) (Matrix n n ℂ)).integral_comp_comm
      (hf.prodMk hg)).symm
  have hpair : ∫ ω, (f ω, g ω) ∂μ = (∫ ω, f ω ∂μ, ∫ ω, g ω ∂μ) := Prod.ext hfst hsnd
  simpa only [T, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hpair] using h1

private lemma isHermitian_integral_complex {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix d d ℂ} (hf : Integrable f μ)
    (hherm : ∀ᵐ ω ∂μ, (f ω).IsHermitian) :
    (∫ ω, f ω ∂μ).IsHermitian := by
  have hcont : Continuous (Matrix.conjTranspose : Matrix d d ℂ → Matrix d d ℂ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.conjTranspose_apply]
    exact continuous_star.comp (continuous_matrix_entry (R := ℂ) j i)
  let T : Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by simp [Matrix.conjTranspose_smul]
      cont := hcont }
  change (∫ ω, f ω ∂μ)ᴴ = ∫ ω, f ω ∂μ
  rw [show (∫ ω, f ω ∂μ)ᴴ = T (∫ ω, f ω ∂μ) from rfl, ← T.integral_comp_comm hf]
  exact integral_congr_ae hherm

private lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {P : Matrix m m ℂ} {Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P 0 0 Q).PosSemidef := by
  have _ := Fintype.ofFinite m
  have _ := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.fromBlocks hP.isHermitian (by simp) hQ.isHermitian) fun z ↦ ?_
  have hquad : star z ⬝ᵥ Matrix.fromBlocks P 0 0 Q *ᵥ z =
      star (z ∘ Sum.inl) ⬝ᵥ P *ᵥ (z ∘ Sum.inl) + star (z ∘ Sum.inr) ⬝ᵥ Q *ᵥ (z ∘ Sum.inr) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, Function.comp_apply]
  rw [hquad]
  exact add_nonneg (hP.dotProduct_mulVec_nonneg _) (hQ.dotProduct_mulVec_nonneg _)

private lemma l2_opNorm_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (V₁ : Matrix m m ℂ) (V₂ : Matrix n n ℂ) :
    ‖Matrix.fromBlocks V₁ 0 0 V₂‖ = max ‖V₁‖ ‖V₂‖ := by
  have hc : 0 ≤ max ‖V₁‖ ‖V₂‖ := le_max_of_le_left (norm_nonneg V₁)
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg w))).mp ?_
    let u : EuclideanSpace ℂ m := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
    let v : EuclideanSpace ℂ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
    have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, u, v, Function.comp_apply]
    have happly :
        ((Matrix.toEuclideanLin (Matrix.fromBlocks V₁ 0 0 V₂)) w).ofLp =
          Sum.elim (V₁ *ᵥ u.ofLp) (V₂ *ᵥ v.ofLp) := by
      ext (i | j) <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, u, v]
    have hnorm_sq :
        ‖(Matrix.toEuclideanLin (Matrix.fromBlocks V₁ 0 0 V₂)) w‖ ^ 2 =
          ‖WithLp.toLp 2 (V₁ *ᵥ u.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (V₂ *ᵥ v.ofLp)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, happly, Fintype.sum_sum_type]
      simp [PiLp.norm_sq_eq_of_L2]
    have hu : ‖WithLp.toLp 2 (V₁ *ᵥ u.ofLp)‖ ^ 2 ≤ max ‖V₁‖ ‖V₂‖ ^ 2 * ‖u‖ ^ 2 := by
      calc ‖WithLp.toLp 2 (V₁ *ᵥ u.ofLp)‖ ^ 2
          ≤ (‖V₁‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (V₁.l2_opNorm_mulVec u) 2
        _ = ‖V₁‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
        _ ≤ max ‖V₁‖ ‖V₂‖ ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)
    have hv : ‖WithLp.toLp 2 (V₂ *ᵥ v.ofLp)‖ ^ 2 ≤ max ‖V₁‖ ‖V₂‖ ^ 2 * ‖v‖ ^ 2 := by
      calc ‖WithLp.toLp 2 (V₂ *ᵥ v.ofLp)‖ ^ 2
          ≤ (‖V₂‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (V₂.l2_opNorm_mulVec v) 2
        _ = ‖V₂‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
        _ ≤ max ‖V₁‖ ‖V₂‖ ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) (sq_nonneg _)
    change ‖(Matrix.toEuclideanLin (Matrix.fromBlocks V₁ 0 0 V₂)) w‖ ^ 2 ≤
      (max ‖V₁‖ ‖V₂‖ * ‖w‖) ^ 2
    rw [hnorm_sq, mul_pow, hw_sq]
    linarith
  · refine max_le ?_ ?_
    · rw [Matrix.l2_opNorm_def V₁]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
      let w : EuclideanSpace ℂ (m ⊕ n) := WithLp.toLp 2 (Sum.elim u.ofLp (0 : n → ℂ))
      have hw : ‖w‖ = ‖u‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, w]
      have hmul :
          ((Matrix.toEuclideanLin (Matrix.fromBlocks V₁ 0 0 V₂)) w).ofLp =
            Sum.elim (V₁ *ᵥ u.ofLp) (0 : n → ℂ) := by
        ext (i | j) <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, w]
      have hnorm :
          ‖(Matrix.toEuclideanLin (Matrix.fromBlocks V₁ 0 0 V₂)) w‖ =
            ‖WithLp.toLp 2 (V₁ *ᵥ u.ofLp)‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, hmul, Fintype.sum_sum_type]
        simp [PiLp.norm_sq_eq_of_L2]
      change ‖WithLp.toLp 2 (V₁ *ᵥ u.ofLp)‖ ≤ ‖Matrix.fromBlocks V₁ 0 0 V₂‖ * ‖u‖
      rw [← hnorm, ← hw]
      exact (Matrix.fromBlocks V₁ 0 0 V₂).l2_opNorm_mulVec w
    · rw [Matrix.l2_opNorm_def V₂]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      let w : EuclideanSpace ℂ (m ⊕ n) := WithLp.toLp 2 (Sum.elim (0 : m → ℂ) v.ofLp)
      have hw : ‖w‖ = ‖v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, w]
      have hmul :
          ((Matrix.toEuclideanLin (Matrix.fromBlocks V₁ 0 0 V₂)) w).ofLp =
            Sum.elim (0 : m → ℂ) (V₂ *ᵥ v.ofLp) := by
        ext (i | j) <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, w]
      have hnorm :
          ‖(Matrix.toEuclideanLin (Matrix.fromBlocks V₁ 0 0 V₂)) w‖ =
            ‖WithLp.toLp 2 (V₂ *ᵥ v.ofLp)‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, hmul, Fintype.sum_sum_type]
        simp [PiLp.norm_sq_eq_of_L2]
      change ‖WithLp.toLp 2 (V₂ *ᵥ v.ofLp)‖ ≤ ‖Matrix.fromBlocks V₁ 0 0 V₂‖ * ‖v‖
      rw [← hnorm, ← hw]
      exact (Matrix.fromBlocks V₁ 0 0 V₂).l2_opNorm_mulVec w

private lemma realify_sub {m n : Type*} (A B : Matrix m n ℂ) :
    (A - B).realify = A.realify - B.realify := by
  rw [sub_eq_add_neg, Matrix.realify_add, Matrix.realify_neg, ← sub_eq_add_neg]

private lemma realify_finsetSum {m n ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) :
    (∑ i ∈ s, f i).realify = ∑ i ∈ s, (f i).realify := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.realify_add, ih]

private lemma hermitize_finsetSum {m n ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) :
    PaperLib.Matrix.hermitize (∑ i ∈ s, f i) = ∑ i ∈ s, PaperLib.Matrix.hermitize (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [PaperLib.Matrix.hermitize_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PaperLib.Matrix.hermitize_add, ih]

private lemma fromBlocks_diag_finsetSum {m n ι : Type*} (s : Finset ι)
    (f : ι → Matrix m m ℂ) (g : ι → Matrix n n ℂ) :
    Matrix.fromBlocks (∑ i ∈ s, f i) 0 0 (∑ i ∈ s, g i) =
      ∑ i ∈ s, Matrix.fromBlocks (f i) 0 0 (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
      Matrix.fromBlocks_add]
    simp

private lemma posSemidef_le_smul_one_of_norm_le {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) {v : ℝ} (hnorm : ‖A‖ ≤ v) :
    A ≤ (v : ℂ) • (1 : Matrix d d ℂ) := by
  rw [Matrix.le_iff, ← Matrix.posSemidef_realify_iff]
  have hreal_eq :
      ((v : ℂ) • (1 : Matrix d d ℂ) - A).realify =
        v • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) - A.realify := by
    rw [realify_sub]
    congr 1
    have h1 : ((v : ℂ) • (1 : Matrix d d ℂ)).realify = (v • (1 : Matrix d d ℂ)).realify := by
      ext i j
      simp [Matrix.one_apply]
    rw [h1, Matrix.realify_smul, Matrix.realify_one]
  rw [hreal_eq, ← Matrix.le_iff]
  by_cases hd : Nonempty d
  · have _ : Nonempty (d ⊕ d) := hd.map Sum.inl
    rw [← hA.isSymm_realify.lambdaMax_le_iff_le_smul_one]
    exact hA.isSymm_realify.lambdaMax_le_norm.trans ((l2_opNorm_realify A).trans_le hnorm)
  · have : IsEmpty (d ⊕ d) := by
      rw [isEmpty_sum]
      exact ⟨not_nonempty_iff.mp hd, not_nonempty_iff.mp hd⟩
    rw [Subsingleton.elim A.realify (v • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ))]

/-- **Complex Hermitian Matrix Bernstein inequality**: for independent centered bounded a.e.
Hermitian random matrices `Z i` (`i ∈ s`) with variance sum dominated in the Loewner order by
`V`, the two-sided Euclidean operator-norm tail probability at threshold `t > 0` is bounded with
dimension prefactor `4 * Fintype.card d`. -/
theorem complex_hermitian_matrix_bernstein_norm {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d ℂ} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d ℂ} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      4 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  let Zr : ι → Ω → Matrix (d ⊕ d) (d ⊕ d) ℝ := fun i ω ↦ (Z i ω).realify
  have hZr_ind : iIndepFun Zr μ :=
    hZ_ind.comp (fun _ A ↦ A.realify) (fun _ ↦ continuous_realify.measurable)
  have hZr_meas : ∀ i, AEMeasurable (Zr i) μ := fun i ↦
    continuous_realify.measurable.comp_aemeasurable (hZ_meas i)
  have hZr_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Zr i ω).IsSymm := fun i hi ↦ by
    filter_upwards [hZ_herm i hi] with ω hω
    exact hω.isSymm_realify
  have hZ_int : ∀ i ∈ s, Integrable (Z i) μ := fun i hi ↦
    Integrable.of_bound (hZ_meas i).aestronglyMeasurable M (hZ_bdd i hi)
  have hZr_mean : ∀ i ∈ s, ∫ ω, Zr i ω ∂μ = 0 := fun i hi ↦ by
    simp only [Zr, integral_realify (hZ_int i hi), hZ_mean i hi, Matrix.realify_zero]
  have hZr_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Zr i ω‖ ≤ M := fun i hi ↦ by
    filter_upwards [hZ_bdd i hi] with ω hω
    simpa only [Zr, l2_opNorm_realify] using hω
  have hZsq_int : ∀ i ∈ s, Integrable (fun ω ↦ (Z i ω) ^ 2) μ := fun i hi ↦
    Integrable.of_bound ((hZ_meas i).pow_const 2).aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hZ_bdd i hi] with ω hω
      exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have hZr_var : ∑ i ∈ s, ∫ ω, (Zr i ω) ^ 2 ∂μ ≤ V.realify := by
    have hsum_eq : ∑ i ∈ s, ∫ ω, (Zr i ω) ^ 2 ∂μ = (∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ).realify := by
      have hterm : ∀ i ∈ s, ∫ ω, (Zr i ω) ^ 2 ∂μ = (∫ ω, (Z i ω) ^ 2 ∂μ).realify := by
        intro i hi
        have hsq : ∀ ω, (Zr i ω) ^ 2 = ((Z i ω) ^ 2).realify := fun ω ↦ by
          simp [Zr, sq, Matrix.realify_mul]
        simp_rw [hsq]
        exact integral_realify (hZsq_int i hi)
      rw [Finset.sum_congr rfl hterm, ← realify_finsetSum]
    rw [hsum_eq, Matrix.le_iff, ← realify_sub, Matrix.posSemidef_realify_iff]
    exact Matrix.le_iff.mp hV_le
  have hbound := Matrix.matrix_bernstein_norm_of_pos hZr_ind hZr_meas hM hZr_symm hZr_mean
    hZr_bdd hZr_var ht
  have hevent : {ω | t ≤ ‖∑ i ∈ s, Zr i ω‖} = {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} := by
    ext ω
    have hsum : ∑ i ∈ s, Zr i ω = (∑ i ∈ s, Z i ω).realify :=
      (realify_finsetSum s (fun i ↦ Z i ω)).symm
    change (t ≤ ‖∑ i ∈ s, Zr i ω‖) ↔ (t ≤ ‖∑ i ∈ s, Z i ω‖)
    rw [hsum, l2_opNorm_realify]
  have hcard : 2 * (Fintype.card (d ⊕ d) : ℝ) = 4 * (Fintype.card d : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add]
    ring
  rwa [hevent, hcard, l2_opNorm_realify] at hbound

/-- Continuity of `A ↦ A * Aᴴ` on complex matrices. -/
lemma continuous_mul_conjTranspose {m n : Type*} [Fintype n] :
    Continuous (fun A : Matrix m n ℂ ↦ A * Aᴴ) := by
  refine continuous_pi fun i ↦ continuous_pi fun i' ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  fun_prop

/-- Continuity of `A ↦ Aᴴ * A` on complex matrices. -/
lemma continuous_conjTranspose_mul {m n : Type*} [Fintype m] :
    Continuous (fun A : Matrix m n ℂ ↦ Aᴴ * A) := by
  refine continuous_pi fun j ↦ continuous_pi fun j' ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  fun_prop

private lemma isHermitian_finsetSum_complex {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℂ}
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.isHermitian_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma l2_opNorm_real_smul_one_le {d : Type*} [Fintype d] [DecidableEq d]
    {v : ℝ} (hv : 0 ≤ v) :
    ‖(v : ℂ) • (1 : Matrix d d ℂ)‖ ≤ v := by
  rw [norm_smul, Complex.norm_of_nonneg hv]
  exact mul_le_of_le_one_right hv Matrix.l2_opNorm_one_le

/-- Euclidean operator norm of `(v : ℂ) • 1` on a nonempty index type equals `v` for `0 ≤ v`. -/
lemma l2_opNorm_real_smul_one_eq_of_nonempty {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {v : ℝ} (hv : 0 ≤ v) :
    ‖(v : ℂ) • (1 : Matrix d d ℂ)‖ = v := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have h1 : ‖(1 : Matrix d d ℂ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le (by
      simp)
  rw [norm_smul, Complex.norm_of_nonneg hv, h1, mul_one]

/-- **Complex Rectangular Matrix Bernstein inequality (Loewner variance form)**: for independent
centered bounded rectangular random matrices `X i` (`i ∈ s`) with row and column Gram variance
sums dominated by `V₁` and `V₂`, the two-sided Euclidean operator-norm tail probability at
threshold `t > 0` is bounded with prefactor `4 * (Fintype.card m + Fintype.card n)`. -/
theorem complex_rect_matrix_bernstein_norm {m n ι Ω : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix m n ℂ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix m m ℂ} {V₂ : Matrix n n ℂ}
    (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ ≤ V₁)
    (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ ≤ V₂)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      4 * (Fintype.card m + Fintype.card n : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := by
  let Z : ι → Ω → Matrix (m ⊕ n) (m ⊕ n) ℂ := fun i ω ↦ PaperLib.Matrix.hermitize (X i ω)
  have hZ_ind : iIndepFun Z μ :=
    hX_ind.comp (fun _ A ↦ PaperLib.Matrix.hermitize A) (fun _ ↦ continuous_hermitize.measurable)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦
    continuous_hermitize.measurable.comp_aemeasurable (hX_meas i)
  have hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian := fun i _ ↦
    Filter.Eventually.of_forall fun ω ↦ PaperLib.Matrix.isHermitian_hermitize (X i ω)
  have hX_int : ∀ i ∈ s, Integrable (X i) μ := fun i hi ↦
    Integrable.of_bound (hX_meas i).aestronglyMeasurable M (hX_bdd i hi)
  have hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0 := fun i hi ↦ by
    dsimp only [Z]
    rw [integral_hermitize (hX_int i hi), hX_mean i hi, PaperLib.Matrix.hermitize_zero]
  have hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M := fun i hi ↦ by
    filter_upwards [hX_bdd i hi] with ω hω
    simpa only [Z, PaperLib.Matrix.l2_opNorm_hermitize] using hω
  have hgram₁_int : ∀ i ∈ s, Integrable (fun ω ↦ X i ω * (X i ω)ᴴ) μ := fun i hi ↦
    Integrable.of_bound
      (continuous_mul_conjTranspose.measurable.comp_aemeasurable (hX_meas i)).aestronglyMeasurable
      (M * M) (by
        filter_upwards [hX_bdd i hi] with ω hω
        calc ‖X i ω * (X i ω)ᴴ‖
            ≤ ‖X i ω‖ * ‖(X i ω)ᴴ‖ := Matrix.l2_opNorm_mul _ _
          _ = ‖X i ω‖ * ‖X i ω‖ := by rw [Matrix.l2_opNorm_conjTranspose]
          _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM)
  have hgram₂_int : ∀ i ∈ s, Integrable (fun ω ↦ (X i ω)ᴴ * X i ω) μ := fun i hi ↦
    Integrable.of_bound
      (continuous_conjTranspose_mul.measurable.comp_aemeasurable (hX_meas i)).aestronglyMeasurable
      (M * M) (by
        filter_upwards [hX_bdd i hi] with ω hω
        calc ‖(X i ω)ᴴ * X i ω‖
            ≤ ‖(X i ω)ᴴ‖ * ‖X i ω‖ := Matrix.l2_opNorm_mul _ _
          _ = ‖X i ω‖ * ‖X i ω‖ := by rw [Matrix.l2_opNorm_conjTranspose]
          _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM)
  let V : Matrix (m ⊕ n) (m ⊕ n) ℂ := Matrix.fromBlocks V₁ 0 0 V₂
  have hZ_var : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    have hterm : ∀ i ∈ s,
        ∫ ω, (Z i ω) ^ 2 ∂μ =
          Matrix.fromBlocks (∫ ω, X i ω * (X i ω)ᴴ ∂μ) 0 0 (∫ ω, (X i ω)ᴴ * X i ω ∂μ) := by
      intro i hi
      simp_rw [show ∀ ω, (Z i ω) ^ 2 =
          Matrix.fromBlocks (X i ω * (X i ω)ᴴ) 0 0 ((X i ω)ᴴ * X i ω) from
        fun ω ↦ PaperLib.Matrix.hermitize_sq (X i ω)]
      exact integral_fromBlocks_diag (hgram₁_int i hi) (hgram₂_int i hi)
    have hsum :
        ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ =
          Matrix.fromBlocks (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ) 0 0
            (∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ) := by
      rw [Finset.sum_congr rfl hterm, fromBlocks_diag_finsetSum]
    rw [hsum, Matrix.le_iff]
    have hsub :
        V - Matrix.fromBlocks (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ) 0 0
          (∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ) =
        Matrix.fromBlocks (V₁ - ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ) 0 0
          (V₂ - ∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ) := by
      simp [V, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    rw [hsub]
    exact posSemidef_fromBlocks_diag (Matrix.le_iff.mp hV₁) (Matrix.le_iff.mp hV₂)
  have hbound := complex_hermitian_matrix_bernstein_norm hZ_ind hZ_meas hM hZ_herm hZ_mean
    hZ_bdd hZ_var ht
  have hevent : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = {ω | t ≤ ‖∑ i ∈ s, X i ω‖} := by
    ext ω
    have hsum : ∑ i ∈ s, Z i ω = PaperLib.Matrix.hermitize (∑ i ∈ s, X i ω) :=
      (hermitize_finsetSum s (fun i ↦ X i ω)).symm
    simp [hsum, PaperLib.Matrix.l2_opNorm_hermitize]
  have hcard : 4 * (Fintype.card (m ⊕ n) : ℝ) = 4 * (Fintype.card m + Fintype.card n : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add]
  have hVnorm : ‖V‖ = max ‖V₁‖ ‖V₂‖ := l2_opNorm_fromBlocks_diag V₁ V₂
  rwa [hevent, hcard, hVnorm] at hbound

/-- **Complex Rectangular Matrix Bernstein inequality (scalar variance form)**: specialization of
`complex_rect_matrix_bernstein_norm` when both row and column Gram variance sums have Euclidean
operator norm at most `v ≥ 0`. -/
theorem complex_rect_matrix_bernstein_norm_of_norm_le {m n ι Ω : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix m n ℂ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι} {M v : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    (hV₁ : ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ‖ ≤ v)
    (hV₂ : ‖∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ‖ ≤ v)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      4 * (Fintype.card m + Fintype.card n : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
  by_cases hmn : Nonempty m ∨ Nonempty n
  · have hgram₁_int : ∀ i ∈ s, Integrable (fun ω ↦ X i ω * (X i ω)ᴴ) μ := fun i hi ↦
      Integrable.of_bound
        (continuous_mul_conjTranspose.measurable.comp_aemeasurable (hX_meas i)).aestronglyMeasurable
        (M * M) (by
          filter_upwards [hX_bdd i hi] with ω hω
          calc ‖X i ω * (X i ω)ᴴ‖
              ≤ ‖X i ω‖ * ‖(X i ω)ᴴ‖ := Matrix.l2_opNorm_mul _ _
            _ = ‖X i ω‖ * ‖X i ω‖ := by rw [Matrix.l2_opNorm_conjTranspose]
            _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM)
    have hgram₂_int : ∀ i ∈ s, Integrable (fun ω ↦ (X i ω)ᴴ * X i ω) μ := fun i hi ↦
      Integrable.of_bound
        (continuous_conjTranspose_mul.measurable.comp_aemeasurable (hX_meas i)).aestronglyMeasurable
        (M * M) (by
          filter_upwards [hX_bdd i hi] with ω hω
          calc ‖(X i ω)ᴴ * X i ω‖
              ≤ ‖(X i ω)ᴴ‖ * ‖X i ω‖ := Matrix.l2_opNorm_mul _ _
            _ = ‖X i ω‖ * ‖X i ω‖ := by rw [Matrix.l2_opNorm_conjTranspose]
            _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM)
    have hherm₁ : (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᴴ ∂μ).IsHermitian :=
      isHermitian_finsetSum_complex fun i hi ↦
        isHermitian_integral_complex (hgram₁_int i hi)
          (Filter.Eventually.of_forall fun ω ↦ Matrix.isHermitian_mul_conjTranspose_self _)
    have hherm₂ : (∑ i ∈ s, ∫ ω, (X i ω)ᴴ * X i ω ∂μ).IsHermitian :=
      isHermitian_finsetSum_complex fun i hi ↦
        isHermitian_integral_complex (hgram₂_int i hi)
          (Filter.Eventually.of_forall fun ω ↦ Matrix.isHermitian_conjTranspose_mul_self _)
    have hbound := complex_rect_matrix_bernstein_norm hX_ind hX_meas hM hX_mean hX_bdd
      (posSemidef_le_smul_one_of_norm_le hherm₁ hV₁)
      (posSemidef_le_smul_one_of_norm_le hherm₂ hV₂) ht
    have hmax : max ‖(v : ℂ) • (1 : Matrix m m ℂ)‖ ‖(v : ℂ) • (1 : Matrix n n ℂ)‖ = v := by
      rcases hmn with hm | hn
      · exact le_antisymm
          (max_le (l2_opNorm_real_smul_one_le hv) (l2_opNorm_real_smul_one_le hv))
          ((l2_opNorm_real_smul_one_eq_of_nonempty hv).symm.trans_le (le_max_left _ _))
      · exact le_antisymm
          (max_le (l2_opNorm_real_smul_one_le hv) (l2_opNorm_real_smul_one_le hv))
          ((l2_opNorm_real_smul_one_eq_of_nonempty hv).symm.trans_le (le_max_right _ _))
    rwa [hmax] at hbound
  · push Not at hmn
    rcases hmn with ⟨hm_empty, hn_empty⟩
    have hemp : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h0 : ∑ i ∈ s, X i ω = 0 := Subsingleton.elim _ _
      simpa [h0] using ht
    simp [hemp]

end ComplexMatrixBernstein

/-! ### 2. Isotropic Bounded Sensing and Hankel Incoherence -/

section Assumptions

/-- Standing statistical model for the sensing vectors `B j : Ω → EuclideanSpace ℂ (Fin s)`:
independent and identically distributed, a.e. measurable, isotropic (`𝔼[b_j b_jᴴ] = I_s`), and
entrywise bounded (`|b_j[ℓ]|^2 ≤ μ₀` a.s.). -/
@[expose, nolint defsWithUnderscore]
def IsIsotropicBoundedSensing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s n : ℕ)
    (B : Fin n → Ω → EuclideanSpace ℂ (Fin s)) (μ₀ : ℝ) : Prop :=
  iIndepFun B μ ∧ (∀ j, AEMeasurable (B j) μ) ∧ (∀ i j, IdentDistrib (B i) (B j) μ μ) ∧
    (∀ j, ∫ ω, Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) ∂μ = 1) ∧
    (∀ j, ∀ᵐ ω ∂μ, ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀)

/-- Definitional equivalence for `IsIsotropicBoundedSensing`. -/
theorem isIsotropicBoundedSensing_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s n : ℕ)
    (B : Fin n → Ω → EuclideanSpace ℂ (Fin s)) (μ₀ : ℝ) :
    IsIsotropicBoundedSensing μ s n B μ₀ ↔
      iIndepFun B μ ∧ (∀ j, AEMeasurable (B j) μ) ∧ (∀ i j, IdentDistrib (B i) (B j) μ μ) ∧
        (∀ j, ∫ ω, Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) ∂μ = 1) ∧
        (∀ j, ∀ᵐ ω ∂μ, ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀) :=
  Iff.rfl

/-- Bochner integrability of `ω ↦ b_j(ω) b_j(ω)ᴴ` under isotropic bounded sensing. -/
lemma integrable_vecMulVec_of_isIsotropicBoundedSensing {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s n : ℕ}
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ : ℝ}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀) (j : Fin n) :
    Integrable (fun ω ↦ Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) μ := by
  have hcont : Continuous (fun v : EuclideanSpace ℂ (Fin s) ↦
      Matrix.vecMulVec v.ofLp (star v.ofLp)) := by
    refine continuous_pi fun ℓ ↦ continuous_pi fun ℓ' ↦ ?_
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    exact ((continuous_apply ℓ).comp continuous_ofLp_euclidean).mul
      (continuous_star.comp ((continuous_apply ℓ').comp continuous_ofLp_euclidean))
  have hmeas : AEMeasurable (fun ω ↦ Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) μ :=
    hcont.measurable.comp_aemeasurable (hB.2.1 j)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((s : ℝ) * max μ₀ 0) ?_
  filter_upwards [hB.2.2.2.2 j] with ω hω
  refine (Matrix.l2_opNorm_le_matrixFrobNorm _).trans ?_
  refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg s) (le_max_right _ _))).mp ?_
  rw [Matrix.matrixFrobNorm_sq]
  have hterm : ∀ ℓ ℓ' : Fin s,
      ‖Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) ℓ ℓ'‖ ^ 2 ≤ (max μ₀ 0) ^ 2 := by
    intro ℓ ℓ'
    have h1 : ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ max μ₀ 0 := (hω ℓ).trans (le_max_left _ _)
    have h2 : ‖(B j ω).ofLp ℓ'‖ ^ 2 ≤ max μ₀ 0 := (hω ℓ').trans (le_max_left _ _)
    calc ‖Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) ℓ ℓ'‖ ^ 2
        = (‖(B j ω).ofLp ℓ‖ * ‖(B j ω).ofLp ℓ'‖) ^ 2 := by
          rw [Matrix.vecMulVec_apply, Pi.star_apply, norm_mul, norm_star]
      _ = ‖(B j ω).ofLp ℓ‖ ^ 2 * ‖(B j ω).ofLp ℓ'‖ ^ 2 := mul_pow _ _ _
      _ ≤ max μ₀ 0 * max μ₀ 0 := mul_le_mul h1 h2 (sq_nonneg _) (le_max_right _ _)
      _ = (max μ₀ 0) ^ 2 := (sq _).symm
  calc ∑ ℓ : Fin s, ∑ ℓ' : Fin s, ‖Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) ℓ ℓ'‖ ^ 2
      ≤ ∑ _ℓ : Fin s, ∑ _ℓ' : Fin s, (max μ₀ 0) ^ 2 :=
        Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun ℓ' _ ↦ hterm ℓ ℓ'
    _ = ((s : ℝ) * max μ₀ 0) ^ 2 := by simp [sq]; ring

/-- Under isotropic bounded sensing with `s > 0` and `n > 0`, the coherence parameter satisfies
`1 ≤ μ₀`. -/
theorem one_le_mu0_of_isIsotropicBoundedSensing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n : ℕ} {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ : ℝ}
    (hs : 0 < s) (hn : 0 < n) (hB : IsIsotropicBoundedSensing μ s n B μ₀) :
    1 ≤ μ₀ := by
  let j₀ : Fin n := ⟨0, hn⟩
  let ℓ₀ : Fin s := ⟨0, hs⟩
  have hint := integrable_vecMulVec_of_isIsotropicBoundedSensing hB j₀
  let evalCLM : Matrix (Fin s) (Fin s) ℂ →L[ℝ] ℝ :=
    { toFun := fun M ↦ (M ℓ₀ ℓ₀).re
      map_add' := fun M N ↦ by simp
      map_smul' := fun r M ↦ by simp
      cont := Complex.continuous_re.comp (continuous_matrix_entry (R := ℂ) ℓ₀ ℓ₀) }
  have heval : evalCLM (∫ ω, Matrix.vecMulVec (B j₀ ω).ofLp (star (B j₀ ω).ofLp) ∂μ) =
      ∫ ω, evalCLM (Matrix.vecMulVec (B j₀ ω).ofLp (star (B j₀ ω).ofLp)) ∂μ :=
    (evalCLM.integral_comp_comm hint).symm
  rw [hB.2.2.2.1 j₀] at heval
  have hlhs : evalCLM (1 : Matrix (Fin s) (Fin s) ℂ) = 1 := by
    change ((1 : Matrix (Fin s) (Fin s) ℂ) ℓ₀ ℓ₀).re = 1
    simp
  have hrhs_eq :
      (fun ω ↦ evalCLM (Matrix.vecMulVec (B j₀ ω).ofLp (star (B j₀ ω).ofLp))) =
        fun ω ↦ ‖(B j₀ ω).ofLp ℓ₀‖ ^ 2 := by
    ext ω
    change ((B j₀ ω).ofLp ℓ₀ * star ((B j₀ ω).ofLp ℓ₀)).re = ‖(B j₀ ω).ofLp ℓ₀‖ ^ 2
    exact mul_star_self_re _
  rw [hlhs, hrhs_eq] at heval
  have hae : ∀ᵐ ω ∂μ, ‖(B j₀ ω).ofLp ℓ₀‖ ^ 2 ≤ μ₀ := by
    filter_upwards [hB.2.2.2.2 j₀] with ω hω
    exact hω ℓ₀
  have hle : ∫ ω, ‖(B j₀ ω).ofLp ℓ₀‖ ^ 2 ∂μ ≤ ∫ _ : Ω, μ₀ ∂μ := by
    refine integral_mono_ae ?_ (integrable_const μ₀) hae
    have hcont : Continuous (fun v : EuclideanSpace ℂ (Fin s) ↦ ‖v.ofLp ℓ₀‖ ^ 2) :=
      ((continuous_norm.comp ((continuous_apply ℓ₀).comp continuous_ofLp_euclidean)).pow 2)
    refine Integrable.of_bound
      (hcont.measurable.comp_aemeasurable (hB.2.1 j₀)).aestronglyMeasurable (max μ₀ 0) ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω.trans (le_max_left _ _)
  rw [← heval, integral_const, probReal_univ, one_smul] at hle
  exact hle

/-- Incoherence condition for the rank-`r` compact singular value decomposition of `hankelLift X`:
each `s × r` block row `blockRow U i` has squared Frobenius norm at most `μ₁ * r / n`, and each
row of `V` has squared `ℓ²` norm at most `μ₁ * r / n`. -/
@[expose, nolint defsWithUnderscore]
def IsHankelIncoherent (s n n₁ n₂ r : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) (μ₁ : ℝ) : Prop :=
  0 < μ₁ ∧ ∃ U V σ, IsCompactSVD (hankelLift s n n₁ n₂ hn X) r U V σ ∧
    (∀ i : Fin n₁, Matrix.matrixFrobNorm (blockRow U i) ^ 2 ≤ μ₁ * (r : ℝ) / (n : ℝ)) ∧
    (∀ j : Fin n₂, ∑ k : Fin r, ‖V j k‖ ^ 2 ≤ μ₁ * (r : ℝ) / (n : ℝ))

/-- Definitional equivalence for `IsHankelIncoherent`. -/
theorem isHankelIncoherent_def (s n n₁ n₂ r : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) (μ₁ : ℝ) :
    IsHankelIncoherent s n n₁ n₂ r hn X μ₁ ↔
      0 < μ₁ ∧ ∃ U V σ, IsCompactSVD (hankelLift s n n₁ n₂ hn X) r U V σ ∧
        (∀ i : Fin n₁, Matrix.matrixFrobNorm (blockRow U i) ^ 2 ≤ μ₁ * (r : ℝ) / (n : ℝ)) ∧
        (∀ j : Fin n₂, ∑ k : Fin r, ‖V j k‖ ^ 2 ≤ μ₁ * (r : ℝ) / (n : ℝ)) :=
  Iff.rfl

/-- Under Hankel incoherence with `0 < r` and `n₁ ≤ n`, the incoherence parameter satisfies
`1 ≤ μ₁`. -/
theorem one_le_mu1_of_isHankelIncoherent {s n n₁ n₂ r : ℕ} {hn : n₁ + n₂ = n + 1}
    {X : Matrix (Fin s) (Fin n) ℂ} {μ₁ : ℝ}
    (hr : 0 < r) (hn₁ : n₁ ≤ n) (hinc : IsHankelIncoherent s n n₁ n₂ r hn X μ₁) :
    1 ≤ μ₁ := by
  rcases hinc with ⟨hμ₁, U, V, σ, hSVD, hU_inc, -⟩
  have hU_ortho : Uᴴ * U = 1 := hSVD.1
  have hfrob_U : Matrix.matrixFrobNorm U ^ 2 = (r : ℝ) := by
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, hU_ortho]
    simp
  have hfrob_blocks :
      Matrix.matrixFrobNorm U ^ 2 = ∑ i : Fin n₁, Matrix.matrixFrobNorm (blockRow U i) ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq]
    rw [← (hankelRowEquiv s n₁).sum_comp (fun idx ↦ ∑ k : Fin r, ‖U idx k‖ ^ 2)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.matrixFrobNorm_sq]
    simp [blockRow_apply]
  have hsum_le :
      ∑ i : Fin n₁, Matrix.matrixFrobNorm (blockRow U i) ^ 2 ≤
        (n₁ : ℝ) * (μ₁ * (r : ℝ) / (n : ℝ)) := by
    calc ∑ i : Fin n₁, Matrix.matrixFrobNorm (blockRow U i) ^ 2
        ≤ ∑ _i : Fin n₁, (μ₁ * (r : ℝ) / (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ hU_inc i
      _ = (n₁ : ℝ) * (μ₁ * (r : ℝ) / (n : ℝ)) := by simp
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hn₁0 : n₁ = 0 := by omega
      subst hn₁0
      have hU0 : Uᴴ * U = 0 := by
        ext a b
        simp [Matrix.mul_apply]
      rw [hU0] at hU_ortho
      have h00 := congrFun (congrFun hU_ortho ⟨0, hr⟩) ⟨0, hr⟩
      simp at h00
    · exact Nat.cast_pos.mpr hn_pos
  have hn₁_le : (n₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₁
  have hconst_nonneg : 0 ≤ μ₁ * (r : ℝ) / (n : ℝ) := by positivity
  have hprod_le : (n₁ : ℝ) * (μ₁ * (r : ℝ) / (n : ℝ)) ≤ μ₁ * (r : ℝ) := by
    calc (n₁ : ℝ) * (μ₁ * (r : ℝ) / (n : ℝ))
        ≤ (n : ℝ) * (μ₁ * (r : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hn₁_le hconst_nonneg
      _ = μ₁ * (r : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  have hr_le : (r : ℝ) ≤ μ₁ * (r : ℝ) := by
    linarith [hfrob_U, hfrob_blocks, hsum_le, hprod_le]
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hr_le) hr_pos

private lemma sum_sq_norm_one_sub_vecMulVec_mulVec {s : ℕ} (b u : Fin s → ℂ) :
    ∑ ℓ : Fin s, ‖((1 - Matrix.vecMulVec b (star b)) *ᵥ u) ℓ‖ ^ 2 =
      ((∑ ℓ : Fin s, ‖b ℓ‖ ^ 2) - 2) * ‖∑ ℓ : Fin s, star (b ℓ) * u ℓ‖ ^ 2 +
        ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by
  let c : ℂ := ∑ ℓ : Fin s, star (b ℓ) * u ℓ
  have hnorm_sq : ∀ ℓ : Fin s,
      ‖u ℓ - c * b ℓ‖ ^ 2 =
        ‖u ℓ‖ ^ 2 - (star (u ℓ) * (c * b ℓ) + star (c * b ℓ) * u ℓ).re +
          ‖c‖ ^ 2 * ‖b ℓ‖ ^ 2 := by
    intro ℓ
    rw [← mul_star_self_re]
    have hexp :
        (u ℓ - c * b ℓ) * star (u ℓ - c * b ℓ) =
          u ℓ * star (u ℓ) - (star (u ℓ) * (c * b ℓ) + star (c * b ℓ) * u ℓ) +
            (c * star c) * (b ℓ * star (b ℓ)) := by
      simp only [star_sub, star_mul]
      ring
    rw [hexp, Complex.add_re, Complex.sub_re, mul_star_self_re,
      show ((c * star c) * (b ℓ * star (b ℓ))).re = ‖c‖ ^ 2 * ‖b ℓ‖ ^ 2 by
        have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hb : b ℓ * star (b ℓ) = ((‖b ℓ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hc, hb, ← Complex.ofReal_mul, Complex.ofReal_re]]
  have hterm : ∀ ℓ : Fin s,
      ‖((1 - Matrix.vecMulVec b (star b)) *ᵥ u) ℓ‖ ^ 2 =
        ‖u ℓ‖ ^ 2 - (star (u ℓ) * (c * b ℓ) + star (c * b ℓ) * u ℓ).re +
          ‖c‖ ^ 2 * ‖b ℓ‖ ^ 2 := fun ℓ ↦ by
    rw [one_sub_vecMulVec_mulVec_apply]
    exact hnorm_sq ℓ
  rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcross :
      ∑ ℓ : Fin s, (star (u ℓ) * (c * b ℓ) + star (c * b ℓ) * u ℓ).re = 2 * ‖c‖ ^ 2 := by
    rw [← re_finsetSum, Finset.sum_add_distrib]
    have hs1 : ∑ ℓ : Fin s, star (u ℓ) * (c * b ℓ) = c * star c := by
      calc ∑ ℓ : Fin s, star (u ℓ) * (c * b ℓ)
          = c * ∑ ℓ : Fin s, b ℓ * star (u ℓ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
        _ = c * star c := by
            congr 1; simp only [c, star_sum, star_mul]
            refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [star_star, mul_comm]
    have hs2 : ∑ ℓ : Fin s, star (c * b ℓ) * u ℓ = star c * c := by
      calc ∑ ℓ : Fin s, star (c * b ℓ) * u ℓ
          = star c * ∑ ℓ : Fin s, star (b ℓ) * u ℓ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [star_mul]; ring
        _ = star c * c := rfl
    rw [hs1, hs2, Complex.add_re, mul_star_self_re, star_mul_self_re, two_mul]
  rw [hcross]
  dsimp only [c]
  ring

/-- Cauchy--Schwarz inequality for finite complex inner products. -/
lemma cauchy_schwarz_finset_sum_sq {ι : Type*} (s : Finset ι) (b u : ι → ℂ) :
    ‖∑ i ∈ s, star (b i) * u i‖ ^ 2 ≤ (∑ i ∈ s, ‖b i‖ ^ 2) * (∑ i ∈ s, ‖u i‖ ^ 2) := by
  calc ‖∑ i ∈ s, star (b i) * u i‖ ^ 2
      ≤ (∑ i ∈ s, ‖b i‖ * ‖u i‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖∑ i ∈ s, star (b i) * u i‖
            ≤ ∑ i ∈ s, ‖star (b i) * u i‖ := norm_sum_le _ _
          _ = ∑ i ∈ s, ‖b i‖ * ‖u i‖ := Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star]
    _ ≤ (∑ i ∈ s, ‖b i‖ ^ 2) * (∑ i ∈ s, ‖u i‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Pointwise `ℓ²` norm bound `‖(1 - b bᴴ) u‖₂² ≤ (μ₀ s)² ‖u‖₂²` under entrywise bound `μ₀`. -/
lemma sum_sq_norm_one_sub_vecMulVec_mulVec_le {s : ℕ} {μ₀ : ℝ}
    (h1 : 1 ≤ μ₀ * (s : ℝ)) {b u : Fin s → ℂ} (hb : ∀ ℓ : Fin s, ‖b ℓ‖ ^ 2 ≤ μ₀) :
    ∑ ℓ : Fin s, ‖((1 - Matrix.vecMulVec b (star b)) *ᵥ u) ℓ‖ ^ 2 ≤
      (μ₀ * (s : ℝ)) ^ 2 * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by
  rw [sum_sq_norm_one_sub_vecMulVec_mulVec]
  have hb_sum : ∑ ℓ : Fin s, ‖b ℓ‖ ^ 2 ≤ μ₀ * (s : ℝ) := by
    calc ∑ ℓ : Fin s, ‖b ℓ‖ ^ 2 ≤ ∑ _ℓ : Fin s, μ₀ := Finset.sum_le_sum fun ℓ _ ↦ hb ℓ
      _ = μ₀ * (s : ℝ) := by simp [mul_comm]
  have hu_nonneg : 0 ≤ ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs' : ‖∑ ℓ : Fin s, star (b ℓ) * u ℓ‖ ^ 2 ≤ (μ₀ * (s : ℝ)) * (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) :=
    (cauchy_schwarz_finset_sum_sq _ b u).trans (mul_le_mul_of_nonneg_right hb_sum hu_nonneg)
  by_cases h2 : 2 ≤ μ₀ * (s : ℝ)
  · have hstep1 := mul_le_mul_of_nonneg_right (sub_le_sub_right hb_sum 2)
      (sq_nonneg ‖∑ ℓ : Fin s, star (b ℓ) * u ℓ‖)
    have hstep2 := mul_le_mul_of_nonneg_left hcs' (sub_nonneg.mpr h2)
    nlinarith
  · push Not at h2
    have hterm_nonpos := mul_nonpos_of_nonpos_of_nonneg
      (show (∑ ℓ : Fin s, ‖b ℓ‖ ^ 2) - 2 ≤ 0 by linarith)
      (sq_nonneg ‖∑ ℓ : Fin s, star (b ℓ) * u ℓ‖)
    have hsq1 : 1 ≤ (μ₀ * (s : ℝ)) ^ 2 := by nlinarith
    nlinarith

/-- Quadratic form bound `|Re(uᴴ (1 - b bᴴ) u)| ≤ (μ₀ s) ‖u‖₂²` under entrywise bound `μ₀`. -/
lemma abs_re_dotProduct_one_sub_vecMulVec_le {s : ℕ} {μ₀ : ℝ}
    (h1 : 1 ≤ μ₀ * (s : ℝ)) {b u : Fin s → ℂ} (hb : ∀ ℓ : Fin s, ‖b ℓ‖ ^ 2 ≤ μ₀) :
    |(star u ⬝ᵥ (1 - Matrix.vecMulVec b (star b)) *ᵥ u).re| ≤
      (μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by
  have hquad :
      star u ⬝ᵥ (1 - Matrix.vecMulVec b (star b)) *ᵥ u =
        (star u ⬝ᵥ u) - star (∑ ℓ : Fin s, star (b ℓ) * u ℓ) * (∑ ℓ : Fin s, star (b ℓ) * u ℓ) := by
    simp only [dotProduct, one_sub_vecMulVec_mulVec_apply, Pi.star_apply, mul_sub,
      Finset.sum_sub_distrib, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    ring
  rw [hquad, Complex.sub_re, re_star_dotProduct_self, star_mul_self_re, abs_le]
  have hb_sum : ∑ ℓ : Fin s, ‖b ℓ‖ ^ 2 ≤ μ₀ * (s : ℝ) := by
    calc ∑ ℓ : Fin s, ‖b ℓ‖ ^ 2 ≤ ∑ _ℓ : Fin s, μ₀ := Finset.sum_le_sum fun ℓ _ ↦ hb ℓ
      _ = μ₀ * (s : ℝ) := by simp [mul_comm]
  have hu_nonneg : 0 ≤ ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs := (cauchy_schwarz_finset_sum_sq _ b u).trans
    (mul_le_mul_of_nonneg_right hb_sum hu_nonneg)
  constructor <;> nlinarith

private lemma integral_sq_norm_inner_of_isIsotropicBoundedSensing {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s n : ℕ}
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ : ℝ}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀) (j : Fin n) (u : Fin s → ℂ) :
    ∫ ω, ‖∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ‖ ^ 2 ∂μ = ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by
  have hint := integrable_vecMulVec_of_isIsotropicBoundedSensing hB j
  let qfCLM : Matrix (Fin s) (Fin s) ℂ →L[ℝ] ℝ :=
    { toFun := fun M ↦ (star u ⬝ᵥ M *ᵥ u).re
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := by
        refine Complex.continuous_re.comp ?_
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul
          (continuous_finsetSum _ fun ℓ' _ ↦
            (continuous_matrix_entry (R := ℂ) ℓ ℓ').mul continuous_const) }
  have heval :
      qfCLM (∫ ω, Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) ∂μ) =
        ∫ ω, qfCLM (Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) ∂μ :=
    (qfCLM.integral_comp_comm hint).symm
  rw [hB.2.2.2.1 j] at heval
  have hlhs : qfCLM (1 : Matrix (Fin s) (Fin s) ℂ) = ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by
    change (star u ⬝ᵥ (1 : Matrix (Fin s) (Fin s) ℂ) *ᵥ u).re = ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2
    rw [Matrix.one_mulVec, re_star_dotProduct_self]
  have hrhs :
      (fun ω ↦ qfCLM (Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp))) =
        fun ω ↦ ‖∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ‖ ^ 2 := by
    ext ω
    change (star u ⬝ᵥ Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) *ᵥ u).re =
      ‖∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ‖ ^ 2
    have hquad :
        star u ⬝ᵥ Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) *ᵥ u =
          star (∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ) *
            (∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
        star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
      ring
    rw [hquad, star_mul_self_re]
  rw [hlhs, hrhs] at heval
  exact heval.symm

/-- Second-moment bound `𝔼[‖(1 - b_j b_jᴴ) u‖₂²] ≤ (μ₀ s) ‖u‖₂²` under isotropic bounded sensing. -/
lemma integral_sum_sq_norm_one_sub_vecMulVec_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s n : ℕ}
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ : ℝ}
    (hs : 0 < s) (hn : 0 < n) (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    (j : Fin n) (u : Fin s → ℂ) :
    ∫ ω, (∑ ℓ : Fin s,
      ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ u) ℓ‖ ^ 2) ∂μ ≤
      (μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by
  have hμ₀ : 1 ≤ μ₀ := one_le_mu0_of_isIsotropicBoundedSensing hs hn hB
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hs
  have hμs : 1 ≤ μ₀ * (s : ℝ) := by nlinarith
  have hu_nonneg : 0 ≤ ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcont_f : Continuous (fun v : EuclideanSpace ℂ (Fin s) ↦
      ∑ ℓ : Fin s, ‖((1 - Matrix.vecMulVec v.ofLp (star v.ofLp)) *ᵥ u) ℓ‖ ^ 2) :=
    continuous_finsetSum _ fun ℓ _ ↦
      (continuous_norm.comp
        ((continuous_apply ℓ).comp (continuous_one_sub_vecMulVec_mulVec u))).pow 2
  have hint_f : Integrable (fun ω ↦
      ∑ ℓ : Fin s, ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ u) ℓ‖ ^ 2) μ := by
    refine Integrable.of_bound
      (hcont_f.measurable.comp_aemeasurable (hB.2.1 j)).aestronglyMeasurable
      ((μ₀ * (s : ℝ)) ^ 2 * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) ?_
    filter_upwards [hB.2.2.2.2 j] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact sum_sq_norm_one_sub_vecMulVec_mulVec_le hμs hω
  have hin_cont : Continuous (fun v : EuclideanSpace ℂ (Fin s) ↦
      ∑ ℓ : Fin s, star (v.ofLp ℓ) * u ℓ) :=
    continuous_finsetSum _ fun ℓ _ ↦
      (continuous_star.comp ((continuous_apply ℓ).comp continuous_ofLp_euclidean)).mul
        continuous_const
  have hint_in : Integrable (fun ω ↦ ‖∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ‖ ^ 2) μ := by
    refine Integrable.of_bound
      (((continuous_norm.comp hin_cont).pow 2).measurable.comp_aemeasurable
        (hB.2.1 j)).aestronglyMeasurable ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) ?_
    filter_upwards [hB.2.2.2.2 j] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb_sum : ∑ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀ * (s : ℝ) := by
      calc ∑ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ ∑ _ℓ : Fin s, μ₀ := Finset.sum_le_sum fun ℓ _ ↦ hω ℓ
        _ = μ₀ * (s : ℝ) := by simp [mul_comm]
    exact (cauchy_schwarz_finset_sum_sq _ _ _).trans (mul_le_mul_of_nonneg_right hb_sum hu_nonneg)
  have hint_g : Integrable (fun ω ↦
      (μ₀ * (s : ℝ) - 2) * ‖∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ‖ ^ 2 +
        ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) μ :=
    (hint_in.const_mul _).add (integrable_const _)
  have hae : ∀ᵐ ω ∂μ,
      ∑ ℓ : Fin s, ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ u) ℓ‖ ^ 2 ≤
        (μ₀ * (s : ℝ) - 2) * ‖∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ‖ ^ 2 +
          ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by
    filter_upwards [hB.2.2.2.2 j] with ω hω
    rw [sum_sq_norm_one_sub_vecMulVec_mulVec]
    have hb_sum : ∑ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀ * (s : ℝ) := by
      calc ∑ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ ∑ _ℓ : Fin s, μ₀ := Finset.sum_le_sum fun ℓ _ ↦ hω ℓ
        _ = μ₀ * (s : ℝ) := by simp [mul_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_sub_right hb_sum 2) (sq_nonneg _)) _
  calc ∫ ω, (∑ ℓ : Fin s,
          ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ u) ℓ‖ ^ 2) ∂μ
      ≤ ∫ ω, ((μ₀ * (s : ℝ) - 2) * ‖∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ‖ ^ 2 +
          ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) ∂μ := integral_mono_ae hint_f hint_g hae
    _ = (μ₀ * (s : ℝ) - 2) * ∫ ω, ‖∑ ℓ : Fin s, star ((B j ω).ofLp ℓ) * u ℓ‖ ^ 2 ∂μ +
          ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by
        rw [integral_add (hint_in.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ = (μ₀ * (s : ℝ) - 1) * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by
        rw [integral_sq_norm_inner_of_isIsotropicBoundedSensing hB j u]; ring
    _ ≤ (μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hu_nonneg

end Assumptions

section SharedConcentrationHelpers

/-- Loewner upper bound `∑ j, 𝔼[W_j W_jᴴ] ≤ v • 1` from a uniform quadratic-form estimate. -/
lemma sum_gram_le_smul_one_of_quad_le {m n ι Ω : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} {W : ι → Ω → Matrix m n ℂ} {M v : ℝ} (hM : 0 ≤ M)
    (hW_meas : ∀ j, AEMeasurable (W j) μ)
    (hW_bdd : ∀ j ∈ s, ∀ᵐ ω ∂μ, ‖W j ω‖ ≤ M)
    (hquad : ∀ y : m → ℂ,
      ∑ j ∈ s, ∫ ω, (star y ⬝ᵥ (W j ω * (W j ω)ᴴ) *ᵥ y).re ∂μ ≤ v * ∑ i : m, ‖y i‖ ^ 2) :
    ∑ j ∈ s, ∫ ω, W j ω * (W j ω)ᴴ ∂μ ≤ (v : ℂ) • (1 : Matrix m m ℂ) := by
  have hgram_int : ∀ j ∈ s, Integrable (fun ω ↦ W j ω * (W j ω)ᴴ) μ := fun j hj ↦
    Integrable.of_bound
      (continuous_mul_conjTranspose.measurable.comp_aemeasurable (hW_meas j)).aestronglyMeasurable
      (M * M) (by
        filter_upwards [hW_bdd j hj] with ω hω
        calc ‖W j ω * (W j ω)ᴴ‖
            ≤ ‖W j ω‖ * ‖(W j ω)ᴴ‖ := Matrix.l2_opNorm_mul _ _
          _ = ‖W j ω‖ * ‖W j ω‖ := by rw [Matrix.l2_opNorm_conjTranspose]
          _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM)
  have hherm_sum : (∑ j ∈ s, ∫ ω, W j ω * (W j ω)ᴴ ∂μ).IsHermitian :=
    isHermitian_finsetSum_complex fun j hj ↦
      isHermitian_integral_complex (hgram_int j hj)
        (Filter.Eventually.of_forall fun ω ↦ Matrix.isHermitian_mul_conjTranspose_self _)
  have hherm_V : ((v : ℂ) • (1 : Matrix m m ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hherm_V.sub hherm_sum) fun y ↦ ?_
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · simp only [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
    let qfCLM : Matrix m m ℂ →L[ℝ] ℝ :=
      { toFun := fun A ↦ (star y ⬝ᵥ A *ᵥ y).re
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
        cont := by
          refine Complex.continuous_re.comp ?_
          simp only [dotProduct, Matrix.mulVec]
          exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
            (continuous_finsetSum _ fun i' _ ↦
              (continuous_matrix_entry (R := ℂ) i i').mul continuous_const) }
    have hsum_re :
        (star y ⬝ᵥ (∑ j ∈ s, ∫ ω, W j ω * (W j ω)ᴴ ∂μ) *ᵥ y).re =
          ∑ j ∈ s, ∫ ω, (star y ⬝ᵥ (W j ω * (W j ω)ᴴ) *ᵥ y).re ∂μ := by
      have hlin : ∀ s' : Finset ι,
          (star y ⬝ᵥ (∑ j ∈ s', ∫ ω, W j ω * (W j ω)ᴴ ∂μ) *ᵥ y).re =
            ∑ j ∈ s', qfCLM (∫ ω, W j ω * (W j ω)ᴴ ∂μ) := by
        intro s'
        classical
        induction s' using Finset.induction with
        | empty => simp [qfCLM]
        | @insert a s'' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add,
            Complex.add_re, ih]
          rfl
      rw [hlin]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact (qfCLM.integral_comp_comm (hgram_int j hj)).symm
    have hV_quad : (star y ⬝ᵥ ((v : ℂ) • (1 : Matrix m m ℂ)) *ᵥ y).re = v * ∑ i : m, ‖y i‖ ^ 2 := by
      have h1 : star y ⬝ᵥ ((v : ℂ) • (1 : Matrix m m ℂ)) *ᵥ y = (v : ℂ) * (star y ⬝ᵥ y) := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_star_dotProduct_self]
    rw [hsum_re, hV_quad]
    exact hquad y
  · simp only [RCLike.im_to_complex]
    exact RCLike.conj_eq_iff_im.mp ((hherm_V.sub hherm_sum).star_dotProduct_mulVec_comm y y)

/-- Algebraic tail-exponent bound reducing Matrix Bernstein to `(s * n)⁻¹ ^ 4`. -/
lemma exp_bernstein_le_inv_pow_four {t M v sn : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) (hv : 0 < v) (hsn : 1 ≤ sn)
    (hMt : M * t ≤ v)
    (hlog : 4 * Real.log sn ≤ (t ^ 2 / 2) / (4 / 3 * v)) :
    Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) ≤ sn⁻¹ ^ 4 := by
  have hden_le : v + M * t / 3 ≤ 4 / 3 * v := by linarith
  have hden_pos : 0 < v + M * t / 3 := by positivity
  have h43_pos : 0 < 4 / 3 * v := by positivity
  have hfrac1 : (t ^ 2 / 2) / (4 / 3 * v) ≤ (t ^ 2 / 2) / (v + M * t / 3) := by
    rw [div_le_div_iff₀ h43_pos hden_pos]
    exact mul_le_mul_of_nonneg_left hden_le (by positivity)
  have hexp_le : Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) ≤ Real.exp (-(4 * Real.log sn)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    linarith
  have hsn_pos : 0 < sn := lt_of_lt_of_le zero_lt_one hsn
  have hexp_eq : Real.exp (-(4 * Real.log sn)) = sn⁻¹ ^ 4 := by
    rw [Real.exp_neg, show (4 : ℝ) * Real.log sn = ((4 : ℕ) : ℝ) * Real.log sn by norm_num,
      Real.exp_nat_mul, Real.exp_log hsn_pos, inv_pow]
  exact hexp_le.trans_eq hexp_eq

/-- Numerical lower bound `2 / 3 < Real.log 2`. -/
lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

end SharedConcentrationHelpers

end Papers.arxiv_2109_11414

end
