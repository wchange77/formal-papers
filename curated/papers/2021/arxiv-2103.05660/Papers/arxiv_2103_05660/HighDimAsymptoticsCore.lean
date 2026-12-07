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

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import Papers.arxiv_2103_05660.Basic
public import Papers.arxiv_2103_05660.RealJordan
public import Papers.arxiv_2103_05660.SphereWeibull

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Matrix-Level ICIS, Generic Identifiability, Measurability, and Haar Pushforward (Core)

Foundational constructions for the high-dimensional identifiability analysis of Qiu, Xu,
Soltanalizadeh, and Wu (`arXiv:2103.05660v1`):

1. **Canonical matrix-level ICIS and orthogonal equivariance**: `matrixIcis`,
   `matrixIcis_eq_of_decomp`, `matrixIcis_eq_of_orthogonal_real`,
   `matrixIcis_sq_eq_vecMinCoordSq_of_orthogonal_real`, `matrixIcis_conj_orthogonal`, and
   `matrixIcis_sq_le_sum_sq_of_isSymm`.
2. **Computational identifiability criterion and generic identifiability**:
   `isIdentifiableAt_iff_icis_ne_zero`, `isIdentifiableAt_iff_matrixIcis_ne_zero`,
   `isIdentifiableAt_iff_matrixIcis_pos`, `isOpen_setOf_isIdentifiableAt`,
   `ae_isIdentifiableAt_of_separable`, `ae_isIdentifiableAt_of_separable_gaussian`,
   `ae_prod_isIdentifiableAt`, and `ae_prod_isIdentifiableAt_gaussian`.
3. **Borel measurability on symmetric matrices**: `measurable_matrixIcis_on_symm`, proved via
   continuous Hermitian eigenvalues (`Matrix.measurable_eigenvalues`) and explicit Lagrange
   spectral projection matrices without measurable eigenvector selection.
4. **Haar-to-sphere pushforward and Haar second-moment identity**:
   `map_orthogonalHaarMeasure_apply_sphere`, `orthMatrixOfEquiv`, and
   `integral_matrixIcis_sq_orthogonalHaarMeasure`.

## Main declarations

- `matrixIcis`, `matrixIcis_def`, `matrixIcis_eq_of_decomp`, `matrixIcis_nonneg`,
  `matrixIcis_eq_zero_of_not_separable`, `matrixIcis_eq_of_orthogonal_real`,
  `matrixIcis_sq_eq_vecMinCoordSq_of_orthogonal_real`, `matrixIcis_conj_orthogonal`,
  `matrixIcis_sq_le_sum_sq_of_isSymm`.
- `isIdentifiableAt_iff_icis_ne_zero`, `isIdentifiableAt_iff_matrixIcis_ne_zero`,
  `isIdentifiableAt_iff_matrixIcis_pos`, `isOpen_setOf_isIdentifiableAt`,
  `ae_isIdentifiableAt_of_separable`, `ae_isIdentifiableAt_of_separable_gaussian`,
  `ae_prod_isIdentifiableAt`, `ae_prod_isIdentifiableAt_gaussian`.
- `measurable_matrixIcis_on_symm`.
- `map_orthogonalHaarMeasure_apply_sphere`, `orthMatrixOfEquiv`,
  `integral_matrixIcis_sq_orthogonalHaarMeasure`.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
- `main.tex`, Section 2.2, Theorem 2.4:
  `isIdentifiableAt_iff_icis_ne_zero`, `isIdentifiableAt_iff_matrixIcis_ne_zero`.
- `main.tex`, Section 3.2: `ae_isIdentifiableAt_of_separable`, `ae_prod_isIdentifiableAt`,
  `ae_prod_isIdentifiableAt_gaussian`.
- `supp.tex`, Section S2 (Eqs. (S.6)–(S.7)): `matrixIcis_conj_orthogonal`,
  `map_orthogonalHaarMeasure_apply_sphere`, `integral_matrixIcis_sq_orthogonalHaarMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_05660

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators Convex ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Canonical matrix-level ICIS, orthogonal equivariance, and generic identifiability -/

section MatrixIcis

variable {d : ℕ}

/-- Canonical matrix-level Initial Condition-based Identifiability Score `ICIS(x₀; A)`, defined
via any complex-unit normalized real Jordan decomposition when `A` has distinct complex eigenvalues
and `0` otherwise. -/
def matrixIcis (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) : ℝ :=
  @dite ℝ (∃ D : RealJordanDecomp A, D.HasDistinctEigenvalues ∧ D.IsComplexUnitNormalized)
    (Classical.propDecidable _) (fun h ↦ (Classical.choose h).icis x₀) (fun _ ↦ 0)

/-- Definitional unfolding of `matrixIcis`. -/
theorem matrixIcis_def (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    matrixIcis A x₀ =
      @dite ℝ (∃ D : RealJordanDecomp A, D.HasDistinctEigenvalues ∧ D.IsComplexUnitNormalized)
        (Classical.propDecidable _) (fun h ↦ (Classical.choose h).icis x₀) (fun _ ↦ 0) := by
  rfl

/-- `matrixIcis A x₀` agrees with `D.icis x₀` for every complex-unit normalized real Jordan
decomposition `D` of `A` with distinct complex eigenvalues. -/
theorem matrixIcis_eq_of_decomp {A : Matrix (Fin d) (Fin d) ℝ} (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) (hnorm : D.IsComplexUnitNormalized) (x₀ : Fin d → ℝ) :
    matrixIcis A x₀ = D.icis x₀ := by
  have hex : ∃ D' : RealJordanDecomp A, D'.HasDistinctEigenvalues ∧ D'.IsComplexUnitNormalized :=
    ⟨D, hdist, hnorm⟩
  rw [matrixIcis_def, dite_eq_left hex]
  exact RealJordanDecomp.icis_eq_of_isComplexUnitNormalized (Classical.choose hex) D
    (Classical.choose_spec hex).1 hdist (Classical.choose_spec hex).2 hnorm x₀

/-- `matrixIcis` is always nonnegative. -/
theorem matrixIcis_nonneg (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    0 ≤ matrixIcis A x₀ := by
  rw [matrixIcis_def]
  split_ifs with h
  · exact (Classical.choose h).icis_nonneg x₀
  · exact le_rfl

/-- Whenever `A.charpoly` is not separable, `matrixIcis A x₀ = 0`. -/
theorem matrixIcis_eq_zero_of_not_separable {A : Matrix (Fin d) (Fin d) ℝ}
    (hnot : ¬ A.charpoly.Separable) (x₀ : Fin d → ℝ) : matrixIcis A x₀ = 0 := by
  rw [matrixIcis_def, dite_eq_right]
  rintro ⟨D, hdist, _⟩
  exact hnot (D.hasDistinctEigenvalues_iff_separable.mp hdist)

private lemma sq_inf'_abs_eq_vecMinCoordSq [NeZero d] (v : Fin d → ℝ) :
    (Finset.univ.inf' ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩ (fun i : Fin d ↦ |v i|)) ^ 2 =
      vecMinCoordSq v := by
  set hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  set m : ℝ := Finset.univ.inf' hne (fun i : Fin d ↦ |v i|)
  have hm_nn : 0 ≤ m := Finset.le_inf' hne _ fun i _ ↦ abs_nonneg (v i)
  refine le_antisymm ?_ ?_
  · rw [le_vecMinCoordSq_iff]
    intro i
    have hi : m ≤ |v i| := Finset.inf'_le (fun j : Fin d ↦ |v j|) (Finset.mem_univ i)
    calc m ^ 2 ≤ |v i| ^ 2 := pow_le_pow_left₀ hm_nn hi 2
      _ = (v i) ^ 2 := sq_abs (v i)
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin d ↦ |v j|)
    calc vecMinCoordSq v ≤ (v i) ^ 2 := vecMinCoordSq_le v i
      _ = |v i| ^ 2 := (sq_abs (v i)).symm
      _ = m ^ 2 := by rw [← hi]

/-- In positive dimension, for any separable matrix `A` with an orthogonal purely real Jordan
decomposition `D`, `matrixIcis A x₀ = min_i |(D.Qᵀ x₀)_i|`. -/
theorem matrixIcis_eq_of_orthogonal_real [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hsep : A.charpoly.Separable) (D : RealJordanDecomp A) (hk : D.kComplex = 0)
    (hQ : D.Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    matrixIcis A x₀ =
      Finset.univ.inf' ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
        (fun i : Fin d ↦ |(D.Qᵀ *ᵥ x₀) i|) := by
  rw [matrixIcis_eq_of_decomp D (D.hasDistinctEigenvalues_iff_separable.mpr hsep)
    (D.isComplexUnitNormalized_of_mem_orthogonalGroup hk hQ) x₀,
    D.icis_eq_of_orthogonal_real hk hQ x₀]

/-- Squared ICIS formula in the orthogonal purely real case:
`(matrixIcis A x₀)^2 = vecMinCoordSq (D.Qᵀ *ᵥ x₀)`. -/
theorem matrixIcis_sq_eq_vecMinCoordSq_of_orthogonal_real [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hsep : A.charpoly.Separable) (D : RealJordanDecomp A)
    (hk : D.kComplex = 0) (hQ : D.Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    (matrixIcis A x₀) ^ 2 = vecMinCoordSq (D.Qᵀ *ᵥ x₀) := by
  rw [matrixIcis_eq_of_orthogonal_real hsep D hk hQ x₀, sq_inf'_abs_eq_vecMinCoordSq]

private lemma sum_sq_mulVec_orthogonal {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Fin d → ℝ) :
    ∑ r : Fin d, ((T *ᵥ v) r) ^ 2 = ∑ r : Fin d, (v r) ^ 2 := by
  have hTtT : Tᵀ * T = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hT
  have hdot : (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hTtT, one_mulVec]
  simpa [dotProduct, sq] using hdot

private lemma charpoly_conj_orthogonal (A : Matrix (Fin d) (Fin d) ℝ)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (T * A * Tᵀ).charpoly = A.charpoly := by
  have hTtT : Tᵀ * T = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hT
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hTtT, Matrix.one_mul]

/-- Orthogonal conjugation equivariance of `matrixIcis`:
`matrixIcis (T * A * Tᵀ) x₀ = matrixIcis A (Tᵀ *ᵥ x₀)` for every orthogonal matrix `T`. -/
theorem matrixIcis_conj_orthogonal (A : Matrix (Fin d) (Fin d) ℝ)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    matrixIcis (T * A * Tᵀ) x₀ = matrixIcis A (Tᵀ *ᵥ x₀) := by
  by_cases hsep : A.charpoly.Separable
  · obtain ⟨D, hdist, hnorm⟩ := exists_realJordanDecomp_of_separable hsep
    have hT_unit : IsUnit T := by
      rw [isUnit_iff_isUnit_det]
      exact IsUnit.of_mul_eq_one Tᵀ.det
        (by rw [← det_mul, (mem_orthogonalGroup_iff (Fin d) ℝ).mp hT, det_one])
    have hTQ_inv : (T * D.Q)⁻¹ = D.Q⁻¹ * Tᵀ := by
      refine Matrix.inv_eq_right_inv ?_
      calc (T * D.Q) * (D.Q⁻¹ * Tᵀ) = T * (D.Q * D.Q⁻¹) * Tᵀ := by simp only [Matrix.mul_assoc]
        _ = T * Tᵀ := by rw [D.mul_Q_inv, Matrix.mul_one]
        _ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hT
    let D' : RealJordanDecomp (T * A * Tᵀ) :=
      { kReal := D.kReal, kComplex := D.kComplex, dim_eq := D.dim_eq, realEig := D.realEig,
        complexRe := D.complexRe, complexIm := D.complexIm, Q := T * D.Q,
        isUnit_Q := hT_unit.mul D.isUnit_Q,
        eq_conj := by
          rw [hTQ_inv, ← D.jordanMatrix_def]
          calc T * A * Tᵀ = T * (D.Q * D.jordanMatrix * D.Q⁻¹) * Tᵀ := by
                rw [← D.eq_Q_mul_jordanMatrix_mul_Q_inv]
            _ = (T * D.Q) * D.jordanMatrix * (D.Q⁻¹ * Tᵀ) := by simp only [Matrix.mul_assoc] }
    have hrealCol : ∀ i : Fin D.kReal, D'.realCol i = D.realCol i := fun i ↦ by
      rw [D'.realCol_def, D.realCol_def]
    have hfstCol : ∀ j : Fin D.kComplex, D'.complexColFst j = D.complexColFst j := fun j ↦ by
      rw [D'.complexColFst_def, D.complexColFst_def]
    have hsndCol : ∀ j : Fin D.kComplex, D'.complexColSnd j = D.complexColSnd j := fun j ↦ by
      rw [D'.complexColSnd_def, D.complexColSnd_def]
    have hdist' : D'.HasDistinctEigenvalues :=
      D'.hasDistinctEigenvalues_iff_separable.mpr (by rwa [charpoly_conj_orthogonal A hT])
    have hnorm' : D'.IsComplexUnitNormalized := by
      rw [RealJordanDecomp.isComplexUnitNormalized_iff] at hnorm ⊢
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hcol : ∀ r : Fin d, D'.Q r (D'.realCol i) = (T *ᵥ D.Q.col (D.realCol i)) r :=
          fun r ↦ by rw [hrealCol i]; simp [D', Matrix.mul_apply, mulVec, dotProduct]
        simp_rw [hcol, sum_sq_mulVec_orthogonal hT]
        exact hnorm.1 i
      · have hcol1 : ∀ r : Fin d,
            D'.Q r (D'.complexColFst j) = (T *ᵥ D.Q.col (D.complexColFst j)) r := fun r ↦ by
          rw [hfstCol j]; simp [D', Matrix.mul_apply, mulVec, dotProduct]
        have hcol2 : ∀ r : Fin d,
            D'.Q r (D'.complexColSnd j) = (T *ᵥ D.Q.col (D.complexColSnd j)) r := fun r ↦ by
          rw [hsndCol j]; simp [D', Matrix.mul_apply, mulVec, dotProduct]
        simp_rw [hcol1, hcol2, Finset.sum_add_distrib, sum_sq_mulVec_orthogonal hT,
          ← Finset.sum_add_distrib]
        exact hnorm.2 j
    have htilde : D'.tildeInit x₀ = D.tildeInit (Tᵀ *ᵥ x₀) := by
      rw [D'.tildeInit_def, D.tildeInit_def]
      change (T * D.Q)⁻¹ *ᵥ x₀ = D.Q⁻¹ *ᵥ (Tᵀ *ᵥ x₀)
      rw [hTQ_inv, mulVec_mulVec]
    have hnum : D'.numBlocks = D.numBlocks := by rw [D'.numBlocks_def, D.numBlocks_def]
    have hbw_real : ∀ i : Fin D.kReal,
        D'.blockWeightNorm x₀ (D'.realBlock i) =
          D.blockWeightNorm (Tᵀ *ᵥ x₀) (D.realBlock i) := fun i ↦ by
      rw [D'.blockWeightNorm_realBlock, D.blockWeightNorm_realBlock, hrealCol i, htilde]
    have hbw_cplx : ∀ j : Fin D.kComplex,
        D'.blockWeightNorm x₀ (D'.complexBlock j) =
          D.blockWeightNorm (Tᵀ *ᵥ x₀) (D.complexBlock j) := fun j ↦ by
      rw [D'.blockWeightNorm_complexBlock, D.blockWeightNorm_complexBlock,
        hfstCol j, hsndCol j, htilde]
    have hicis : D'.icis x₀ = D.icis (Tᵀ *ᵥ x₀) := by
      rw [D'.icis_def, D.icis_def]
      by_cases hne : (Finset.univ : Finset (Fin D.numBlocks)).Nonempty
      · have hne' : (Finset.univ : Finset (Fin D'.numBlocks)).Nonempty := by
          obtain ⟨k, _⟩ := hne; exact ⟨finCongr hnum.symm k, Finset.mem_univ _⟩
        rw [dite_eq_left hne', dite_eq_left hne]
        refine le_antisymm ?_ ?_
        · refine Finset.le_inf' hne _ fun k _ ↦ ?_
          obtain ⟨u, rfl⟩ := D.blockEquiv.surjective k
          rcases u with i | j
          · rw [D.blockEquiv_inl, ← hbw_real i]
            exact Finset.inf'_le (fun k' ↦ D'.blockWeightNorm x₀ k')
              (Finset.mem_univ (D'.realBlock i))
          · rw [D.blockEquiv_inr, ← hbw_cplx j]
            exact Finset.inf'_le (fun k' ↦ D'.blockWeightNorm x₀ k')
              (Finset.mem_univ (D'.complexBlock j))
        · refine Finset.le_inf' hne' _ fun k _ ↦ ?_
          obtain ⟨u, rfl⟩ := D'.blockEquiv.surjective k
          rcases u with i | j
          · rw [D'.blockEquiv_inl, hbw_real i]
            exact Finset.inf'_le (fun k' ↦ D.blockWeightNorm (Tᵀ *ᵥ x₀) k')
              (Finset.mem_univ (D.realBlock i))
          · rw [D'.blockEquiv_inr, hbw_cplx j]
            exact Finset.inf'_le (fun k' ↦ D.blockWeightNorm (Tᵀ *ᵥ x₀) k')
              (Finset.mem_univ (D.complexBlock j))
      · have hne' : ¬ (Finset.univ : Finset (Fin D'.numBlocks)).Nonempty := fun ⟨k, _⟩ ↦
          hne ⟨finCongr hnum k, Finset.mem_univ _⟩
        rw [dite_eq_right hne', dite_eq_right hne]
    rw [matrixIcis_eq_of_decomp D' hdist' hnorm' x₀, hicis,
      ← matrixIcis_eq_of_decomp D hdist hnorm (Tᵀ *ᵥ x₀)]
  · have hsep' : ¬ (T * A * Tᵀ).charpoly.Separable := by rwa [charpoly_conj_orthogonal A hT]
    rw [matrixIcis_eq_zero_of_not_separable hsep', matrixIcis_eq_zero_of_not_separable hsep]

/-- Squared-norm upper bound for symmetric matrices: `(matrixIcis A x₀)^2 ≤ ‖x₀‖^2`. -/
theorem matrixIcis_sq_le_sum_sq_of_isSymm [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : A.IsSymm) (x₀ : Fin d → ℝ) :
    (matrixIcis A x₀) ^ 2 ≤ ∑ i : Fin d, (x₀ i) ^ 2 := by
  by_cases hsep : A.charpoly.Separable
  · obtain ⟨D, hk, hQ, _⟩ := exists_orthogonal_realJordanDecomp_of_isSymm hSymm
    have hQt : D.Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [mem_orthogonalGroup_iff, transpose_transpose]
      exact (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
    rw [matrixIcis_sq_eq_vecMinCoordSq_of_orthogonal_real hsep D hk hQ x₀]
    calc vecMinCoordSq (D.Qᵀ *ᵥ x₀) ≤ ((D.Qᵀ *ᵥ x₀) 0) ^ 2 := vecMinCoordSq_le _ 0
      _ ≤ ∑ i : Fin d, ((D.Qᵀ *ᵥ x₀) i) ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      _ = ∑ i : Fin d, (x₀ i) ^ 2 := sum_sq_mulVec_orthogonal hQt x₀
  · rw [matrixIcis_eq_zero_of_not_separable hsep, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (x₀ i)

/-- Computational criterion for single-trajectory identifiability in terms of a real Jordan
decomposition: when `A` has distinct complex eigenvalues, `A` is identifiable at `x₀` over
`[0, T]` (`T > 0`) if and only if `D.icis x₀ ≠ 0`. -/
theorem isIdentifiableAt_iff_icis_ne_zero [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues) {x₀ : Fin d → ℝ} {T : ℝ}
    (hT : 0 < T) : IsIdentifiableAt A x₀ T ↔ D.icis x₀ ≠ 0 := by
  rw [isIdentifiableAt_iff_forall_isProperInvariantSubspace hT, ne_eq,
    ← D.exists_blockWeightNorm_eq_zero_iff_icis_eq_zero x₀,
    ← D.exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero hdist x₀]
  push Not
  constructor
  · intro h L hL_inv hL_ne
    exact h L (isProperInvariantSubspace_iff.mpr ⟨mem_invtSubmodule_mulVecLin_iff.mp hL_inv, hL_ne⟩)
  · intro h L hL
    have ⟨hL_inv, hL_ne⟩ := isProperInvariantSubspace_iff.mp hL
    exact h L (mem_invtSubmodule_mulVecLin_iff.mpr hL_inv) hL_ne

/-- Canonical matrix-level identifiability criterion: when `A.charpoly.Separable` and `T > 0`,
`A` is identifiable at `x₀` if and only if `matrixIcis A x₀ ≠ 0`. -/
theorem isIdentifiableAt_iff_matrixIcis_ne_zero [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hsep : A.charpoly.Separable) {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔ matrixIcis A x₀ ≠ 0 := by
  obtain ⟨D, hdist, hnorm⟩ := exists_realJordanDecomp_of_separable hsep
  rw [matrixIcis_eq_of_decomp D hdist hnorm x₀]
  exact isIdentifiableAt_iff_icis_ne_zero D hdist hT

/-- Positivity form of the canonical matrix-level identifiability criterion. -/
theorem isIdentifiableAt_iff_matrixIcis_pos [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hsep : A.charpoly.Separable) {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔ 0 < matrixIcis A x₀ := by
  rw [isIdentifiableAt_iff_matrixIcis_ne_zero hsep hT,
    (matrixIcis_nonneg A x₀).lt_iff_ne']

private lemma isIdentifiableAt_iff_krylov_det_ne_zero {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔ (Matrix.of fun i (j : Fin d) ↦ (A ^ j.1 *ᵥ x₀) i).det ≠ 0 := by
  let K : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i (j : Fin d) ↦ (A ^ j.1 *ᵥ x₀) i
  have hrange : LinearMap.range K.mulVecLin =
      Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hmul : K *ᵥ v = ∑ j : Fin d, v j • (A ^ j.1 *ᵥ x₀) := by
        ext i; simp [K, mulVec, dotProduct, mul_comm]
      change K *ᵥ v ∈ _
      rw [hmul]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      have hpow := Matrix.pow_mem_span_range_card A k
      rw [Fintype.card_fin] at hpow
      let ev : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) :=
        { toFun := fun M ↦ M *ᵥ x₀
          map_add' := fun M N ↦ add_mulVec M N x₀
          map_smul' := fun c M ↦ smul_mulVec c M x₀ }
      have hmem : ev (A ^ k) ∈ Submodule.map ev
          (Submodule.span ℝ ((fun j : ℕ ↦ A ^ j) '' (Finset.range d : Set ℕ))) :=
        Submodule.mem_map_of_mem hpow
      rw [Submodule.map_span] at hmem
      refine (Submodule.span_le.mpr ?_) hmem
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      let jFin : Fin d := ⟨j, Finset.mem_range.mp hj⟩
      refine ⟨Pi.single jFin 1, ?_⟩
      ext i
      change (K *ᵥ Pi.single jFin 1) i = (A ^ j *ᵥ x₀) i
      simp [K, mulVec, dotProduct, Pi.single_apply, jFin]
  rw [isIdentifiableAt_iff_span_pow_eq_top hT, ← hrange, LinearMap.range_eq_top]
  constructor
  · intro hsurj hdet0
    obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
    have hinj : Function.Injective K.mulVecLin :=
      LinearMap.injective_iff_surjective.mpr hsurj
    exact hv_ne (hinj (hv0.trans (map_zero K.mulVecLin).symm))
  · intro hdet
    have hunit : IsUnit K := (isUnit_iff_isUnit_det K).mpr (isUnit_iff_ne_zero.mpr hdet)
    intro y
    refine ⟨K⁻¹ *ᵥ y, ?_⟩
    change K *ᵥ (K⁻¹ *ᵥ y) = y
    rw [mulVec_mulVec, mul_nonsing_inv K ((isUnit_iff_isUnit_det K).mp hunit), one_mulVec]

/-- For every `T > 0`, the set of identifiable pairs `(A, x₀)` is open in
`Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)`. -/
theorem isOpen_setOf_isIdentifiableAt {T : ℝ} (hT : 0 < T) :
    IsOpen {p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) | IsIdentifiableAt p.1 p.2 T} := by
  have heq : {p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) | IsIdentifiableAt p.1 p.2 T} =
      (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        (Matrix.of fun i (j : Fin d) ↦ (p.1 ^ j.1 *ᵥ p.2) i).det) ⁻¹' {0}ᶜ :=
    Set.ext fun p ↦ isIdentifiableAt_iff_krylov_det_ne_zero hT
  rw [heq]
  refine isOpen_compl_singleton.preimage ?_
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  change Continuous fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
    ∑ k : Fin d, (p.1 ^ j.1) i k * p.2 k
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  have hpow : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ p.1 ^ j.1) :=
    continuous_fst.pow j.1
  exact (((continuous_apply k).comp ((continuous_apply i).comp hpow)).mul
    ((continuous_apply k).comp continuous_snd))

/-- If `A` has distinct complex eigenvalues and `T > 0`, then `A` is identifiable at Lebesgue
almost every initial condition `x₀ ∈ ℝ^d`. -/
theorem ae_isIdentifiableAt_of_separable {A : Matrix (Fin d) (Fin d) ℝ}
    (hsep : A.charpoly.Separable) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ x₀ ∂(volume : Measure (Fin d → ℝ)), IsIdentifiableAt A x₀ T := by
  obtain ⟨D, hdist, _⟩ := exists_realJordanDecomp_of_separable hsep
  rw [ae_iff]
  have hset : {x₀ : Fin d → ℝ | ¬ IsIdentifiableAt A x₀ T} =
      ⋃ (L : Submodule ℝ (Fin d → ℝ))
        (_ : L ∈ Module.End.invtSubmodule A.mulVecLin ∧ L ≠ ⊤), (L : Set (Fin d → ℝ)) := by
    ext x₀
    simp only [Set.mem_ofPred_eq, isIdentifiableAt_iff_forall_isProperInvariantSubspace hT,
      not_forall, not_not, Set.mem_iUnion, SetLike.mem_coe, isProperInvariantSubspace_iff,
      mem_invtSubmodule_mulVecLin_iff]
  rw [hset]
  exact D.volume_iUnion_proper_invtSubmodule hdist

private lemma pi_gaussianReal_absolutelyContinuous_volume (d : ℕ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ≪ (volume : Measure (Fin d → ℝ)) := by
  have h1 : gaussianReal 0 1 ≪ (volume : Measure ℝ) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous volume _
  rw [volume_pi]
  exact Measure.AbsolutelyContinuous.pi fun _ ↦ h1

/-- If `A` has distinct complex eigenvalues and `T > 0`, then `A` is identifiable at Gaussian
almost every initial condition `x₀ ~ N(0, I_d)`. -/
theorem ae_isIdentifiableAt_of_separable_gaussian {A : Matrix (Fin d) (Fin d) ℝ}
    (hsep : A.charpoly.Separable) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ x₀ ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1), IsIdentifiableAt A x₀ T :=
  (pi_gaussianReal_absolutelyContinuous_volume d).ae_le (ae_isIdentifiableAt_of_separable hsep hT)

/-- For every `T > 0`, `(A, x₀)` is identifiable for Lebesgue almost every pair
`(A, x₀) ∈ M_{d × d}(ℝ) × ℝ^d`. -/
theorem ae_prod_isIdentifiableAt {T : ℝ} (hT : 0 < T) :
    ∀ᵐ p ∂((volume : Measure (Matrix (Fin d) (Fin d) ℝ)).prod (volume : Measure (Fin d → ℝ))),
      IsIdentifiableAt p.1 p.2 T := by
  rw [Measure.ae_prod_iff_ae_ae (isOpen_setOf_isIdentifiableAt hT).measurableSet]
  have hA : ∀ᵐ A ∂(volume : Measure (Matrix (Fin d) (Fin d) ℝ)), A.charpoly.Separable := by
    rw [ae_iff]; exact volume_compl_setOf_charpoly_separable
  exact hA.mono fun _ hsep ↦ ae_isIdentifiableAt_of_separable hsep hT

/-- For every `T > 0`, `(A, x₀)` is identifiable almost surely under the independent standard
Gaussian matrix and initial-state law. -/
theorem ae_prod_isIdentifiableAt_gaussian {T : ℝ} (hT : 0 < T) :
    ∀ᵐ p ∂((stdGaussianMatrix d d).prod (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)),
      IsIdentifiableAt p.1 p.2 T := by
  rw [Measure.ae_prod_iff_ae_ae (isOpen_setOf_isIdentifiableAt hT).measurableSet]
  have hA : ∀ᵐ A ∂stdGaussianMatrix d d, A.charpoly.Separable := by
    rw [ae_iff]; exact stdGaussianMatrix_compl_setOf_charpoly_separable
  exact hA.mono fun _ hsep ↦ ae_isIdentifiableAt_of_separable_gaussian hsep hT

end MatrixIcis

/-! ### 2. Borel measurability of `matrixIcis` on symmetric matrices -/

section MeasurabilityOnSymm

variable {d : ℕ}

private def lagrangeProj (A : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian}) (i : Fin d) :
    Matrix (Fin d) (Fin d) ℝ :=
  (((List.finRange d).filter (· ≠ i)).map fun j ↦
    (A.2.eigenvalues i - A.2.eigenvalues j)⁻¹ •
      (A.1 - A.2.eigenvalues j • (1 : Matrix (Fin d) (Fin d) ℝ))).prod

private lemma measurable_list_prod_matrix {α : Type*} [MeasurableSpace α]
    (L : List (α → Matrix (Fin d) (Fin d) ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a ↦ (L.map (fun f ↦ f a)).prod) := by
  induction L with
  | nil => simp
  | cons f tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hf : Measurable f := hL f (List.mem_cons_self ..)
    have htl : Measurable (fun a ↦ (tl.map (fun g ↦ g a)).prod) :=
      ih fun g hg ↦ hL g (List.mem_cons_of_mem f hg)
    exact hf.mul htl

private lemma measurable_lagrangeProj (i : Fin d) :
    Measurable (fun A : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} ↦ lagrangeProj A i) := by
  let L : List ({M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} → Matrix (Fin d) (Fin d) ℝ) :=
    ((List.finRange d).filter (· ≠ i)).map fun j A ↦
      (A.2.eigenvalues i - A.2.eigenvalues j)⁻¹ •
        (A.1 - A.2.eigenvalues j • (1 : Matrix (Fin d) (Fin d) ℝ))
  have heq : (fun A : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} ↦ lagrangeProj A i) =
      fun A ↦ (L.map fun f ↦ f A).prod := by
    funext A; simp [lagrangeProj, L, List.map_map, Function.comp_def]
  rw [heq]
  refine measurable_list_prod_matrix L fun f hf ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
  have heig : ∀ k : Fin d,
      Measurable (fun A : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} ↦ A.2.eigenvalues k) :=
    fun k ↦ (measurable_pi_apply k).comp Matrix.measurable_eigenvalues
  have hsc : Measurable (fun A : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} ↦
      (A.2.eigenvalues i - A.2.eigenvalues j)⁻¹) := ((heig i).sub (heig j)).inv
  have hmat : Measurable (fun A : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} ↦
      A.1 - A.2.eigenvalues j • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [Matrix.measurable_iff]
    intro r c
    change Measurable fun A : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} ↦
      A.1 r c - A.2.eigenvalues j * (1 : Matrix (Fin d) (Fin d) ℝ) r c
    exact (Matrix.measurable_apply.comp measurable_subtype_coe).sub ((heig j).mul_const _)
  exact hsc.smul hmat

private lemma lagrangeProj_mulVec_eigenvectorBasis
    (A : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian})
    (hinj : Function.Injective A.2.eigenvalues) (i k : Fin d) :
    lagrangeProj A i *ᵥ ⇑(A.2.eigenvectorBasis k) =
      if k = i then ⇑(A.2.eigenvectorBasis i) else 0 := by
  have heig : A.1 *ᵥ ⇑(A.2.eigenvectorBasis k) =
      A.2.eigenvalues k • ⇑(A.2.eigenvectorBasis k) := A.2.mulVec_eigenvectorBasis k
  have hlist : ∀ l : List (Fin d),
      (l.map fun j ↦ (A.2.eigenvalues i - A.2.eigenvalues j)⁻¹ •
          (A.1 - A.2.eigenvalues j • (1 : Matrix (Fin d) (Fin d) ℝ))).prod *ᵥ
        ⇑(A.2.eigenvectorBasis k) =
      (l.map fun j ↦ (A.2.eigenvalues i - A.2.eigenvalues j)⁻¹ *
          (A.2.eigenvalues k - A.2.eigenvalues j)).prod • ⇑(A.2.eigenvectorBasis k) := by
    intro l
    induction l with
    | nil => simp
    | cons j tl ih =>
      simp only [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul]
      rw [smul_mulVec, sub_mulVec, heig, smul_mulVec, one_mulVec, ← sub_smul, smul_smul,
        smul_smul]
      congr 1; ring
  rw [lagrangeProj, hlist]
  split_ifs with hki
  · subst hki
    have hprod : (((List.finRange d).filter (· ≠ k)).map fun j ↦
        (A.2.eigenvalues k - A.2.eigenvalues j)⁻¹ *
          (A.2.eigenvalues k - A.2.eigenvalues j)).prod = 1 := by
      refine List.prod_eq_one fun x hx ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hne : j ≠ k := by simpa using (List.mem_filter.mp hj).2
      have hsub : A.2.eigenvalues k - A.2.eigenvalues j ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hne (hinj heq).symm
      exact inv_mul_cancel₀ hsub
    rw [hprod, one_smul]
  · have hmem : (0 : ℝ) ∈ ((List.finRange d).filter (· ≠ i)).map fun j ↦
        (A.2.eigenvalues i - A.2.eigenvalues j)⁻¹ *
          (A.2.eigenvalues k - A.2.eigenvalues j) := by
      refine List.mem_map.mpr ⟨k, ?_, by simp⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hki⟩
    rw [List.prod_eq_zero hmem, zero_smul]

private def spectralRealJordanDecomp {A : Matrix (Fin d) (Fin d) ℝ} (hH : A.IsHermitian) :
    RealJordanDecomp A where
  kReal := d
  kComplex := 0
  dim_eq := by omega
  realEig := hH.eigenvalues
  complexRe := Fin.elim0
  complexIm := Fin.elim0
  Q := hH.eigenvectorUnitary.1
  isUnit_Q := by
    have hQ : hH.eigenvectorUnitary.1 ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [mem_orthogonalGroup_iff]
      have hU := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
      rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU
    rw [isUnit_iff_isUnit_det]
    exact IsUnit.of_mul_eq_one hH.eigenvectorUnitary.1ᵀ.det
      (by rw [← det_mul, (mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ, det_one])
  eq_conj := by
    have hQ : hH.eigenvectorUnitary.1 ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [mem_orthogonalGroup_iff]
      have hU := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
      rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU
    have hQ_inv : hH.eigenvectorUnitary.1⁻¹ = hH.eigenvectorUnitary.1ᵀ :=
      Matrix.inv_eq_right_inv ((mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ)
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hstarU : (star hH.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℝ) =
        hH.eigenvectorUnitary.1⁻¹ := by
      rw [hQ_inv, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    have hd0 : d + 2 * 0 = d := by omega
    let e0 := RealJordanDecomp.mkDimEquiv d 0 hd0
    have hJ : RealJordanDecomp.mkJordanMatrix d 0 hd0 hH.eigenvalues Fin.elim0 Fin.elim0 =
        diagonal hH.eigenvalues := by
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
    rw [hJ, ← hstarU]
    simpa [Function.comp_def] using hspec

private lemma matrixIcis_eq_inf_lagrangeProj [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hH : A.IsHermitian) (hsep : A.charpoly.Separable) (x₀ : Fin d → ℝ) :
    matrixIcis A x₀ =
      Finset.univ.inf' ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
        (fun i : Fin d ↦ ‖WithLp.toLp 2 (lagrangeProj ⟨A, hH⟩ i *ᵥ x₀)‖) := by
  let D := spectralRealJordanDecomp hH
  have hQ_orth : D.Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff]
    have hU := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU
  have hinj : Function.Injective hH.eigenvalues := by
    have hdist := D.hasDistinctEigenvalues_iff_separable.mpr hsep
    exact (RealJordanDecomp.hasDistinctEigenvalues_iff.mp hdist).1
  rw [matrixIcis_eq_of_orthogonal_real hsep D rfl hQ_orth x₀]
  congr 1
  funext i
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x₀
  have hx₀ : x₀ = ∑ k : Fin d, ⟪hH.eigenvectorBasis k, z⟫ • ⇑(hH.eigenvectorBasis k) := by
    have hz := (hH.eigenvectorBasis.sum_repr' z).symm
    ext r
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) hz
    simpa [z] using hr
  have hproj : lagrangeProj ⟨A, hH⟩ i *ᵥ x₀ =
      ⟪hH.eigenvectorBasis i, z⟫ • ⇑(hH.eigenvectorBasis i) := by
    conv_lhs => rw [hx₀]
    rw [mulVec_sum, Finset.sum_eq_single i]
    · rw [mulVec_smul, lagrangeProj_mulVec_eigenvectorBasis ⟨A, hH⟩ hinj i i, ite_eq_left rfl]
    · intro k _ hki
      rw [mulVec_smul, lagrangeProj_mulVec_eigenvectorBasis ⟨A, hH⟩ hinj i k, ite_eq_right hki,
        smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hnorm : ‖WithLp.toLp 2 (lagrangeProj ⟨A, hH⟩ i *ᵥ x₀)‖ =
      |⟪hH.eigenvectorBasis i, z⟫| := by
    have hlp : WithLp.toLp 2 (lagrangeProj ⟨A, hH⟩ i *ᵥ x₀) =
        ⟪hH.eigenvectorBasis i, z⟫ • hH.eigenvectorBasis i := by
      ext r; simp [hproj]
    rw [hlp, norm_smul, Real.norm_eq_abs, hH.eigenvectorBasis.orthonormal.1 i, mul_one]
  rw [hnorm]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [D, spectralRealJordanDecomp, mulVec, dotProduct, transpose_apply, z]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hentry : hH.eigenvectorUnitary.1 r i = ⇑(hH.eigenvectorBasis i) r :=
    hH.eigenvectorUnitary_apply r i
  rw [hentry, mul_comm]

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.inf' hs fun i ↦ f i a) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hit ht ih =>
    have h1 : Measurable (f i) := hf i (Finset.mem_cons_self i t)
    have h2 : Measurable (fun a ↦ t.inf' ht fun j ↦ f j a) :=
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a ↦ (t.cons i hit).inf' ⟨i, Finset.mem_cons_self i t⟩ fun j ↦ f j a) =
        fun a ↦ min (f i a) (t.inf' ht fun j ↦ f j a) := by
      funext a; exact Finset.inf'_cons (f := fun j ↦ f j a) ht
    rw [heq]
    exact h1.min h2

private lemma measurable_mulVec_of_measurable {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin d) (Fin d) ℝ} {v : α → Fin d → ℝ}
    (hM : Measurable M) (hv : Measurable v) : Measurable (fun a ↦ M a *ᵥ v a) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  have hrow : (fun a ↦ (M a *ᵥ v a) r) = fun a ↦ ∑ k : Fin d, M a r k * v a k :=
    funext fun _ ↦ rfl
  rw [hrow]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact (Matrix.measurable_apply.comp hM).mul ((measurable_pi_apply k).comp hv)

private lemma continuous_matrix_transpose (d : ℕ) :
    Continuous (Matrix.transpose : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

/-- Joint Borel measurability of `matrixIcis` restricted to symmetric matrices:
`(A, x₀) ↦ if A.IsSymm then matrixIcis A x₀ else 0` is Borel measurable on
`Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)`. -/
theorem measurable_matrixIcis_on_symm :
    Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
      if p.1.IsSymm then matrixIcis p.1 p.2 else 0) := by
  classical
  by_cases hd : d = 0
  · subst hd
    have hzero : (fun p : Matrix (Fin 0) (Fin 0) ℝ × (Fin 0 → ℝ) ↦
        if p.1.IsSymm then matrixIcis p.1 p.2 else 0) = 0 := by
      funext ⟨A, x₀⟩
      simp only [Pi.zero_apply]
      split_ifs with h
      · obtain ⟨D, _, _⟩ := exists_orthogonal_realJordanDecomp_of_isSymm h
        have hsep : A.charpoly.Separable := by
          rw [D.charpoly_eq]
          have h1 : D.kReal = 0 := by have := D.dim_eq; omega
          have h2 : D.kComplex = 0 := by have := D.dim_eq; omega
          simp [h1, h2]
        rw [matrixIcis_eq_of_decomp D (D.hasDistinctEigenvalues_iff_separable.mpr hsep)
          (D.isComplexUnitNormalized_of_mem_orthogonalGroup (by have := D.dim_eq; omega)
            (by rw [mem_orthogonalGroup_iff]; ext i; exact Fin.elim0 i)) x₀,
          D.icis_def, dite_eq_right]
        rintro ⟨k, _⟩
        have hnb : D.numBlocks = 0 := by have := D.dim_eq; rw [D.numBlocks_def]; omega
        exact Fin.elim0 (hnb ▸ k)
      · rfl
    rw [hzero]; exact measurable_const
  · have : NeZero d := ⟨hd⟩
    have hclosed : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A.IsHermitian} := by
      have heq : {A : Matrix (Fin d) (Fin d) ℝ | A.IsHermitian} =
          {A : Matrix (Fin d) (Fin d) ℝ | Aᵀ = A} := by
        ext A; simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      rw [heq]
      exact isClosed_eq (continuous_matrix_transpose d) continuous_id
    have hS_meas : MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ |
        A.IsSymm ∧ A.charpoly.Separable} := by
      have heq : {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm} =
          {A : Matrix (Fin d) (Fin d) ℝ | A.IsHermitian} := by
        ext A; simp [IsHermitian, IsSymm, conjTranspose_eq_transpose_of_trivial]
      rw [show {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm ∧ A.charpoly.Separable} =
          {A | A.IsSymm} ∩ {A | A.charpoly.Separable} from rfl, heq]
      exact hclosed.measurableSet.inter isOpen_setOf_charpoly_separable.measurableSet
    let g : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} × (Fin d → ℝ) → ℝ := fun p ↦
      Finset.univ.inf' ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
        (fun i : Fin d ↦ ‖WithLp.toLp 2 (lagrangeProj p.1 i *ᵥ p.2)‖)
    have hg_meas : Measurable g := by
      refine measurable_finset_inf' ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩ _ fun i _ ↦ ?_
      have hmul : Measurable (fun p : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} ×
          (Fin d → ℝ) ↦ lagrangeProj p.1 i *ᵥ p.2) :=
        measurable_mulVec_of_measurable ((measurable_lagrangeProj i).comp measurable_fst)
          measurable_snd
      exact continuous_norm.measurable.comp ((WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hmul)
    let f : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) → ℝ := fun p ↦
      if h : p.1.IsHermitian then g (⟨p.1, h⟩, p.2) else 0
    have hf_meas : Measurable f := by
      intro t ht
      have hprod_meas : MeasurableSet
          ({A : Matrix (Fin d) (Fin d) ℝ | A.IsHermitian} ×ˢ (Set.univ : Set (Fin d → ℝ))) :=
        hclosed.measurableSet.prod MeasurableSet.univ
      have hemb : MeasurableEmbedding (fun p :
          {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} × (Fin d → ℝ) ↦ (p.1.1, p.2)) :=
        (MeasurableEmbedding.subtype_coe hclosed.measurableSet).prodMap MeasurableEmbedding.id
      have hpre : f ⁻¹' t =
          ((fun p : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} × (Fin d → ℝ) ↦ (p.1.1, p.2))
            '' (g ⁻¹' t)) ∪
          (({A : Matrix (Fin d) (Fin d) ℝ | A.IsHermitian} ×ˢ Set.univ)ᶜ ∩
            if (0 : ℝ) ∈ t then Set.univ else ∅) := by
        ext ⟨A, x₀⟩
        by_cases hH : A.IsHermitian
        · simp only [Set.mem_preimage, f, hH, ↓reduceDIte, Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true,
            Set.mem_ofPred_eq, not_true_eq_false, false_and, or_false]
          refine ⟨fun hg ↦ ⟨(⟨A, hH⟩, x₀), hg, rfl⟩, ?_⟩
          rintro ⟨⟨⟨A', h'⟩, y⟩, hg, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact hg
        · simp only [Set.mem_preimage, f, hH, ↓reduceDIte, Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true,
            Set.mem_ofPred_eq, not_false_eq_true, true_and]
          constructor
          · intro h0; right; simp only [h0, ↓reduceIte, Set.mem_univ]
          · rintro (⟨⟨⟨A', h'⟩, y⟩, _, hEq⟩ | h0)
            · exact absurd ((Prod.mk.inj hEq).1 ▸ h') hH
            · by_contra hnot; simp only [hnot, ↓reduceIte, Set.mem_empty_iff_false] at h0
      rw [hpre]
      exact (hemb.measurableSet_image.mpr (hg_meas ht)).union
        (hprod_meas.compl.inter (by split_ifs <;> simp))
    let Sprod : Set (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :=
      {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm ∧ A.charpoly.Separable} ×ˢ Set.univ
    have heq_ind : (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        if p.1.IsSymm then matrixIcis p.1 p.2 else 0) = Sprod.indicator f := by
      funext ⟨A, x₀⟩
      by_cases hsymm : A.IsSymm
      · have hH : A.IsHermitian := by
          rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsymm
        by_cases hsep : A.charpoly.Separable
        · have hmem : (A, x₀) ∈ Sprod := ⟨⟨hsymm, hsep⟩, trivial⟩
          rw [Set.indicator_of_mem hmem]
          simp only [hsymm, ↓reduceIte, f, hH, ↓reduceDIte]
          exact matrixIcis_eq_inf_lagrangeProj hH hsep x₀
        · have hnotmem : (A, x₀) ∉ Sprod := fun h ↦ hsep h.1.2
          rw [Set.indicator_of_notMem hnotmem]
          simp only [hsymm, ↓reduceIte, matrixIcis_eq_zero_of_not_separable hsep]
      · have hnotmem : (A, x₀) ∉ Sprod := fun h ↦ hsymm h.1.1
        rw [Set.indicator_of_notMem hnotmem]
        simp only [hsymm, ↓reduceIte]
    rw [heq_ind]
    exact hf_meas.indicator (hS_meas.prod MeasurableSet.univ)

end MeasurabilityOnSymm

/-! ### 3. Haar-to-sphere pushforward and Haar second-moment identity -/

section HaarSpherePushforward

private lemma nontrivial_euclideanSpace (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by simpa using congrArg (fun x ↦ x 0) h⟩⟩

/-- Pushforward of normalized Haar measure on `O(ℝ^d)` under evaluation at any unit vector
`u₀ ∈ S^{d-1}` equals the uniform probability measure on `S^{d-1}`. -/
theorem map_orthogonalHaarMeasure_apply_sphere {d : ℕ} [NeZero d]
    (u₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun g ↦ Convex.toHomeomorphSphere g u₀) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E := nontrivial_euclideanSpace d
  let eval₀ : (E ≃ₗᵢ[ℝ] E) → sphere (0 : E) 1 := fun g ↦ Convex.toHomeomorphSphere g u₀
  have heval_cont : Continuous eval₀ :=
    Convex.continuous_toHomeomorphSphere_prod.comp (continuous_id.prodMk continuous_const)
  have : IsProbabilityMeasure ((Convex.orthogonalHaarMeasure E).map eval₀) :=
    (Measure.isProbabilityMeasure_map_iff heval_cont.measurable.aemeasurable).mpr inferInstance
  have hinv1 : Convex.IsGroupInvariantMeasure (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E))
      ((Convex.orthogonalHaarMeasure E).map eval₀) := by
    intro h _
    rw [Measure.map_map (Convex.measurable_toHomeomorphSphere h) heval_cont.measurable]
    have hcomp : Convex.toHomeomorphSphere h ∘ eval₀ = eval₀ ∘ (fun g : E ≃ₗᵢ[ℝ] E ↦ h * g) := by
      funext g; simp [eval₀]
    have hmul : Measurable (fun g : E ≃ₗᵢ[ℝ] E ↦ h * g) :=
      (continuous_const.mul continuous_id).measurable
    rw [hcomp, ← Measure.map_map heval_cont.measurable hmul,
      MeasureTheory.map_mul_left_eq_self (Convex.orthogonalHaarMeasure E) h]
  have hinv2 : Convex.IsGroupInvariantMeasure (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E))
      (uniformSphereMeasure E) := by
    intro h _
    exact h.map_uniformSphereMeasure
  have htop := Convex.isClosedOrthogonalSubgroup_top (E := E)
  rw [htop.measure_eq_iff_forall_isGroupInvariantSphereFun hinv1 hinv2]
  intro f hf
  have hconst : ∀ u : sphere (0 : E) 1, f u = f u₀ := fun u ↦ by
    have hnorm : ‖(u : E)‖ = ‖(u₀ : E)‖ := by
      rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp u₀.2]
    let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((u : E) - (u₀ : E)))ᗮ.reflection
    have hRu : Convex.toHomeomorphSphere R u = u₀ := Subtype.ext (Submodule.reflection_sub hnorm)
    rw [← hRu, hf.apply_eq (Subgroup.mem_top R) u]
  simp_rw [hconst]
  simp [integral_const]

/-- Orthogonal matrix associated to a linear isometric equivalence of `EuclideanSpace ℝ (Fin d)`
in the standard coordinate basis. -/
def orthMatrixOfEquiv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ g (EuclideanSpace.single j 1) i

/-- Definitional unfolding of `orthMatrixOfEquiv`. -/
theorem orthMatrixOfEquiv_def {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    orthMatrixOfEquiv g = Matrix.of fun i j ↦ g (EuclideanSpace.single j 1) i := by rfl

@[simp] theorem orthMatrixOfEquiv_apply {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    orthMatrixOfEquiv g i j = g (EuclideanSpace.single j 1) i := by
  rw [orthMatrixOfEquiv_def, Matrix.of_apply]

/-- Action of `orthMatrixOfEquiv g` on coordinate vectors matches `g`. -/
theorem orthMatrixOfEquiv_mulVec {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ) :
    orthMatrixOfEquiv g *ᵥ x = fun i ↦ g (WithLp.toLp 2 x) i := by
  have hx : WithLp.toLp 2 x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext r
    simp [EuclideanSpace.single, Pi.single_apply]
  ext i
  rw [hx, map_sum]
  change (∑ j : Fin d, orthMatrixOfEquiv g i j * x j) =
    (∑ j : Fin d, g (x j • EuclideanSpace.single j (1 : ℝ))) i
  have hsum : (∑ j : Fin d, g (x j • EuclideanSpace.single j (1 : ℝ))) i =
      ∑ j : Fin d, g (x j • EuclideanSpace.single j (1 : ℝ)) i :=
    map_sum (EuclideanSpace.proj i)
      (fun j : Fin d ↦ g (x j • EuclideanSpace.single j (1 : ℝ))) Finset.univ
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, orthMatrixOfEquiv_apply]
  change g (EuclideanSpace.single j 1) i * x j = x j * g (EuclideanSpace.single j 1) i
  ring

/-- Transpose of `orthMatrixOfEquiv g` equals `orthMatrixOfEquiv g.symm`. -/
theorem orthMatrixOfEquiv_transpose {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (orthMatrixOfEquiv g)ᵀ = orthMatrixOfEquiv g.symm := by
  ext i j
  rw [transpose_apply, orthMatrixOfEquiv_apply, orthMatrixOfEquiv_apply]
  have h1 : g (EuclideanSpace.single i 1) j =
      ⟪EuclideanSpace.single j (1 : ℝ), g (EuclideanSpace.single i 1)⟫ := by
    rw [EuclideanSpace.inner_single_left]; simp
  have h2 : g.symm (EuclideanSpace.single j 1) i =
      ⟪g.symm (EuclideanSpace.single j 1), EuclideanSpace.single i (1 : ℝ)⟫ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [h1, h2, ← g.inner_map_map (g.symm (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1),
    g.apply_symm_apply]

/-- `orthMatrixOfEquiv` is multiplicative. -/
theorem orthMatrixOfEquiv_mul {d : ℕ}
    (g h : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    orthMatrixOfEquiv (g * h) = orthMatrixOfEquiv g * orthMatrixOfEquiv h := by
  ext i j
  have h1 := congrFun (orthMatrixOfEquiv_mulVec (g * h) (Pi.single j 1)) i
  have h2 := congrFun (orthMatrixOfEquiv_mulVec g (fun k ↦ h (EuclideanSpace.single j 1) k)) i
  have hsingle : WithLp.toLp 2 (Pi.single j (1 : ℝ)) = EuclideanSpace.single j 1 := by
    ext r; simp [EuclideanSpace.single, Pi.single_apply]
  have hmul : (orthMatrixOfEquiv g * orthMatrixOfEquiv h) *ᵥ Pi.single j 1 =
      orthMatrixOfEquiv g *ᵥ (orthMatrixOfEquiv h *ᵥ Pi.single j 1) :=
    (mulVec_mulVec (Pi.single j 1) (orthMatrixOfEquiv g) (orthMatrixOfEquiv h)).symm
  have hcol : ∀ M : Matrix (Fin d) (Fin d) ℝ, (M *ᵥ Pi.single j 1) i = M i j := fun M ↦ by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [← hcol (orthMatrixOfEquiv (g * h)), ← hcol (orthMatrixOfEquiv g * orthMatrixOfEquiv h),
    hmul, h1, hsingle, orthMatrixOfEquiv_mulVec h, hsingle]
  exact h2.symm

/-- `orthMatrixOfEquiv 1 = 1`. -/
theorem orthMatrixOfEquiv_one {d : ℕ} :
    orthMatrixOfEquiv (1 : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 := by
  ext i j; simp [orthMatrixOfEquiv_apply, EuclideanSpace.single, Matrix.one_apply]

/-- `orthMatrixOfEquiv g` lies in `Matrix.orthogonalGroup (Fin d) ℝ`. -/
theorem orthMatrixOfEquiv_mem {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    orthMatrixOfEquiv g ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [mem_orthogonalGroup_iff, orthMatrixOfEquiv_transpose, ← orthMatrixOfEquiv_mul]
  change orthMatrixOfEquiv (g * g⁻¹) = 1
  rw [mul_inv_cancel, orthMatrixOfEquiv_one]

/-- Continuity of `orthMatrixOfEquiv`. -/
theorem continuous_orthMatrixOfEquiv (d : ℕ) : Continuous (orthMatrixOfEquiv (d := d)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have h : (fun g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) ↦
      orthMatrixOfEquiv g i j) =
      (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ∘ (fun g ↦ g (EuclideanSpace.single j 1)) := by
    funext g; exact orthMatrixOfEquiv_apply g i j
  rw [h]
  exact (PiLp.continuous_apply 2 _ i).comp
    (Convex.continuous_linearIsometryEquiv_apply_prod.comp (continuous_id.prodMk continuous_const))

private def ofOrthogonalMatrix {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (Q *ᵥ (fun i ↦ x i))
  invFun x := WithLp.toLp 2 (Qᵀ *ᵥ (fun i ↦ x i))
  left_inv x := by
    ext i
    exact congrFun (by rw [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ,
      one_mulVec] : Qᵀ *ᵥ (Q *ᵥ fun j ↦ x j) = fun j ↦ x j) i
  right_inv x := by
    ext i
    exact congrFun (by rw [mulVec_mulVec, (mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ,
      one_mulVec] : Q *ᵥ (Qᵀ *ᵥ fun j ↦ x j) = fun j ↦ x j) i
  map_add' x y := by
    ext i
    exact congrFun (mulVec_add Q (fun j ↦ x j) (fun j ↦ y j)) i
  map_smul' c x := by
    ext i
    exact congrFun (mulVec_smul Q c (fun j ↦ x j)) i
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    exact sum_sq_mulVec_orthogonal hQ (fun i ↦ x i)

/-- Exact Haar second-moment identity: for any symmetric matrix `A` with separable characteristic
polynomial and any `x₀ ∈ ℝ^d`, the Haar average over `O(ℝ^d)` of `(matrixIcis A (g⁻¹ x₀))²`
equals `‖x₀‖² · E_{U ~ Unif(S^{d-1})}[min_i U_i²]`. -/
theorem integral_matrixIcis_sq_orthogonalHaarMeasure {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hSymm : A.IsSymm) (hsep : A.charpoly.Separable)
    (x₀ : Fin d → ℝ) :
    (∫ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (matrixIcis A (fun i ↦ (g.symm (WithLp.toLp 2 x₀)) i)) ^ 2
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))) =
      (∑ i : Fin d, (x₀ i) ^ 2) *
        ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨D, hk, hQ, _⟩ := exists_orthogonal_realJordanDecomp_of_isSymm hSymm
  have hQ_t : D.Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  let q : E ≃ₗᵢ[ℝ] E := ofOrthogonalMatrix hQ_t
  let z₀ : E := WithLp.toLp 2 x₀
  have hnorm_sq : ‖z₀‖ ^ 2 = ∑ i : Fin d, (x₀ i) ^ 2 := by
    simpa [z₀] using EuclideanSpace.real_norm_sq_eq z₀
  have hpt : ∀ g : E ≃ₗᵢ[ℝ] E,
      (matrixIcis A (fun i ↦ (g.symm z₀) i)) ^ 2 =
        vecMinCoordSq (fun i ↦ ((q * g⁻¹) z₀) i) := fun g ↦ by
    rw [matrixIcis_sq_eq_vecMinCoordSq_of_orthogonal_real hsep D hk hQ]
    rfl
  change (∫ g : E ≃ₗᵢ[ℝ] E, (matrixIcis A (fun i ↦ (g.symm z₀) i)) ^ 2
      ∂Convex.orthogonalHaarMeasure E) = _
  simp_rw [hpt]
  by_cases hz : z₀ = 0
  · have hx0 : ∀ i : Fin d, x₀ i = 0 := fun i ↦ by
      simpa [z₀] using congrArg (fun v : E ↦ v i) hz
    have hzero_fun : ∀ g : E ≃ₗᵢ[ℝ] E, vecMinCoordSq (fun i ↦ ((q * g⁻¹) z₀) i) = 0 := fun g ↦ by
      rw [hz, map_zero]
      exact vecMinCoordSq_zero
    simp_rw [hzero_fun, hx0]
    simp only [integral_zero, zero_pow two_ne_zero, Finset.sum_const_zero, zero_mul]
  · have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz
    let u₀ : sphere (0 : E) 1 := ⟨‖z₀‖⁻¹ • z₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']⟩
    have hz_eq : z₀ = ‖z₀‖ • (u₀ : E) := by
      simp [u₀, smul_smul, mul_inv_cancel₀ hpos.ne']
    have hscale : ∀ h : E ≃ₗᵢ[ℝ] E,
        vecMinCoordSq (fun i ↦ (h z₀) i) =
          ‖z₀‖ ^ 2 * sphereMinCoordSq (Convex.toHomeomorphSphere h u₀) := fun h ↦ by
      conv_lhs => rw [hz_eq, map_smul]
      have hvec : (fun i : Fin d ↦ (‖z₀‖ • h u₀.1) i) =
          ‖z₀‖ • fun i : Fin d ↦ (Convex.toHomeomorphSphere h u₀).1 i := rfl
      rw [hvec, vecMinCoordSq_smul, sphereMinCoordSq_def]
    simp_rw [hscale, integral_const_mul, ← hnorm_sq]
    congr 1
    let eval₁ : (E ≃ₗᵢ[ℝ] E) → sphere (0 : E) 1 :=
      fun g ↦ Convex.toHomeomorphSphere (q * g⁻¹) u₀
    have heval₁_cont : Continuous eval₁ :=
      Convex.continuous_toHomeomorphSphere_prod.comp
        ((continuous_const.mul continuous_inv).prodMk continuous_const)
    have : Nontrivial E := nontrivial_euclideanSpace d
    have : IsProbabilityMeasure ((Convex.orthogonalHaarMeasure E).map eval₁) :=
      (Measure.isProbabilityMeasure_map_iff heval₁_cont.measurable.aemeasurable).mpr inferInstance
    have hmap_eq : (Convex.orthogonalHaarMeasure E).map eval₁ = uniformSphereMeasure E := by
      have hinv1 : Convex.IsGroupInvariantMeasure (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E))
          ((Convex.orthogonalHaarMeasure E).map eval₁) := by
        intro h _
        rw [Measure.map_map (Convex.measurable_toHomeomorphSphere h) heval₁_cont.measurable]
        let r : E ≃ₗᵢ[ℝ] E := q⁻¹ * h⁻¹ * q
        have hcomp : Convex.toHomeomorphSphere h ∘ eval₁ =
            eval₁ ∘ (fun g : E ≃ₗᵢ[ℝ] E ↦ g * r) := by
          funext g
          ext i
          simp only [Function.comp_apply, eval₁, Convex.toHomeomorphSphere_apply, r,
            _root_.mul_inv_rev, inv_inv, mul_assoc]
          have hq : q * (q⁻¹ * (h * (q * g⁻¹))) = h * (q * g⁻¹) := by
            rw [← mul_assoc q q⁻¹, mul_inv_cancel, one_mul]
          exact congrArg (fun k : E ≃ₗᵢ[ℝ] E ↦ k u₀.1 i) hq.symm
        have hmul : Measurable (fun g : E ≃ₗᵢ[ℝ] E ↦ g * r) :=
          (continuous_id.mul continuous_const).measurable
        rw [hcomp, ← Measure.map_map heval₁_cont.measurable hmul,
          MeasureTheory.map_mul_right_eq_self (Convex.orthogonalHaarMeasure E) r]
      have hinv2 : Convex.IsGroupInvariantMeasure (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E))
          (uniformSphereMeasure E) := fun h _ ↦ h.map_uniformSphereMeasure
      have htop := Convex.isClosedOrthogonalSubgroup_top (E := E)
      rw [htop.measure_eq_iff_forall_isGroupInvariantSphereFun hinv1 hinv2]
      intro f hf
      have hconst : ∀ u : sphere (0 : E) 1, f u = f u₀ := fun u ↦ by
        have hnorm : ‖(u : E)‖ = ‖(u₀ : E)‖ := by
          rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp u₀.2]
        let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((u : E) - (u₀ : E)))ᗮ.reflection
        have hRu : Convex.toHomeomorphSphere R u = u₀ :=
          Subtype.ext (Submodule.reflection_sub hnorm)
        rw [← hRu, hf.apply_eq (Subgroup.mem_top R) u]
      simp_rw [hconst]
      simp [integral_const]
    rw [← hmap_eq, integral_map heval₁_cont.measurable.aemeasurable
      continuous_sphereMinCoordSq.aestronglyMeasurable]

end HaarSpherePushforward

end Papers.arxiv_2103_05660
