module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Lion, Liang Zhang, Bingcong Li, Niao
   He, "PoLAR: Polar-Decomposed Low-Rank Adapter Representation", arXiv:2506.03133 (v1),
   https://arxiv.org/abs/2506.03133v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Matrix Inequalities and Principal-Angle Identities for PoLAR

Deterministic matrix lemmas from Appendix A of Kai Lion, Liang Zhang, Bingcong Li, and Niao He,
*PoLAR: Polar-Decomposed Low-Rank Adapter Representation* (`arXiv:2506.03133v1`), inside
`namespace Papers.arxiv_2506_03133`:

* `inv_one_add_ge_one_sub`: Appendix A.2 Lemma (`apdx.lemma.inverse`),
  `(1 + A)⁻¹ ≥ 1 - A` in Loewner order for PSD `A`.
* `principalCosines_range_eq_singularValue`, `gram_add_compl_eq_one`,
  `singularValue_sq_add_compl_rev_eq_one`, `singularValue_sq_le_of_mul_transpose_le`:
  principal-angle cosines (`app:pabs`), the corrected reverse-order singular-value identity
  `σ_k(Φ)^2 + σ_{r-1-k}(Ω)^2 = 1` repairing `lemma.apdx.sin-cos`, Loewner monotonicity of
  Gram singular values, and `erratum_sinCos_same_index_counterexample`.
* `trace_diagonal_mul_hermitian_mul_ge`: Appendix A.2 Lemma (`lemma.apdx.trace-lower-bound`),
  `λ_min(S) * tr(P Q) ≤ tr(P S Q)` for nonnegative diagonals `P, Q`.
* `minPosSingularValue_mul_ge`, `minEigenvalue_quad_sandwich_ge`: Appendix A.2 Lemma
  (`apdx.lemma.aux888`), `σ_min(A * B) ≥ σ_min(A) * σ_min(B)`, and the quadratic sandwich
  spectral lower bound used in alignment ascent.
* `whitenedLoRA_mse_eq_mf`, `whitenedPoLAR_mse_eq_mf`,
  `erratum_whitenedData_sign_counterexample`: Appendix A.3 whitened-data MSE equivalence
  (`appdx:whitened-data`) with repaired sign `Λ' = A Dᵀ - W₀` and counterexample to `W₀ - Λ`.

## Source correspondence

* `appendix/useful_facts_v1.tex:8-18`:
  `principalCosines_range_eq_singularValue`.
* `appendix/useful_facts_v1.tex:23-28`: `inv_one_add_ge_one_sub`.
* `appendix/useful_facts_v1.tex:30-51`:
  `gram_add_compl_eq_one`, `singularValue_sq_add_compl_rev_eq_one`,
  `erratum_sinCos_same_index_counterexample`.
* `appendix/useful_facts_v1.tex:53-65`:
  `trace_diagonal_mul_hermitian_mul_ge`.
* `appendix/useful_facts_v1.tex:70-84`:
  `minPosSingularValue_mul_ge`, `minEigenvalue_quad_sandwich_ge`.
* `appendix/useful_facts_v1.tex:147-170`:
  `whitenedLoRA_mse_eq_mf`, `whitenedPoLAR_mse_eq_mf`,
  `erratum_whitenedData_sign_counterexample`.

## Formalization Notes

* `lemma.apdx.sin-cos` (`appendix/useful_facts_v1.tex:30-32, 50`): same-index identity
  `σ_i(Φ)^2 + σ_i(Ω)^2 = 1` fails in decreasing order; repaired to
  `σ_k(Φ)^2 + σ_{r - 1 - k}(Ω)^2 = 1` (`erratum_sinCos_same_index_counterexample`).
* `appdx:whitened-data` (`appendix/useful_facts_v1.tex:168-169`): target matrix in
  `‖X Yᵀ - Λ'‖_F^2 + c` is `Λ' = A Dᵀ - W₀`, not `W₀ - A Dᵀ`
  (`erratum_whitenedData_sign_counterexample`).
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2506_03133

/-! ### 1. PSD Inverse Loewner Bound (`apdx.lemma.inverse`) -/

section InverseBound

private lemma posDef_one_add_of_posSemidef {n : Type*} [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : (1 + A).PosDef :=
  Matrix.PosDef.one.add_posSemidef hA

/-- **Appendix A.2 (`apdx.lemma.inverse`)**: for every positive semidefinite matrix `A`,
`(1 + A)⁻¹ ≥ 1 - A` in the Loewner partial order. -/
theorem inv_one_add_ge_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (1 : Matrix n n ℝ) - A ≤ (1 + A)⁻¹ := by
  have h1A : (1 + A).PosDef := posDef_one_add_of_posSemidef hA
  let _ : Invertible (1 + A) := h1A.isUnit.invertible
  have hcomm : (1 + A)⁻¹ * A = A * (1 + A)⁻¹ := by
    have hmul : (1 + A) * (A * (1 + A)⁻¹) = A := by
      calc (1 + A) * (A * (1 + A)⁻¹)
          = ((1 + A) * A) * (1 + A)⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = (A * (1 + A)) * (1 + A)⁻¹ := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
        _ = A * ((1 + A) * (1 + A)⁻¹) := Matrix.mul_assoc _ _ _
        _ = A := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
    calc (1 + A)⁻¹ * A
        = (1 + A)⁻¹ * ((1 + A) * (A * (1 + A)⁻¹)) := by rw [hmul]
      _ = ((1 + A)⁻¹ * (1 + A)) * (A * (1 + A)⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = A * (1 + A)⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hdiff : (1 + A)⁻¹ - (1 - A) = Aᴴ * (1 + A)⁻¹ * A := by
    have hfac : (1 + A)⁻¹ - (1 - A) = (1 + A)⁻¹ * (A * A) := by
      calc (1 + A)⁻¹ - (1 - A)
          = (1 + A)⁻¹ * (1 - (1 + A) * (1 - A)) := by
            rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
              Matrix.inv_mul_of_invertible, Matrix.one_mul]
        _ = (1 + A)⁻¹ * (A * A) := by
            congr 1; rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]; abel
    rw [hfac, ← Matrix.mul_assoc, hcomm, hA.isHermitian.eq]
  rw [Matrix.le_iff, hdiff]
  exact h1A.inv.posSemidef.conjTranspose_mul_mul_same A

end InverseBound

/-! ### 2. Principal Angles, Sine–Cosine Identity & Erratum 1 (`lemma.apdx.sin-cos`) -/

section SinCosAndPrincipalAngles

private lemma eigenvalues₀_eq_of_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- Principal cosines between `range U.toEuclideanLin` and `range X.toEuclideanLin` equal the
singular values of `Uᵀ * X` (`app:pabs`). -/
theorem principalCosines_range_eq_singularValue {m rA r : ℕ}
    {U : Matrix (Fin m) (Fin rA) ℝ} {X : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hX : X.IsOrthonormalCols) (k : ℕ) :
    Submodule.principalCosines (LinearMap.range U.toEuclideanLin)
      (LinearMap.range X.toEuclideanLin) k = (Uᵀ * X).singularValue k := by
  have hU_rng : (LinearMap.range U.toEuclideanLin).starProjection =
      LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin :=
    hU.toEuclideanLin_mul_transpose_eq_starProjection.symm
  have hX_rng : (LinearMap.range X.toEuclideanLin).starProjection =
      LinearMap.toContinuousLinearMap (X * Xᵀ).toEuclideanLin :=
    hX.toEuclideanLin_mul_transpose_eq_starProjection.symm
  rw [Submodule.principalCosines_def, Submodule.cosThetaMap_def, hU_rng, hX_rng]
  have hcomp : (((LinearMap.toContinuousLinearMap (X * Xᵀ).toEuclideanLin).comp
      (LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
          EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      (X * (Uᵀ * X)ᵀ * Uᵀ).toEuclideanLin := by
    ext v i
    have hmat : X * (Uᵀ * X)ᵀ * Uᵀ = (X * Xᵀ) * (U * Uᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hmat]
    change ((X * Xᵀ).toEuclideanLin ((U * Uᵀ).toEuclideanLin v)).ofLp i =
      ((X * Xᵀ * (U * Uᵀ)).toEuclideanLin v).ofLp i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    exact congrFun (Matrix.mulVec_mulVec v.ofLp (X * Xᵀ) (U * Uᵀ)) i
  change (((LinearMap.toContinuousLinearMap (X * Xᵀ).toEuclideanLin).comp
    (LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin) :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).singularValues k = _
  rw [hcomp, ← Matrix.singularValue_def, hU.singularValue_mul_transpose_right,
    hX.singularValue_mul_left, Matrix.singularValue_transpose]

/-- Orthogonality of `U` and `U_perp` decomposes `I_r = Φᵀ * Φ + Ωᵀ * Ω` and yields
commutativity of `Φᵀ * Φ` and `Ωᵀ * Ω` (`lemma.apdx.sin-cos`). -/
theorem gram_add_compl_eq_one {m rA r : ℕ}
    {X : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin m) (Fin rA) ℝ}
    {Uperp : Matrix (Fin m) (Fin (m - rA)) ℝ}
    (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hsum : U * Uᵀ + Uperp * Uperpᵀ = 1) :
    (Uᵀ * X)ᵀ * (Uᵀ * X) + (Uperpᵀ * X)ᵀ * (Uperpᵀ * X) = 1 ∧
      Commute ((Uᵀ * X)ᵀ * (Uᵀ * X)) ((Uperpᵀ * X)ᵀ * (Uperpᵀ * X)) := by
  have hXtX : Xᵀ * X = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX)
  have hadd : (Uᵀ * X)ᵀ * (Uᵀ * X) + (Uperpᵀ * X)ᵀ * (Uperpᵀ * X) = 1 := by
    calc (Uᵀ * X)ᵀ * (Uᵀ * X) + (Uperpᵀ * X)ᵀ * (Uperpᵀ * X)
        = Xᵀ * (U * Uᵀ) * X + Xᵀ * (Uperp * Uperpᵀ) * X := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Xᵀ * (U * Uᵀ + Uperp * Uperpᵀ) * X := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = 1 := by rw [hsum, Matrix.mul_one, hXtX]
  refine ⟨hadd, ?_⟩
  have hΩ : (Uperpᵀ * X)ᵀ * (Uperpᵀ * X) = 1 - (Uᵀ * X)ᵀ * (Uᵀ * X) :=
    eq_sub_of_add_eq' hadd
  rw [Commute, SemiconjBy, hΩ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]

/-- Decreasing singular values squared equal decreasing eigenvalues of `Aᵀ * A`. -/
theorem singularValue_sq_eq_eigenvalues₀_transpose_mul {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (k : Fin r) :
    A.singularValue k ^ 2 =
      (Matrix.posSemidef_transpose_mul_self A).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin r).symm k) := by
  obtain ⟨D, hU, hV, hs, hanti, hA⟩ := Matrix.exists_fullSVD A
  have hD_thin := ((D.isFullSVD_iff A).mpr ⟨hU, hV, hs, hanti, hA⟩).toOrderedThinSVD
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hV
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hV
  have hs_eq : ∀ j : Fin r,
      (D.sigmaMatrixᵀ * D.sigmaMatrix) j j = A.singularValue j ^ 2 := fun j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, FullSVD.sigmaMatrix_apply]
    by_cases hjm : j.1 < m
    · have hmin : j.1 < min m r := Nat.lt_min.2 ⟨hjm, j.2⟩
      rw [Finset.sum_eq_single ⟨j.1, hjm⟩
        (fun i _ hi ↦ by
          have hne : i.1 ≠ j.1 := fun heq ↦ hi (Fin.ext heq)
          simp [hne])
        (fun h ↦ by simp at h)]
      have hsing : D.s ⟨j.1, hmin⟩ = A.singularValue j := by
        simpa [Matrix.singularValue_def] using hD_thin.singularValues_eq ⟨j.1, hmin⟩
      simp [hsing, sq]
    · have hsum0 : (∑ i : Fin m,
          (if hi : i.1 = j.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi ▸ j.2⟩⟩ else 0) *
          (if hi : i.1 = j.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi ▸ j.2⟩⟩ else 0)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hij : i.1 ≠ j.1 := by omega
          simp [hij]
      have hrank : A.rank ≤ j.1 := le_trans A.rank_le_card_height (by simpa using not_lt.mp hjm)
      rw [hsum0, Matrix.singularValue_eq_zero_of_rank_le hrank, zero_pow two_ne_zero]
  have hdiag : D.sigmaMatrixᵀ * D.sigmaMatrix =
      Matrix.diagonal (fun j : Fin r ↦ A.singularValue j ^ 2) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simpa using hs_eq a
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, FullSVD.sigmaMatrix_apply,
        Matrix.diagonal_apply_ne _ hab]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hia : i.1 = a.1
      · have hib : i.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hia.symm.trans h))
        simp [hib]
      · simp [hia]
  have hAtA : Aᵀ * A = D.V * Matrix.diagonal (fun j : Fin r ↦ A.singularValue j ^ 2) * D.Vᵀ := by
    conv_lhs =>
      rw [hA, FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.mul_assoc D.V D.sigmaMatrixᵀ D.Uᵀ]
    have hmid : (D.V * D.sigmaMatrixᵀ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ) =
        D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
      calc (D.V * D.sigmaMatrixᵀ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)
          = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
            rw [hUgram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmid, hdiag]
  let H := (Matrix.posSemidef_transpose_mul_self A).isHermitian
  let b : OrthonormalBasis (Fin (Fintype.card (Fin r))) ℝ (EuclideanSpace ℝ (Fin r)) :=
    ((EuclideanSpace.basisFun (Fin r) ℝ).map
      (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨D.V, (Matrix.mem_unitaryGroup_iff.mpr
        (by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          using hVVt))⟩)).reindex (finCongr (Fintype.card_fin r).symm)
  have hb_apply : ∀ j : Fin (Fintype.card (Fin r)),
      b j = D.V.toEuclideanLin (EuclideanSpace.single (Fin.cast (Fintype.card_fin r) j) 1) := by
    intro j
    ext i
    simp [b, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  have heig : ∀ j : Fin (Fintype.card (Fin r)),
      (Aᵀ * A).toEuclideanLin (b j) =
        (A.singularValue (Fin.cast (Fintype.card_fin r) j) ^ 2 : ℝ) • b j := by
    intro j
    rw [hb_apply, hAtA]
    have hVte : D.Vᵀ.toEuclideanLin
        (D.V.toEuclideanLin (EuclideanSpace.single (Fin.cast (Fintype.card_fin r) j) 1)) =
        EuclideanSpace.single (Fin.cast (Fintype.card_fin r) j) 1 := by
      ext l
      have hm := congrFun (Matrix.mulVec_mulVec
        (EuclideanSpace.single (Fin.cast (Fintype.card_fin r) j) (1 : ℝ)).ofLp D.Vᵀ D.V) l
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hVgram, Matrix.one_apply] using hm
    have hdiag_e : (Matrix.diagonal fun l : Fin r ↦ A.singularValue l ^ 2).toEuclideanLin
        (EuclideanSpace.single (Fin.cast (Fintype.card_fin r) j) 1) =
        (A.singularValue (Fin.cast (Fintype.card_fin r) j) ^ 2) •
          EuclideanSpace.single (Fin.cast (Fintype.card_fin r) j) 1 := by
      ext l; by_cases hlj : l = Fin.cast (Fintype.card_fin r) j <;>
        simp [hlj, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hmul :
        (D.V * Matrix.diagonal (fun l : Fin r ↦ A.singularValue l ^ 2) * D.Vᵀ).toEuclideanLin
          (D.V.toEuclideanLin (EuclideanSpace.single (Fin.cast (Fintype.card_fin r) j) 1)) =
        D.V.toEuclideanLin
          ((Matrix.diagonal fun l : Fin r ↦ A.singularValue l ^ 2).toEuclideanLin
            (D.Vᵀ.toEuclideanLin
              (D.V.toEuclideanLin
                (EuclideanSpace.single (Fin.cast (Fintype.card_fin r) j) 1)))) := by
      ext l
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    rw [hmul, hVte, hdiag_e, map_smul]
  have hanti_sq : Antitone (fun j : Fin (Fintype.card (Fin r)) ↦
      A.singularValue (Fin.cast (Fintype.card_fin r) j) ^ 2) := fun i j hij ↦
    pow_le_pow_left₀ (A.singularValue_nonneg _) (A.singularValue_antitone hij) 2
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr H).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace b hanti_sq (fun j ↦ by simpa using heig j)
  simpa [H, Matrix.IsHermitian.eigenvalues₀] using
    (congrFun heq (Fin.cast (Fintype.card_fin r).symm k)).symm

/-- Decreasing singular values squared equal decreasing eigenvalues of `A * Aᵀ`. -/
theorem singularValue_sq_eq_eigenvalues₀_mul_transpose {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (k : Fin m) :
    A.singularValue k ^ 2 =
      (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm k) := by
  have h := singularValue_sq_eq_eigenvalues₀_transpose_mul Aᵀ k
  simpa only [Matrix.singularValue_transpose, Matrix.transpose_transpose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Decreasing eigenvalues of `1 - H` reverse and complement those of `H`:
`λ_k↓(1 - H) = 1 - λ_{n - 1 - k}↓(H)`. -/
theorem eigenvalues₀_one_sub {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHermitian)
    (k : Fin (Fintype.card (Fin r))) :
    ((Matrix.isHermitian_one (n := Fin r) (α := ℝ)).sub hH).eigenvalues₀ k =
      1 - hH.eigenvalues₀ k.rev := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have h1H := (Matrix.isHermitian_one (n := Fin r) (α := ℝ)).sub hH
  let w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  have hw : ∀ j : Fin (Fintype.card (Fin r)),
      (1 - H).toEuclideanLin (w j) = (1 - hH.eigenvalues₀ j.rev) • w j := fun j ↦ by
    have heig : H.toEuclideanLin (w j) = hH.eigenvalues₀ j.rev • w j := by
      simp [w, Matrix.IsHermitian.eigenvalues₀, hT.apply_eigenvectorBasis]
    rw [map_sub, show (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin = LinearMap.id from by
      ext v i; simp [Matrix.toEuclideanLin],
      LinearMap.sub_apply, LinearMap.id_apply, heig, sub_smul, one_smul]
  have hanti : Antitone (fun j : Fin (Fintype.card (Fin r)) ↦ 1 - hH.eigenvalues₀ j.rev) :=
    fun i j hij ↦ sub_le_sub_left (hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)) 1
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr h1H).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace w hanti (fun j ↦ by simpa using hw j)
  simpa [Matrix.IsHermitian.eigenvalues₀] using congrFun heq k

/-- **Repaired Appendix A.2 Lemma (`lemma.apdx.sin-cos`)**: for `X ∈ St(m, r)`, `U ∈ St(m, rA)`,
and orthogonal complement `Uperp ∈ St(m, m - rA)` with `U * Uᵀ + Uperp * Uperpᵀ = 1`, the
singular values of `Φ = Uᵀ * X` and `Ω = Uperpᵀ * X` pair in **reverse** order:
`σ_k(Φ)^2 + σ_{r - 1 - k}(Ω)^2 = 1` for every `k : Fin r`, and `σ_k(Φ) ≤ 1`. -/
theorem singularValue_sq_add_compl_rev_eq_one {m rA r : ℕ}
    {X : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin m) (Fin rA) ℝ}
    {Uperp : Matrix (Fin m) (Fin (m - rA)) ℝ}
    (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hsum : U * Uᵀ + Uperp * Uperpᵀ = 1) (k : Fin r) :
    (Uᵀ * X).singularValue k ^ 2 + (Uperpᵀ * X).singularValue (r - 1 - k.1) ^ 2 = 1 ∧
      (Uᵀ * X).singularValue k ≤ 1 := by
  have hadd := (gram_add_compl_eq_one hX hsum).1
  have hΩ_eq : (Uperpᵀ * X)ᵀ * (Uperpᵀ * X) = 1 - (Uᵀ * X)ᵀ * (Uᵀ * X) :=
    eq_sub_of_add_eq' hadd
  let HΦ := (Matrix.posSemidef_transpose_mul_self (Uᵀ * X)).isHermitian
  let HΩ := (Matrix.posSemidef_transpose_mul_self (Uperpᵀ * X)).isHermitian
  let kr : Fin (Fintype.card (Fin r)) := Fin.cast (Fintype.card_fin r).symm k
  have hkrev : kr.rev = Fin.cast (Fintype.card_fin r).symm
      ⟨r - 1 - k.1, by omega⟩ := by
    ext; simp [kr, Fin.val_rev]; omega
  have h1 : (Uperpᵀ * X).singularValue (r - 1 - k.1) ^ 2 =
      1 - (Uᵀ * X).singularValue k ^ 2 := by
    have hsΩ := singularValue_sq_eq_eigenvalues₀_transpose_mul (Uperpᵀ * X) ⟨r - 1 - k.1, by omega⟩
    have hsΦ := singularValue_sq_eq_eigenvalues₀_transpose_mul (Uᵀ * X) k
    have hΩval : HΩ.eigenvalues₀ kr.rev = (Uperpᵀ * X).singularValue (r - 1 - k.1) ^ 2 := by
      rw [hkrev]; exact hsΩ.symm
    have heig := eigenvalues₀_one_sub HΦ kr.rev
    rw [Fin.rev_rev] at heig
    calc (Uperpᵀ * X).singularValue (r - 1 - k.1) ^ 2
        = HΩ.eigenvalues₀ kr.rev := hΩval.symm
      _ = ((Matrix.isHermitian_one (n := Fin r) (α := ℝ)).sub HΦ).eigenvalues₀ kr.rev :=
          congrFun (eigenvalues₀_eq_of_eq hΩ_eq HΩ _) kr.rev
      _ = 1 - HΦ.eigenvalues₀ kr := heig
      _ = 1 - (Uᵀ * X).singularValue k ^ 2 := by rw [← hsΦ]
  have hle1 : (Uᵀ * X).singularValue k ≤ 1 := by
    have hsq : (Uᵀ * X).singularValue k ^ 2 ≤ 1 := by
      linarith [sq_nonneg ((Uperpᵀ * X).singularValue (r - 1 - k.1))]
    nlinarith [Matrix.singularValue_nonneg (Uᵀ * X) k]
  exact ⟨by linarith, hle1⟩

/-- Loewner monotonicity of sorted decreasing eigenvalues (`A ≤ B → λ_k↓(A) ≤ λ_k↓(B)`). -/
theorem eigenvalues₀_le_of_loewner_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hab : A ≤ B)
    (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  have hinc : hA.eigenvaluesInc i.rev ≤ hB.eigenvaluesInc i.rev := by
    rw [hA.eigenvaluesInc_eq_minMaxFunctional, hB.eigenvaluesInc_eq_minMaxFunctional,
      ← Matrix.minMaxSubspaceFunctional_top, ← Matrix.minMaxSubspaceFunctional_top]
    refine Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _)
      (by simpa [Module.finrank_pi] using Nat.succ_le_of_lt i.rev.2)
      (fun x _ hx0 ↦ ?_) (hA.bddBelow_rayleighQuotient ⊤) (hB.bddAbove_rayleighQuotient ⊤)
    have hxx : 0 < x ⬝ᵥ x := by
      have : ∑ j, x j ^ 2 > 0 := Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) <| by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
        exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
      simpa [dotProduct, sq] using this
    rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
    refine div_le_div_of_nonneg_right ?_ hxx.le
    have hsub := ((Matrix.le_iff.mp hab).dotProduct_mulVec_nonneg x)
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hsub
    linarith
  simpa [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] using hinc

/-- Loewner monotonicity of singular values: `A * Aᵀ ≤ B * Bᵀ → σ_k(A)^2 ≤ σ_k(B)^2`. -/
theorem singularValue_sq_le_of_mul_transpose_le {m n₁ n₂ : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ}
    (hle : A * Aᵀ ≤ B * Bᵀ) (k : ℕ) :
    A.singularValue k ^ 2 ≤ B.singularValue k ^ 2 := by
  by_cases hkm : k < m
  · have h := eigenvalues₀_le_of_loewner_le
      (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
      (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hle)
      (Fin.cast (Fintype.card_fin m).symm ⟨k, hkm⟩)
    rwa [← singularValue_sq_eq_eigenvalues₀_mul_transpose A ⟨k, hkm⟩,
      ← singularValue_sq_eq_eigenvalues₀_mul_transpose B ⟨k, hkm⟩] at h
  · have hrank : A.rank ≤ k := le_trans A.rank_le_card_height (by simpa using not_lt.mp hkm)
    rw [Matrix.singularValue_eq_zero_of_rank_le hrank, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- **Erratum 1 counterexample (`appendix/useful_facts_v1.tex:30-32, 50`)**:
For `m = 4`, `r = 2`, `r_A = 1`, `U = [e_0]`, `U_perp = [e_1, e_2, e_3]`, `X = [e_0, e_1]`,
all hypotheses of `lemma.apdx.sin-cos` hold, yet `σ_0(Φ)^2 + σ_0(Ω)^2 = 2 ≠ 1` and
`σ_1(Φ)^2 + σ_1(Ω)^2 = 0 ≠ 1`. -/
theorem erratum_sinCos_same_index_counterexample :
    ∃ (X : Matrix (Fin 4) (Fin 2) ℝ) (U : Matrix (Fin 4) (Fin 1) ℝ)
      (Uperp : Matrix (Fin 4) (Fin 3) ℝ),
      X ∈ stiefelMatrixSet (Fin 4) (Fin 2) ∧
      U ∈ stiefelMatrixSet (Fin 4) (Fin 1) ∧
      Uperp ∈ stiefelMatrixSet (Fin 4) (Fin 3) ∧
      Uᵀ * Uperp = 0 ∧
      U * Uᵀ + Uperp * Uperpᵀ = 1 ∧
      (Uᵀ * X).singularValue 0 ^ 2 + (Uperpᵀ * X).singularValue 0 ^ 2 ≠ 1 ∧
      (Uᵀ * X).singularValue 1 ^ 2 + (Uperpᵀ * X).singularValue 1 ^ 2 ≠ 1 := by
  let X : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let U : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
  let Uperp : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0
  have hX : X ∈ stiefelMatrixSet (Fin 4) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  have hU : U ∈ stiefelMatrixSet (Fin 4) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b; simp [U, Matrix.mul_apply]
  have hUp : Uperp ∈ stiefelMatrixSet (Fin 4) (Fin 3) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Uperp, Matrix.mul_apply, Fin.sum_univ_four]
  have hUpX : (Uperpᵀ * X).singularValue 0 = 1 := by
    have hle1 : (Uperpᵀ * X).singularValue 0 ≤ 1 := by
      rw [Matrix.singularValue_zero_eq_spectralNorm]
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      have hUpT : Matrix.spectralNorm Uperpᵀ ≤ 1 := by
        rw [Matrix.spectralNorm_transpose]
        exact (mem_stiefelMatrixSet_iff.mp hUp).spectralNorm_le_one
      exact (mul_le_mul hUpT (mem_stiefelMatrixSet_iff.mp hX).spectralNorm_le_one
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hge1 : 1 ≤ (Uperpᵀ * X).singularValue 0 := by
      let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      have he1 : ‖e1‖ = 1 := by simp [e1]
      have hact : (Uperpᵀ * X).toEuclideanLin e1 = EuclideanSpace.single 0 1 := by
        ext i; fin_cases i <;>
          simp [e1, Uperp, X, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Fin.sum_univ_four]
      have hbound := Matrix.norm_toEuclideanLin_le_spectralNorm (Uperpᵀ * X) e1
      rw [hact, he1, mul_one,
        show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 by simp,
        ← Matrix.singularValue_zero_eq_spectralNorm] at hbound
      exact hbound
    exact le_antisymm hle1 hge1
  have hUX : (Uᵀ * X).singularValue 0 = 1 := by
    have hle1 : (Uᵀ * X).singularValue 0 ≤ 1 := by
      rw [Matrix.singularValue_zero_eq_spectralNorm]
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      have hUT : Matrix.spectralNorm Uᵀ ≤ 1 := by
        rw [Matrix.spectralNorm_transpose]
        exact (mem_stiefelMatrixSet_iff.mp hU).spectralNorm_le_one
      exact (mul_le_mul hUT (mem_stiefelMatrixSet_iff.mp hX).spectralNorm_le_one
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hge1 : 1 ≤ (Uᵀ * X).singularValue 0 := by
      let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hact : (Uᵀ * X).toEuclideanLin e0 = EuclideanSpace.single 0 1 := by
        ext i; fin_cases i
        simp [e0, U, X, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hbound := Matrix.norm_toEuclideanLin_le_spectralNorm (Uᵀ * X) e0
      rw [hact, he0, mul_one,
        show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 by simp,
        ← Matrix.singularValue_zero_eq_spectralNorm] at hbound
      exact hbound
    exact le_antisymm hle1 hge1
  refine ⟨X, U, Uperp, hX, hU, hUp, ?_, ?_, ?_, ?_⟩
  · ext a b; fin_cases a; fin_cases b <;>
      simp [U, Uperp, Matrix.mul_apply, Fin.sum_univ_four]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [U, Uperp, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [hUX, hUpX]; norm_num
  · have hΦ1 : (Uᵀ * X).singularValue 1 = 0 :=
      Matrix.singularValue_eq_zero_of_rank_le (le_trans (Uᵀ * X).rank_le_card_height (by simp))
    have hΩ1 : (Uperpᵀ * X).singularValue 1 = 0 := by
      have hrank : (Uperpᵀ * X).rank ≤ 1 := by
        have hcol : Uperpᵀ * X =
            Matrix.vecMulVec (fun i : Fin 3 ↦ if i.1 = 0 then (1 : ℝ) else 0)
              (fun j : Fin 2 ↦ if j.1 = 1 then (1 : ℝ) else 0) := by
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [Uperp, X, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_four]
        rw [hcol]
        exact Matrix.rank_vecMulVec_le _ _
      exact Matrix.singularValue_eq_zero_of_rank_le hrank
    rw [hΦ1, hΩ1]; norm_num

end SinCosAndPrincipalAngles

/-! ### 3. Diagonal Trace Lower Bound (`lemma.apdx.trace-lower-bound`) -/

section TraceLowerBound

/-- **Appendix A.2 (`lemma.apdx.trace-lower-bound`)**: for nonnegative diagonal matrices
`P = diagonal p` and `Q = diagonal q`, and a symmetric matrix `S`,
`hS.minEigenvalue * tr(P * Q) ≤ tr(P * S * Q)`. -/
theorem trace_diagonal_mul_hermitian_mul_ge {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (p q : m → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {S : Matrix m m ℝ} (hS : S.IsHermitian) :
    hS.minEigenvalue * (Matrix.diagonal p * Matrix.diagonal q).trace ≤
      (Matrix.diagonal p * S * Matrix.diagonal q).trace := by
  have hdiag : ∀ i : m, hS.minEigenvalue ≤ S i i := fun i ↦ by
    have hq_i := hS.minEigenvalue_mul_dotProduct_le (Pi.single i (1 : ℝ))
    have hdot : (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) = 1 := by
      simp [dotProduct, Pi.single_apply]
    have hquad : (Pi.single i (1 : ℝ)) ⬝ᵥ (S *ᵥ Pi.single i (1 : ℝ)) = S i i := by
      simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
    simpa [hdot, hquad] using hq_i
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Finset.mul_sum, Matrix.trace]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hentry : (Matrix.diagonal p * S * Matrix.diagonal q) i i = p i * q i * S i i := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ by simp at h),
      Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (fun h ↦ by simp at h)]
    simp only [↓reduceIte]
    ring
  rw [Matrix.diag_apply, hentry]
  calc hS.minEigenvalue * (p i * q i)
      = (p i * q i) * hS.minEigenvalue := mul_comm _ _
    _ ≤ (p i * q i) * S i i := mul_le_mul_of_nonneg_left (hdiag i) (mul_nonneg (hp i) (hq i))

end TraceLowerBound

/-! ### 4. Smallest Singular Value of Product (`apdx.lemma.aux888`) -/

section ProductSmallestSingularValue

/-- **Appendix A.2 (`apdx.lemma.aux888`)**: if `A : Matrix m n ℝ` has injective Euclidean action
(i.e. full column rank) and `B : Matrix n p ℝ` is nonzero, then
`A.minSingularValue * B.minPosSingularValue ≤ (A * B).minPosSingularValue`. -/
theorem minPosSingularValue_mul_ge {m n p : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {A : Matrix m n ℝ} (hA : Function.Injective A.toEuclideanLin)
    {B : Matrix n p ℝ} (hB : B ≠ 0) :
    A.minSingularValue * B.minPosSingularValue ≤ (A * B).minPosSingularValue := by
  classical
  have hAB_lin : (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
    ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hAB_ne : A * B ≠ 0 := by
    intro h0
    apply hB
    apply Matrix.toEuclideanLin.injective
    ext x : 1
    apply hA
    have hx := congrFun (congrArg Matrix.mulVec h0) x.ofLp
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hx
  let T := (A * B).toEuclideanLin
  have hT_pos : 0 < (A * B).minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hAB_ne
  have hrank_pos : 0 < (A * B).rank := by
    refine Nat.pos_of_ne_zero fun hr ↦ hAB_ne (Matrix.ext fun i j ↦ ?_)
    have hbot : LinearMap.range (A * B).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by simpa [Matrix.rank] using hr)
    have hmem : (A * B).col j ∈ LinearMap.range (A * B).mulVecLin :=
      ⟨Pi.single j 1, by
        change (A * B) *ᵥ Pi.single j 1 = (A * B).col j
        rw [Matrix.mulVec_single, op_smul_eq_smul, one_smul]⟩
    rw [hbot] at hmem
    exact congrFun hmem i
  have hrank_le : (A * B).rank ≤ Fintype.card p := Matrix.rank_le_card_width (A * B)
  let ik : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) :=
    ⟨(A * B).rank - 1, by rw [finrank_euclideanSpace]; omega⟩
  let x : EuclideanSpace ℝ p := T.rightSingularBasis ik
  have hx_norm : ‖x‖ = 1 := T.rightSingularBasis.norm_eq_one ik
  have hsing_eq : T.singularValues ik = (A * B).minPosSingularValue := by
    rw [Matrix.minPosSingularValue_def]
  have hTx_norm : ‖T x‖ = (A * B).minPosSingularValue := by
    have hsq : ‖T x‖ ^ 2 = (A * B).minPosSingularValue ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        T.adjoint_comp_self_rightSingularBasis ik, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm, one_pow, mul_one, hsing_eq]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) hT_pos.le).mp hsq
  have hx_ker : x ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hTz : T z = 0 := by
      rw [show T = A.toEuclideanLin ∘ₗ B.toEuclideanLin from hAB_lin, LinearMap.comp_apply,
        LinearMap.mem_ker.mp hz, map_zero]
    have hsig_ne : (A * B).minPosSingularValue ^ 2 ≠ 0 := pow_ne_zero 2 hT_pos.ne'
    have hinner0 : (A * B).minPosSingularValue ^ 2 * ⟪z, x⟫ = 0 := by
      calc (A * B).minPosSingularValue ^ 2 * ⟪z, x⟫
          = ⟪z, ((A * B).minPosSingularValue ^ 2) • x⟫ := (inner_smul_right _ _ _).symm
        _ = ⟪z, (T.adjoint ∘ₗ T) x⟫ := by
            dsimp only [x]
            rw [T.adjoint_comp_self_rightSingularBasis ik, hsing_eq]
            simp only [RCLike.ofReal_real_eq_id, id_eq]
        _ = ⟪T z, T x⟫ := by rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        _ = 0 := by rw [hTz, inner_zero_left]
    rw [real_inner_comm]
    exact (mul_eq_zero.mp hinner0).resolve_left hsig_ne
  calc A.minSingularValue * B.minPosSingularValue
      = A.minSingularValue * (B.minPosSingularValue * ‖x‖) := by rw [hx_norm, mul_one]
    _ ≤ A.minSingularValue * ‖B.toEuclideanLin x‖ :=
        mul_le_mul_of_nonneg_left (B.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hx_ker)
          A.minSingularValue_nonneg
    _ ≤ ‖A.toEuclideanLin (B.toEuclideanLin x)‖ := A.minSingularValue_mul_norm_le _
    _ = (A * B).minPosSingularValue := by
        rw [← LinearMap.comp_apply (f := A.toEuclideanLin), ← hAB_lin]; exact hTx_norm

/-- Rank-equality form of `minPosSingularValue_mul_ge` matching `apdx.lemma.aux888`. -/
theorem minPosSingularValue_mul_ge_of_rank_eq {m n p : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card n)
    {B : Matrix n p ℝ} (hB : B ≠ 0) :
    A.minSingularValue * B.minPosSingularValue ≤ (A * B).minPosSingularValue := by
  classical
  refine minPosSingularValue_mul_ge (LinearMap.ker_eq_bot.mp ?_) hB
  exact (Matrix.rank_eq_card_iff_ker_toEuclideanLin_eq_bot A).mp hA

/-- Spectral lower bound on the symmetric sandwich `Qᵀ * Σ * Ψ * Ψᵀ * Σ * Q` used in
alignment ascent (`lemma.alignment-ascent`, `lemma.alignment-ascent-psi`,
`lemma.alignment-ascent-sym`): if `1 ≤ rA`, `Qᵀ * Q = 1`, `0 ≤ σ_min ≤ σ i`, then
`σ_min^2 * σ_{rA - 1}(Ψ)^2 ≤ λ_min(Qᵀ * diagonal σ * Ψ * Ψᵀ * diagonal σ * Q)`. -/
theorem minEigenvalue_quad_sandwich_ge {rA r : ℕ} (hrA : 1 ≤ rA)
    {Q : Matrix (Fin rA) (Fin rA) ℝ} (hQ : Qᵀ * Q = 1)
    {σ : Fin rA → ℝ} {σmin : ℝ} (hσmin : 0 ≤ σmin) (hσ : ∀ i, σmin ≤ σ i)
    (Ψ : Matrix (Fin rA) (Fin r) ℝ) :
    σmin ^ 2 * Ψ.singularValue (rA - 1) ^ 2 ≤
      let _ : Nonempty (Fin rA) := ⟨⟨0, hrA⟩⟩
      (Matrix.posSemidef_transpose_mul_self
        (Ψᵀ * Matrix.diagonal σ * Q)).isHermitian.minEigenvalue := by
  let _ : Nonempty (Fin rA) := ⟨⟨0, hrA⟩⟩
  let M : Matrix (Fin r) (Fin rA) ℝ := Ψᵀ * Matrix.diagonal σ * Q
  let H := (Matrix.posSemidef_transpose_mul_self M).isHermitian
  obtain ⟨i, hi⟩ := H.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℝ (Fin rA) := H.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := H.eigenvectorBasis.norm_eq_one i
  have hv_eig : (Mᵀ * M) *ᵥ v.ofLp = H.minEigenvalue • v.ofLp := by
    rw [← hi]; exact H.mulVec_eigenvectorBasis i
  have hMv_sq : ‖M.toEuclideanLin v‖ ^ 2 = H.minEigenvalue := by
    have hact : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl
    have hdot := Matrix.dotProduct_mulVec v.ofLp Mᵀ (M *ᵥ v.ofLp)
    rw [Matrix.vecMul_transpose] at hdot
    calc ‖M.toEuclideanLin v‖ ^ 2
        = (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ v.ofLp) := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, hact]
      _ = v.ofLp ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v.ofLp)) := hdot.symm
      _ = v.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ v.ofLp) :=
          congrArg (v.ofLp ⬝ᵥ ·) (Matrix.mulVec_mulVec v.ofLp Mᵀ M)
      _ = H.minEigenvalue := by
          rw [hv_eig, dotProduct_smul, smul_eq_mul,
            show v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 by
              rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq],
            hv_norm, one_pow, mul_one]
  let w : EuclideanSpace ℝ (Fin rA) := (Matrix.diagonal σ * Q).toEuclideanLin v
  have hQw_norm : ‖Q.toEuclideanLin v‖ = 1 := by
    rw [(Matrix.isOrthonormalCols_iff.mpr hQ).norm_toEuclideanLin, hv_norm]
  have hw_ge : σmin ≤ ‖w‖ := by
    have hsq : σmin ^ 2 ≤ ‖w‖ ^ 2 := by
      have hw_coord : ∀ a : Fin rA, w.ofLp a = σ a * (Q.toEuclideanLin v).ofLp a := fun a ↦ by
        simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_diagonal]
      rw [EuclideanSpace.norm_sq_eq]
      calc σmin ^ 2 = σmin ^ 2 * ‖Q.toEuclideanLin v‖ ^ 2 := by rw [hQw_norm, one_pow, mul_one]
        _ = ∑ a : Fin rA, σmin ^ 2 * ‖(Q.toEuclideanLin v).ofLp a‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        _ ≤ ∑ a : Fin rA, ‖w.ofLp a‖ ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [hw_coord a, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hσmin (hσ a) 2) (sq_nonneg _)
    nlinarith [norm_nonneg w]
  have hΨw : Ψ.singularValue (rA - 1) * ‖w‖ ≤ ‖M.toEuclideanLin v‖ := by
    have hact : M.toEuclideanLin v = Ψᵀ.toEuclideanLin w := by
      ext j
      simp [M, w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hact, ← Matrix.singularValue_transpose Ψ]
    exact Matrix.singularValue_min_mul_norm_le_norm_apply hrA Ψᵀ w
  have hprod : σmin * Ψ.singularValue (rA - 1) ≤ ‖M.toEuclideanLin v‖ :=
    (mul_le_mul_of_nonneg_right hw_ge (Matrix.singularValue_nonneg Ψ (rA - 1))).trans
      (by simpa [mul_comm] using hΨw)
  have hsq : (σmin * Ψ.singularValue (rA - 1)) ^ 2 ≤ ‖M.toEuclideanLin v‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hσmin (Matrix.singularValue_nonneg Ψ (rA - 1))) hprod 2
  rw [mul_pow, hMv_sq] at hsq
  exact hsq

end ProductSmallestSingularValue

/-! ### 5. Equivalence of Whitened-Data LoRA and Matrix Factorization & Erratum 2 -/

section WhitenedData

/-- **Appendix A.3 (`appdx:whitened-data`, sign repaired)**: when `D * Dᵀ = 1`, the MSE objective
`‖(W₀ + X * Yᵀ) * D - A‖_F ^ 2` equals `‖X * Yᵀ - Λ'‖_F ^ 2 + c` with
`Λ' = A * Dᵀ - W₀` and `c = tr(A * Aᵀ) - tr((A * Dᵀ) * (A * Dᵀ)ᵀ)`. -/
theorem whitenedLoRA_mse_eq_mf {m n N r : Type*} [Fintype m] [Fintype n] [Fintype N] [Fintype r]
    [DecidableEq n]
    (D : Matrix n N ℝ) (hD : D * Dᵀ = 1) (W₀ : Matrix m n ℝ) (A : Matrix m N ℝ)
    (X : Matrix m r ℝ) (Y : Matrix n r ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖(W₀ + X * Yᵀ) * D - A‖ ^ 2) =
      (open scoped Matrix.Norms.Frobenius in ‖X * Yᵀ - (A * Dᵀ - W₀)‖ ^ 2) +
        ((A * Aᵀ).trace - ((A * Dᵀ) * (A * Dᵀ)ᵀ).trace) := by
  open scoped Matrix.Norms.Frobenius in
  have hfn : ∀ M : Matrix m N ℝ, ‖M‖ ^ 2 = (M * Mᵀ).trace := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
  have hfn2 : ∀ M : Matrix m n ℝ, ‖M‖ ^ 2 = (M * Mᵀ).trace := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
  let P : Matrix m n ℝ := W₀ + X * Yᵀ
  let Λ : Matrix m n ℝ := A * Dᵀ
  have hP_sub : X * Yᵀ - (Λ - W₀) = P - Λ := by simp only [P]; abel
  rw [hfn, hfn2, hP_sub]
  have h1 : (((P * D - A) * (P * D - A)ᵀ)).trace =
      (P * Pᵀ - P * Λᵀ - Λ * Pᵀ + A * Aᵀ).trace := by
    congr 1
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_assoc P D (Dᵀ * Pᵀ), ← Matrix.mul_assoc D Dᵀ Pᵀ, hD, Matrix.one_mul,
      show P * D * Aᵀ = P * Λᵀ from by
        simp only [Λ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
      show A * (Dᵀ * Pᵀ) = Λ * Pᵀ from (Matrix.mul_assoc _ _ _).symm]
    abel
  have h2 : (((P - Λ) * (P - Λ)ᵀ)).trace =
      (P * Pᵀ - P * Λᵀ - Λ * Pᵀ + Λ * Λᵀ).trace := by
    congr 1; rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
  rw [h1, h2]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  ring

/-- PoLAR parameterization version of `whitenedLoRA_mse_eq_mf` (`appdx:whitened-data`). -/
theorem whitenedPoLAR_mse_eq_mf {m n N r : Type*} [Fintype m] [Fintype n] [Fintype N] [Fintype r]
    [DecidableEq n]
    (D : Matrix n N ℝ) (hD : D * Dᵀ = 1) (W₀ : Matrix m n ℝ) (A : Matrix m N ℝ)
    (X : Matrix m r ℝ) (Θ : Matrix r r ℝ) (Y : Matrix n r ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖(W₀ + X * Θ * Yᵀ) * D - A‖ ^ 2) =
      (open scoped Matrix.Norms.Frobenius in ‖X * Θ * Yᵀ - (A * Dᵀ - W₀)‖ ^ 2) +
        ((A * Aᵀ).trace - ((A * Dᵀ) * (A * Dᵀ)ᵀ).trace) := by
  have h := whitenedLoRA_mse_eq_mf D hD W₀ A (X * Θ) Y
  simpa only [Matrix.mul_assoc] using h

/-- **Erratum 2 counterexample (`appendix/useful_facts_v1.tex:168-169`)**:
For `m = n = N = r = 1`, `W₀ = 1`, `D = 1`, `X = 1`, `Y = 1`, `A = 0`, we have `D * Dᵀ = 1`,
`Λ = A * Dᵀ = 0`, `c = -tr(Λ Λᵀ) + tr(A Aᵀ) = 0`, and the paper's `Λ' := W₀ - Λ = 1` gives
`‖(W₀ + X Yᵀ) D - A‖_F^2 = 4 ≠ 0 = ‖X Yᵀ - Λ'‖_F^2 + c`. -/
theorem erratum_whitenedData_sign_counterexample :
    ∃ (D : Matrix (Fin 1) (Fin 1) ℝ) (W₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (X : Matrix (Fin 1) (Fin 1) ℝ)
      (Y : Matrix (Fin 1) (Fin 1) ℝ),
      D * Dᵀ = 1 ∧
      let Λ := A * Dᵀ
      let c := -(Λ * Λᵀ).trace + (A * Aᵀ).trace
      let Λ'_paper := W₀ - Λ
      (open scoped Matrix.Norms.Frobenius in ‖(W₀ + X * Yᵀ) * D - A‖ ^ 2) ≠
        (open scoped Matrix.Norms.Frobenius in ‖X * Yᵀ - Λ'_paper‖ ^ 2) + c := by
  refine ⟨1, 1, 0, 1, 1, by simp, ?_⟩
  open scoped Matrix.Norms.Frobenius in
  have hfn : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, ‖M‖ ^ 2 = (M 0 0) ^ 2 := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [sq]
  simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.transpose_one,
    Matrix.trace_zero, neg_zero, add_zero, sub_zero, hfn, Matrix.add_apply, Matrix.one_apply,
    ↓reduceIte, sub_self]
  norm_num

end WhitenedData

end Papers.arxiv_2506_03133
