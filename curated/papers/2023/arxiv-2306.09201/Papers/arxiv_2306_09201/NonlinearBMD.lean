module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Tian, Misha E. Kilmer, Eric Miller,
   Abani Patra, "Tensor BM-Decomposition for Compression and Analysis of Video Data",
   arXiv:2306.09201 (v1), https://arxiv.org/abs/2306.09201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.Basic
public import Papers.arxiv_2306_09201.UnregularizedALS

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Nonlinear Residual Jacobian, Row Sparsity, Gauge Singularity, and Levenberg–Marquardt BMD Updates

This module formalizes Supplement Section 2 (the nonlinear least-squares residual of
Bhattacharya–Mesner decomposition, its analytical Fréchet Jacobian matrix, the `3ℓ` row-sparsity
bound, Jacobian rank deficiency from diagonal scaling gauge symmetry, and Gauss–Newton and
Levenberg–Marquardt updates) of Fan Tian, Misha E. Kilmer, Eric Miller, and Abani Patra,
*Tensor BM-Decomposition for Compression and Analysis of Video Data* (`arXiv:2306.09201v1`),
together with a joint `2 × 2 × 2` (`ℓ = 1`) non-vacuity witness connecting BMD-ALS KL convergence,
Jacobian gauge singularity, and positive-definite Levenberg–Marquardt damping. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09201.bmdResidualVec`,
  `Papers.arxiv_2306_09201.norm_bmdResidualVec_sq`: vectorized BMD residual
  `r(v) = tvec T - tvec (bmp A B C)` on `BmdParamSpace m p n ℓ` and squared-norm equivalence with
  `bmdParamObj`.
- `Papers.arxiv_2306_09201.bmdJacobian`,
  `Papers.arxiv_2306_09201.hasFDerivAt_bmdResidualVec`,
  `Papers.arxiv_2306_09201.card_bmdJacobian_row_support_le`: explicit analytical Jacobian matrix,
  Fréchet differentiability proof, and `≤ 3 * ℓ` row-support sparsity bound.
- `Papers.arxiv_2306_09201.gaugeTangent`,
  `Papers.arxiv_2306_09201.bmdJacobian_mulVec_gauge`,
  `Papers.arxiv_2306_09201.exists_ne_zero_bmdJacobian_mulVec_eq_zero`: infinitesimal scaling-gauge
  null vectors and rank deficiency (`¬ Function.Injective (bmdJacobian A B C).mulVec`) whenever
  `A ≠ 0` or `C ≠ 0`.
- `Papers.arxiv_2306_09201.bmdGnStep`, `Papers.arxiv_2306_09201.bmdLmStep`,
  `Papers.arxiv_2306_09201.posDef_and_existsUnique_isMinOn_bmdLmStep`,
  `Papers.arxiv_2306_09201.bmd_als_and_lm_nonvacuity_witness`: Gauss–Newton and damped
  Levenberg–Marquardt steps, SPD trust-region optimality for `lam > 0`, and joint `2 × 2 × 2`
  non-vacuity witness.

## Source correspondence

- `Supplement.tex`, lines 70–115 (Supplement Section 2): nonlinear residual vectorization, exact
  Jacobian blocks `[J_A, J_B, J_C]`, at most `3ℓ` nonzeros per row, singularity of `Jᵀ J` from
  scaling non-uniqueness, Gauss–Newton update, and Levenberg–Marquardt damping `Jᵀ J + λ I`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_09201

open Filter Set PaperLib
open scoped Matrix Topology RealInnerProductSpace

section NonlinearAndLM

variable {m p n ℓ : ℕ}

/-- Vectorized BMD residual `r(v) = tvec T - tvec (bmp A B C)` on `BmdParamSpace m p n ℓ`. -/
noncomputable def bmdResidualVec (T : Tensor3 m p n ℝ) (v : BmdParamSpace m p n ℓ) :
    EuclideanSpace ℝ (Fin (m * p * n)) :=
  tvecEuclidean T - tvecEuclidean (let (A, B, C) := unpackFactors v; bmp A B C)

/-- Definitional formula for `bmdResidualVec`. -/
theorem bmdResidualVec_def (T : Tensor3 m p n ℝ) (v : BmdParamSpace m p n ℓ) :
    bmdResidualVec T v =
      tvecEuclidean T - tvecEuclidean (let (A, B, C) := unpackFactors v; bmp A B C) := rfl

/-- Evaluating `bmdResidualVec T` on `packFactors (A, B, C)` yields
`tvecEuclidean T - tvecEuclidean (bmp A B C)`. -/
@[simp] theorem bmdResidualVec_packFactors (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    bmdResidualVec T (packFactors (A, B, C)) = tvecEuclidean T - tvecEuclidean (bmp A B C) := by
  simp [bmdResidualVec]

/-- Squared Euclidean norm of `bmdResidualVec T v` equals `bmdParamObj T v`. -/
theorem norm_bmdResidualVec_sq (T : Tensor3 m p n ℝ) (v : BmdParamSpace m p n ℓ) :
    ‖bmdResidualVec T v‖ ^ 2 = bmdParamObj T v := by
  rw [bmdResidualVec_def, bmdParamObj_def, bmdObj_def, ← norm_tvecEuclidean_sq,
    ← tvecEuclideanEquiv_apply, ← tvecEuclideanEquiv_apply, ← tvecEuclideanEquiv_apply, map_sub]

/-- Explicit `(m * p * n) × (m * ℓ * n + m * p * ℓ + ℓ * p * n)` Jacobian matrix of
`bmdResidualVec T` at `(A, B, C)`. -/
def bmdJacobian (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    Matrix (Fin (m * p * n)) (Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n)) ℝ :=
  Matrix.of fun s col ↦
    let q := (rowMajor3Equiv m p n).symm s
    match (bmdParamIdxEquiv m p n ℓ).symm col with
    | Sum.inl (Sum.inl ia) => let qa := (rowMajor3Equiv m ℓ n).symm ia
      if qa.1.1 = q.1.1 ∧ qa.2 = q.2 then -(B q.1.1 q.1.2 qa.1.2 * C qa.1.2 q.1.2 q.2) else 0
    | Sum.inl (Sum.inr ib) => let qb := (rowMajor3Equiv m p ℓ).symm ib
      if qb.1.1 = q.1.1 ∧ qb.1.2 = q.1.2 then -(A q.1.1 qb.2 q.2 * C qb.2 q.1.2 q.2) else 0
    | Sum.inr ic => let qc := (rowMajor3Equiv ℓ p n).symm ic
      if qc.1.2 = q.1.2 ∧ qc.2 = q.2 then -(A q.1.1 qc.1.1 q.2 * B q.1.1 q.1.2 qc.1.1) else 0

/-- Definitional formula for `bmdJacobian`. -/
theorem bmdJacobian_def (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    bmdJacobian A B C = Matrix.of fun s col ↦
      let q := (rowMajor3Equiv m p n).symm s
      match (bmdParamIdxEquiv m p n ℓ).symm col with
      | Sum.inl (Sum.inl ia) => let qa := (rowMajor3Equiv m ℓ n).symm ia
        if qa.1.1 = q.1.1 ∧ qa.2 = q.2 then -(B q.1.1 q.1.2 qa.1.2 * C qa.1.2 q.1.2 q.2) else 0
      | Sum.inl (Sum.inr ib) => let qb := (rowMajor3Equiv m p ℓ).symm ib
        if qb.1.1 = q.1.1 ∧ qb.1.2 = q.1.2 then -(A q.1.1 qb.2 q.2 * C qb.2 q.1.2 q.2) else 0
      | Sum.inr ic => let qc := (rowMajor3Equiv ℓ p n).symm ic
        if qc.1.2 = q.1.2 ∧ qc.2 = q.2 then -(A q.1.1 qc.1.1 q.2 * B q.1.1 q.1.2 qc.1.1) else 0 :=
  rfl

/-- Partial derivative entry of `bmdJacobian A B C` with respect to `A i t k`. -/
@[simp] theorem bmdJacobian_bmdIdxA (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) (i : Fin m) (j : Fin p) (k : Fin n) (t : Fin ℓ) :
    bmdJacobian A B C (rowMajor3Equiv m p n ((i, j), k)) (bmdIdxA m p n ℓ i t k) =
      -(B i j t * C t j k) := by simp [bmdJacobian, bmdIdxA_def]

/-- Partial derivative entry of `bmdJacobian A B C` with respect to `B i j t`. -/
@[simp] theorem bmdJacobian_bmdIdxB (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) (i : Fin m) (j : Fin p) (k : Fin n) (t : Fin ℓ) :
    bmdJacobian A B C (rowMajor3Equiv m p n ((i, j), k)) (bmdIdxB m p n ℓ i j t) =
      -(A i t k * C t j k) := by simp [bmdJacobian, bmdIdxB_def]

/-- Partial derivative entry of `bmdJacobian A B C` with respect to `C t j k`. -/
@[simp] theorem bmdJacobian_bmdIdxC (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) (i : Fin m) (j : Fin p) (k : Fin n) (t : Fin ℓ) :
    bmdJacobian A B C (rowMajor3Equiv m p n ((i, j), k)) (bmdIdxC m p n ℓ t j k) =
      -(A i t k * B i j t) := by simp [bmdJacobian, bmdIdxC_def]

/-- Directional action of `bmdJacobian A B C` on a packed perturbation `(dA, dB, dC)`. -/
theorem bmdJacobian_mulVec_packFactors (A dA : Tensor3 m ℓ n ℝ) (B dB : Tensor3 m p ℓ ℝ)
    (C dC : Tensor3 ℓ p n ℝ) (i : Fin m) (j : Fin p) (k : Fin n) :
    (bmdJacobian A B C *ᵥ (packFactors (dA, dB, dC)).ofLp) (rowMajor3Equiv m p n ((i, j), k)) =
      ∑ t : Fin ℓ, (-(B i j t * C t j k) * dA i t k +
        -(A i t k * C t j k) * dB i j t + -(A i t k * B i j t) * dC t j k) := by
  change (∑ col, bmdJacobian A B C (rowMajor3Equiv m p n ((i, j), k)) col *
    (packFactors (dA, dB, dC)).ofLp col) = _
  rw [← Equiv.sum_comp (bmdParamIdxEquiv m p n ℓ), Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← Equiv.sum_comp (rowMajor3Equiv m ℓ n), ← Equiv.sum_comp (rowMajor3Equiv m p ℓ),
    ← Equiv.sum_comp (rowMajor3Equiv ℓ p n), Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [bmdJacobian, packFactors_def, Matrix.of_apply, WithLp.ofLp_toLp,
    Equiv.symm_apply_apply, ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tvec_rowMajor3Equiv]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- **Exact Fréchet derivative of `bmdResidualVec`**: at `v = packFactors (A, B, C)`,
`bmdResidualVec T` has Fréchet derivative `(bmdJacobian A B C).toEuclideanLin`. -/
theorem hasFDerivAt_bmdResidualVec (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    HasFDerivAt (bmdResidualVec T)
      (bmdJacobian A B C).toEuclideanLin.toContinuousLinearMap (packFactors (A, B, C)) := by
  let v₀ := packFactors (A, B, C)
  let e := EuclideanSpace.equiv (Fin (m * p * n)) ℝ
  let J := (bmdJacobian A B C).toEuclideanLin.toContinuousLinearMap
  have hcoord : ∀ s : Fin (m * p * n),
      HasFDerivAt (fun v ↦ (bmdResidualVec T v).ofLp s) ((EuclideanSpace.proj s).comp J) v₀ := by
    intro s
    obtain ⟨⟨⟨i, j⟩, k⟩, rfl⟩ := (rowMajor3Equiv m p n).surjective s
    let pA := fun t : Fin ℓ ↦
      (EuclideanSpace.proj (bmdIdxA m p n ℓ i t k) : BmdParamSpace m p n ℓ →L[ℝ] ℝ)
    let pB := fun t : Fin ℓ ↦
      (EuclideanSpace.proj (bmdIdxB m p n ℓ i j t) : BmdParamSpace m p n ℓ →L[ℝ] ℝ)
    let pC := fun t : Fin ℓ ↦
      (EuclideanSpace.proj (bmdIdxC m p n ℓ t j k) : BmdParamSpace m p n ℓ →L[ℝ] ℝ)
    have hfun : (fun v ↦ (bmdResidualVec T v).ofLp (rowMajor3Equiv m p n ((i, j), k))) =
        fun v ↦ T i j k - ∑ t : Fin ℓ, (pA t v * pB t v) * pC t v := by
      ext v; rw [bmdResidualVec_def]
      change (tvec T -
        tvec (bmp (unpackFactors v).1 (unpackFactors v).2.1 (unpackFactors v).2.2)) _ = _
      simp only [Pi.sub_apply, tvec_rowMajor3Equiv, bmp_apply]; rfl
    rw [hfun]
    have hd_each : ∀ t ∈ (Finset.univ : Finset (Fin ℓ)),
        HasFDerivAt (fun v ↦ (pA t v * pB t v) * pC t v)
          ((B i j t * C t j k) • pA t + (A i t k * C t j k) • pB t +
            (A i t k * B i j t) • pC t) v₀ := fun t _ ↦ by
      refine (((pA t).hasFDerivAt.mul (pB t).hasFDerivAt).mul
        (pC t).hasFDerivAt (x := v₀)).congr_fderiv ?_
      ext w; simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
        show pA t v₀ = A i t k from packFactors_bmdIdxA A B C i t k,
        show pB t v₀ = B i j t from packFactors_bmdIdxB A B C i j t,
        show pC t v₀ = C t j k from packFactors_bmdIdxC A B C t j k]; ring
    refine ((HasFDerivAt.fun_sum hd_each).const_sub (T i j k)).congr_fderiv ?_
    ext w; rcases h_un : unpackFactors w with ⟨dA, dB, dC⟩
    have hw' : w = packFactors (dA, dB, dC) := by rw [← packFactors_unpackFactors w, h_un]
    have hJ : ((EuclideanSpace.proj (rowMajor3Equiv m p n ((i, j), k))).comp J) w =
        (bmdJacobian A B C *ᵥ (packFactors (dA, dB, dC)).ofLp)
          (rowMajor3Equiv m p n ((i, j), k)) := by rw [hw']; rfl
    rw [hJ, bmdJacobian_mulVec_packFactors]
    simp only [neg_apply, sum_apply, add_apply, smul_apply, smul_eq_mul, hw', pA, pB, pC]
    change -(∑ t : Fin ℓ,
      (B i j t * C t j k * (packFactors (dA, dB, dC)).ofLp (bmdIdxA m p n ℓ i t k) +
       A i t k * C t j k * (packFactors (dA, dB, dC)).ofLp (bmdIdxB m p n ℓ i j t) +
       A i t k * B i j t * (packFactors (dA, dB, dC)).ofLp (bmdIdxC m p n ℓ t j k))) = _
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [packFactors_bmdIdxA, packFactors_bmdIdxB, packFactors_bmdIdxC]; ring
  exact (e.comp_hasFDerivAt_iff (f := bmdResidualVec T) (x := v₀) (f' := J)).mp
    (hasFDerivAt_pi.mpr hcoord)

/-- **Row sparsity of `bmdJacobian`**: every row of `bmdJacobian A B C` has at most `3 * ℓ`
nonzero entries. -/
theorem card_bmdJacobian_row_support_le (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) (s : Fin (m * p * n)) :
    (Finset.univ.filter fun col ↦ bmdJacobian A B C s col ≠ 0).card ≤ 3 * ℓ := by
  obtain ⟨⟨⟨i, j⟩, k⟩, rfl⟩ := (rowMajor3Equiv m p n).surjective s
  let SA := Finset.univ.image fun t : Fin ℓ ↦ bmdIdxA m p n ℓ i t k
  let SB := Finset.univ.image fun t : Fin ℓ ↦ bmdIdxB m p n ℓ i j t
  let SC := Finset.univ.image fun t : Fin ℓ ↦ bmdIdxC m p n ℓ t j k
  have hsub : (Finset.univ.filter fun col ↦
      bmdJacobian A B C (rowMajor3Equiv m p n ((i, j), k)) col ≠ 0) ⊆ SA ∪ SB ∪ SC := by
    intro col hcol; have hne := (Finset.mem_filter.mp hcol).2
    rw [bmdJacobian_def, Matrix.of_apply, Equiv.symm_apply_apply] at hne
    generalize hsym : (bmdParamIdxEquiv m p n ℓ).symm col = u at hne
    have hcol_eq : col = bmdParamIdxEquiv m p n ℓ u := by
      rw [← hsym]; exact ((bmdParamIdxEquiv m p n ℓ).apply_symm_apply col).symm
    rcases u with (ia | ib) | ic <;> dsimp only at hne <;> split_ifs at hne with hcnd <;>
      try exact False.elim (hne rfl)
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨((rowMajor3Equiv m ℓ n).symm ia).1.2, Finset.mem_univ _, ?_⟩))
      rw [hcol_eq, bmdIdxA_def]; congr 3; apply (rowMajor3Equiv m ℓ n).symm.injective
      rw [Equiv.symm_apply_apply]; exact Prod.ext (Prod.ext hcnd.1.symm rfl) hcnd.2.symm
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨((rowMajor3Equiv m p ℓ).symm ib).2, Finset.mem_univ _, ?_⟩))
      rw [hcol_eq, bmdIdxB_def]; congr 3; apply (rowMajor3Equiv m p ℓ).symm.injective
      rw [Equiv.symm_apply_apply]; exact Prod.ext (Prod.ext hcnd.1.symm hcnd.2.symm) rfl
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨((rowMajor3Equiv ℓ p n).symm ic).1.1, Finset.mem_univ _, ?_⟩)
      rw [hcol_eq, bmdIdxC_def]; congr 2; apply (rowMajor3Equiv ℓ p n).symm.injective
      rw [Equiv.symm_apply_apply]; exact Prod.ext (Prod.ext rfl hcnd.1.symm) hcnd.2.symm
  have hA : SA.card ≤ ℓ := Finset.card_image_le.trans_eq (by simp)
  have hB : SB.card ≤ ℓ := Finset.card_image_le.trans_eq (by simp)
  have hC : SC.card ≤ ℓ := Finset.card_image_le.trans_eq (by simp)
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega)

/-- Infinitesimal scaling gauge tangent vector associated to slice-scaling rates `d₁ : Fin m → ℝ`
and `d₂ : Fin p → ℝ`. -/
def gaugeTangent (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ)
    (d₁ : Fin m → ℝ) (d₂ : Fin p → ℝ) : Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n) → ℝ :=
  (packFactors (fun i t k ↦ d₁ i * A i t k, fun i j t ↦ -(d₁ i + d₂ j) * B i j t,
    fun t j k ↦ d₂ j * C t j k)).ofLp

/-- Definitional formula for `gaugeTangent`. -/
theorem gaugeTangent_def (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ)
    (d₁ : Fin m → ℝ) (d₂ : Fin p → ℝ) :
    gaugeTangent A B C d₁ d₂ =
      (packFactors (fun i t k ↦ d₁ i * A i t k, fun i j t ↦ -(d₁ i + d₂ j) * B i j t,
        fun t j k ↦ d₂ j * C t j k)).ofLp := rfl

/-- Every infinitesimal scaling gauge vector `gaugeTangent A B C d₁ d₂` lies in the nullspace of
`bmdJacobian A B C`. -/
theorem bmdJacobian_mulVec_gauge (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) (d₁ : Fin m → ℝ) (d₂ : Fin p → ℝ) :
    bmdJacobian A B C *ᵥ gaugeTangent A B C d₁ d₂ = 0 := by
  ext s; obtain ⟨⟨⟨i, j⟩, k⟩, rfl⟩ := (rowMajor3Equiv m p n).surjective s
  rw [gaugeTangent_def, bmdJacobian_mulVec_packFactors, Pi.zero_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- **Jacobian singularity (`Jᵀ J` rank deficiency)**: whenever `A ≠ 0` or `C ≠ 0`, `bmdJacobian`
admits a nonzero null vector and its linear action is not injective. -/
theorem exists_ne_zero_bmdJacobian_mulVec_eq_zero {A : Tensor3 m ℓ n ℝ} (B : Tensor3 m p ℓ ℝ)
    {C : Tensor3 ℓ p n ℝ} (hAC : A ≠ 0 ∨ C ≠ 0) :
    (∃ w : Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n) → ℝ,
      w ≠ 0 ∧ bmdJacobian A B C *ᵥ w = 0) ∧ ¬ Function.Injective (bmdJacobian A B C).mulVec := by
  have hex : ∃ w, w ≠ 0 ∧ bmdJacobian A B C *ᵥ w = 0 := by
    rcases hAC with hA | hC
    · refine ⟨gaugeTangent A B C (fun _ ↦ 1) 0, fun h0 ↦ hA ?_, bmdJacobian_mulVec_gauge _ _ _ _ _⟩
      ext i t k; simpa [gaugeTangent_def] using congr_fun h0 (bmdIdxA m p n ℓ i t k)
    · refine ⟨gaugeTangent A B C 0 (fun _ ↦ 1), fun h0 ↦ hC ?_, bmdJacobian_mulVec_gauge _ _ _ _ _⟩
      ext t j k; simpa [gaugeTangent_def] using congr_fun h0 (bmdIdxC m p n ℓ t j k)
  exact ⟨hex, fun hinj ↦ let ⟨_, hw_ne, hw0⟩ := hex
    hw_ne (hinj (hw0.trans (Matrix.mulVec_zero _).symm))⟩

/-- Unregularized Gauss–Newton parameter update `v - ((Jᵀ J)⁻¹ Jᵀ) r(v)` at `v`. -/
noncomputable def bmdGnStep (T : Tensor3 m p n ℝ) (v : BmdParamSpace m p n ℓ) :
    BmdParamSpace m p n ℓ :=
  let s := unpackFactors v; let J := bmdJacobian s.1 s.2.1 s.2.2
  v - (((Jᵀ * J)⁻¹ * Jᵀ).toEuclideanLin (bmdResidualVec T v))

/-- Definitional formula for `bmdGnStep`. -/
theorem bmdGnStep_def (T : Tensor3 m p n ℝ) (v : BmdParamSpace m p n ℓ) :
    bmdGnStep T v = (let s := unpackFactors v; let J := bmdJacobian s.1 s.2.1 s.2.2
      v - (((Jᵀ * J)⁻¹ * Jᵀ).toEuclideanLin (bmdResidualVec T v))) := rfl

/-- Levenberg–Marquardt damped parameter update `v - ((Jᵀ J + λ I)⁻¹ Jᵀ) r(v)` at `v`. -/
noncomputable def bmdLmStep (T : Tensor3 m p n ℝ) (v : BmdParamSpace m p n ℓ) (lam : ℝ) :
    BmdParamSpace m p n ℓ :=
  let s := unpackFactors v; let J := bmdJacobian s.1 s.2.1 s.2.2
  v - (((Jᵀ * J + lam • 1)⁻¹ * Jᵀ).toEuclideanLin (bmdResidualVec T v))

/-- Definitional formula for `bmdLmStep`. -/
theorem bmdLmStep_def (T : Tensor3 m p n ℝ) (v : BmdParamSpace m p n ℓ) (lam : ℝ) :
    bmdLmStep T v lam = (let s := unpackFactors v; let J := bmdJacobian s.1 s.2.1 s.2.2
      v - (((Jᵀ * J + lam • 1)⁻¹ * Jᵀ).toEuclideanLin (bmdResidualVec T v))) := rfl

/-- For every damping parameter `lam > 0`, the damped normal matrix `Jᵀ * J + lam • 1` is symmetric
positive definite (hence invertible even when `J` is singular), and `w = bmdLmStep T v lam` is the
unique global minimizer of the linearized Tikhonov trust-region objective
`w ↦ ‖bmdResidualVec T v + J (w - v)‖₂² + lam * ‖w - v‖₂²`. -/
theorem posDef_and_existsUnique_isMinOn_bmdLmStep (T : Tensor3 m p n ℝ)
    (v : BmdParamSpace m p n ℓ) {lam : ℝ} (hlam : 0 < lam) :
    let s := unpackFactors v; let J := bmdJacobian s.1 s.2.1 s.2.2
    (Jᵀ * J + lam • 1).PosDef ∧
      IsMinOn (fun w : BmdParamSpace m p n ℓ ↦
        ‖bmdResidualVec T v + J.toEuclideanLin (w - v)‖ ^ 2 + lam * ‖w - v‖ ^ 2) univ
        (bmdLmStep T v lam) ∧
      ∀ w : BmdParamSpace m p n ℓ,
        IsMinOn (fun u : BmdParamSpace m p n ℓ ↦
          ‖bmdResidualVec T v + J.toEuclideanLin (u - v)‖ ^ 2 + lam * ‖u - v‖ ^ 2) univ w ↔
          w = bmdLmStep T v lam := by
  let s := unpackFactors v; let J := bmdJacobian s.1 s.2.1 s.2.2
  let r := (bmdResidualVec T v).ofLp
  have hmat : Jᵀ * J + lam • 1 = Optimization.lmMatrix J lam :=
    (Optimization.lmMatrix_def J lam).symm
  have hpd : (Jᵀ * J + lam • 1).PosDef := hmat ▸ Optimization.lmMatrix_posDef J hlam
  have hstep : (bmdLmStep T v lam - v).ofLp = Optimization.lmStep J r lam := by
    rw [bmdLmStep_def]
    change (v - (((Jᵀ * J + lam • 1)⁻¹ * Jᵀ).toEuclideanLin (bmdResidualVec T v)) - v).ofLp = _
    rw [sub_sub_cancel_left]; change -((((Jᵀ * J + lam • 1)⁻¹ * Jᵀ) *ᵥ r)) = _
    rw [hmat, Optimization.lmStep_def, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  have hmodel : ∀ w : BmdParamSpace m p n ℓ,
      ‖bmdResidualVec T v + J.toEuclideanLin (w - v)‖ ^ 2 + lam * ‖w - v‖ ^ 2 =
        2 * Optimization.lmQuadModel J r lam (w - v).ofLp := fun w ↦ by
    rw [Optimization.lmQuadModel_def, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    have h1 : (∑ idx, ((bmdResidualVec T v + J.toEuclideanLin (w - v)).ofLp idx) ^ 2) =
        (r + J *ᵥ (w - v).ofLp) ⬝ᵥ (r + J *ᵥ (w - v).ofLp) := by
      change (∑ idx, (r idx + (J *ᵥ (w - v).ofLp) idx) ^ 2) = _; simp [dotProduct, sq]
    have h2 : (∑ idx, ((w - v).ofLp idx) ^ 2) = (w - v).ofLp ⬝ᵥ (w - v).ofLp := by
      simp [dotProduct, sq]
    change (∑ idx, ((bmdResidualVec T v + J.toEuclideanLin (w - v)).ofLp idx) ^ 2) +
      lam * (∑ idx, ((w - v).ofLp idx) ^ 2) = _; rw [h1, h2]; ring
  have hiff : ∀ w : BmdParamSpace m p n ℓ,
      IsMinOn (fun u : BmdParamSpace m p n ℓ ↦
        ‖bmdResidualVec T v + J.toEuclideanLin (u - v)‖ ^ 2 + lam * ‖u - v‖ ^ 2) univ w ↔
        w = bmdLmStep T v lam := fun w ↦ by
    refine ⟨fun hmin ↦ ?_, ?_⟩
    · have hd_min : IsMinOn (Optimization.lmQuadModel J r lam) univ (w - v).ofLp := fun d _ ↦ by
        have hu : ‖bmdResidualVec T v + J.toEuclideanLin (w - v)‖ ^ 2 + lam * ‖w - v‖ ^ 2 ≤
            ‖bmdResidualVec T v + J.toEuclideanLin (v + WithLp.toLp 2 d - v)‖ ^ 2 +
              lam * ‖v + WithLp.toLp 2 d - v‖ ^ 2 := hmin (mem_univ (v + WithLp.toLp 2 d))
        rw [hmodel w, hmodel (v + WithLp.toLp 2 d), add_sub_cancel_left] at hu
        change 2 * Optimization.lmQuadModel J r lam (w - v).ofLp ≤
          2 * Optimization.lmQuadModel J r lam d at hu
        change Optimization.lmQuadModel J r lam (w - v).ofLp ≤ Optimization.lmQuadModel J r lam d
        linarith
      exact sub_left_injective (WithLp.ofLp_injective 2
        (((Optimization.isMinOn_lmQuadModel_iff J r hlam _).mp hd_min).trans hstep.symm))
    · rintro rfl u _
      change ‖bmdResidualVec T v + J.toEuclideanLin (bmdLmStep T v lam - v)‖ ^ 2 +
          lam * ‖bmdLmStep T v lam - v‖ ^ 2 ≤
        ‖bmdResidualVec T v + J.toEuclideanLin (u - v)‖ ^ 2 + lam * ‖u - v‖ ^ 2
      rw [hmodel (bmdLmStep T v lam), hmodel u]
      have hle : Optimization.lmQuadModel J r lam (bmdLmStep T v lam - v).ofLp ≤
          Optimization.lmQuadModel J r lam (u - v).ofLp :=
        ((Optimization.isMinOn_lmQuadModel_iff J r hlam _).mpr hstep) (mem_univ (u - v).ofLp)
      linarith
  exact ⟨hpd, (hiff (bmdLmStep T v lam)).mpr rfl, hiff⟩

/-- **Joint non-vacuity witness on a genuine `2 × 2 × 2` (`ℓ = 1`) tensor.**
Starting from the non-stationary initialization `(A₀, 0, C₀)` toward the nonzero BM-rank-`1`
target `T = bmp A₀ B₀ C₀`, all hypotheses of the SPD normal-equation theorem, the KL global
convergence theorem, the Jacobian gauge-singularity theorem, and the Levenberg–Marquardt theorem
hold simultaneously. -/
theorem bmd_als_and_lm_nonvacuity_witness :
    ∃ (T : Tensor3 2 2 2 ℝ) (A₀ : Tensor3 2 1 2 ℝ) (B_init B₀ : Tensor3 2 2 1 ℝ)
      (C₀ : Tensor3 1 2 2 ℝ),
      T ≠ 0 ∧ A₀ ≠ 0 ∧ C₀ ≠ 0 ∧
      bmdAlsIter T A₀ B_init C₀ 1 ≠ bmdAlsIter T A₀ B_init C₀ 0 ∧
      ((matOp A₀ C₀)ᵀ * matOp A₀ C₀).PosDef ∧
      Summable (fun k ↦ ‖packFactors (bmdAlsIter T A₀ B_init C₀ (k + 1)) -
        packFactors (bmdAlsIter T A₀ B_init C₀ k)‖) ∧
      (∃ vStar : BmdParamSpace 2 2 2 1,
        Tendsto (fun k ↦ packFactors (bmdAlsIter T A₀ B_init C₀ k)) atTop (𝓝 vStar) ∧
          fderiv ℝ (bmdParamObj T) vStar = 0) ∧
      ¬ Function.Injective (bmdJacobian A₀ B₀ C₀).mulVec ∧
      ((bmdJacobian A₀ B₀ C₀)ᵀ * bmdJacobian A₀ B₀ C₀ + (1 : ℝ) • 1).PosDef := by
  let A₀ : Tensor3 2 1 2 ℝ := fun _ _ _ ↦ 1; let B₀ : Tensor3 2 2 1 ℝ := fun _ _ _ ↦ 1
  let C₀ : Tensor3 1 2 2 ℝ := fun _ _ _ ↦ 1; let T : Tensor3 2 2 2 ℝ := bmp A₀ B₀ C₀
  have hA₀ : A₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congr_fun (congr_fun h 0) 0) 0)
  have hB₀ : B₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congr_fun (congr_fun h 0) 0) 0)
  have hC₀ : C₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congr_fun (congr_fun h 0) 0) 0)
  have hT_one : ∀ i j k, T i j k = 1 := fun _ _ _ ↦ by simp [T, A₀, B₀, C₀, bmp_apply]
  have hT : T ≠ 0 := fun h ↦
    one_ne_zero ((hT_one 0 0 0).symm.trans (congr_fun (congr_fun (congr_fun h 0) 0) 0))
  have hcoerc : ∀ x : Fin (2 * 2 * 1) → ℝ,
      2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (matOp A₀ C₀ *ᵥ x)‖ ^ 2 := fun x ↦ by
    let Bx := tfold 2 2 1 x
    have h1 : bmdObj 0 A₀ Bx C₀ = ‖WithLp.toLp 2 (matOp A₀ C₀ *ᵥ x)‖ ^ 2 := by
      rw [bmdObj_eq_matOp_B, tvec_tfold, tvec_zero, zero_sub]
      change ‖-WithLp.toLp 2 (matOp A₀ C₀ *ᵥ x)‖ ^ 2 = _; rw [norm_neg]
    have hbmp : frobNormSq3 (bmp A₀ Bx C₀) = 2 * frobNormSq3 Bx := by
      rw [frobNormSq3_def, frobNormSq3_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp [bmp_apply, A₀, C₀]
    rw [← h1, bmdObj_def, zero_sub, frobNormSq3_neg, hbmp, ← norm_tvecEuclidean_sq Bx,
      tvecEuclidean_def, tvec_tfold]
  have hinj : Function.Injective (matOp A₀ C₀).mulVec := fun u v huv ↦ by
    have hc := hcoerc (u - v); rw [Matrix.mulVec_sub, huv, sub_self] at hc
    rw [show ‖WithLp.toLp 2 (0 : Fin (2 * 2 * 2) → ℝ)‖ = 0 from norm_zero] at hc
    exact sub_eq_zero.mp (congrArg (WithLp.ofLp (p := 2))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))))
  have hpd : ((matOp A₀ C₀)ᵀ * matOp A₀ C₀).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      Matrix.PosDef.one.conjTranspose_mul_mul_same hinj
  have hupdB : bmdUpdateB T A₀ C₀ = B₀ :=
    ((forall_bmdObj_le_iff_eq_bmdUpdateB_of_posDef T A₀ B₀ C₀ hpd).1.mp fun _ ↦ by
      rw [bmdObj_eq_zero_iff.mpr rfl]; exact bmdObj_nonneg _ _ _ _).symm
  have hupdC : bmdUpdateC T A₀ B₀ = C₀ := by
    rw [bmdUpdateC_def, show transpose3 T = T by ext; simp [hT_one]]
    change transpose3Sq (bmdUpdateB T A₀ C₀) = C₀; rw [hupdB]; rfl
  have hupdA : bmdUpdateA T B₀ C₀ = A₀ := by
    rw [bmdUpdateA_def, show transpose3Sq T = T by ext; simp [hT_one]]
    change transpose3 (bmdUpdateB T A₀ C₀) = A₀; rw [hupdB]; rfl
  have hstep : ∀ B : Tensor3 2 2 1 ℝ, bmdAlsStep T (A₀, B, C₀) = (A₀, B₀, C₀) := fun _ ↦ by
    rw [bmdAlsStep_def]; dsimp only; rw [hupdB, hupdC, hupdA]
  have hiter_succ : ∀ k, bmdAlsIter T A₀ 0 C₀ (k + 1) = (A₀, B₀, C₀) := fun k ↦ by
    induction k with | zero => exact hstep 0 | succ k ih => rw [bmdAlsIter_succ, ih, hstep B₀]
  have hbdd : Bornology.IsBounded (range fun k ↦ packFactors (bmdAlsIter T A₀ 0 C₀ k)) :=
    ({packFactors (A₀, (0 : Tensor3 2 2 1 ℝ), C₀), packFactors (A₀, B₀, C₀)} :
      Set (BmdParamSpace 2 2 2 1)).toFinite.isBounded.subset fun _ h ↦ by
      rcases h with ⟨k, rfl⟩; rcases k with _ | k
      · exact Set.mem_insert _ _
      · dsimp only; rw [hiter_succ k]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hAC : ∀ k, (bmdAlsIter T A₀ 0 C₀ k).1 = A₀ ∧ (bmdAlsIter T A₀ 0 C₀ k).2.2 = C₀ := fun k ↦ by
    rcases k with _ | k
    · exact ⟨rfl, rfl⟩
    · rw [hiter_succ k]; exact ⟨rfl, rfl⟩
  obtain ⟨_, hsumm, vStar, hvlim, hvcrit⟩ :=
    bmdAls_summable_and_tendsto_stationary_of_uniform_coercive T A₀ 0 C₀ hbdd zero_lt_two
      (fun k x ↦ by dsimp only; rw [(hAC k).1, (hAC k).2]; exact hcoerc x)
      (fun k x ↦ by dsimp only; rw [hiter_succ k, (hAC k).1]; exact hcoerc x)
      (fun k x ↦ by dsimp only; rw [hiter_succ k]; exact hcoerc x)
  have hlm := (posDef_and_existsUnique_isMinOn_bmdLmStep T (packFactors (A₀, B₀, C₀)) one_pos).1
  simp only [unpackFactors_packFactors] at hlm
  refine ⟨T, A₀, 0, B₀, C₀, hT, hA₀, hC₀, ?_, hpd, hsumm, ⟨vStar, hvlim, hvcrit⟩,
    (exists_ne_zero_bmdJacobian_mulVec_eq_zero B₀ (Or.inl hA₀)).2, hlm⟩
  rw [hiter_succ 0, bmdAlsIter_zero]; exact fun heq ↦ hB₀ (congrArg (fun s ↦ s.2.1) heq)

end NonlinearAndLM

end Papers.arxiv_2306_09201
