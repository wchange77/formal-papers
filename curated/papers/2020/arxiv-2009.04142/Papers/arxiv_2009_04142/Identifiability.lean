module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofir Lindenbaum, Amir Sagiv, Gal Mishne,
   Ronen Talmon, "Kernel-based parameter estimation of dynamical systems with unknown
   observation functions", arXiv:2009.04142 (v1), https://arxiv.org/abs/2009.04142v1, DOI:
   https://doi.org/10.1063/5.0044529. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.MetricSpace.Congruence
public import Papers.arxiv_2009_04142.KernelHSIC

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Kernel Identifiability, Finite Euclidean Congruence, and Degeneracy Counterexamples

Formalizes Section 4.3 (`sec:degen`, Lemma `lem:degeneracy`) and Appendix B (`ap:normpf`),
together with exact analyses and counterexamples for the un-repaired denominator normalization
discrepancies in `kernelScore`.

## Main declarations

- `Papers.arxiv_2009_04142.inner_eq_one_sub_half_norm_sq_sub`,
  `Papers.arxiv_2009_04142.inner_eq_one_iff_eq_of_norm_eq_one`,
  `Papers.arxiv_2009_04142.inner_div_norm_mul_eq_one_iff`,
  `Papers.arxiv_2009_04142.matrix_inner_div_norm_mul_eq_one_iff`: unit-norm Frobenius inner
  product maximizer characterization (`ap:normpf`).
- `Papers.arxiv_2009_04142.eq_const_of_consensusProj_mul_eq_zero`,
  `Papers.arxiv_2009_04142.consensusProj_conj_eq_iff_of_diag_eq`,
  `Papers.arxiv_2009_04142.ckaScore_eq_one_iff_affineKernel`: double-centering kernel
  rigidity on symmetric diagonal-constant matrices and exact CKA equality characterization.
- `Papers.arxiv_2009_04142.exists_affineIsometryEquiv_of_congruent`,
  `Papers.arxiv_2009_04142.congruent_iff_exists_affineIsometryEquiv`,
  `Papers.arxiv_2009_04142.congruent_iff_exists_isometryEquiv`: finite Euclidean
  congruence extension to global affine/metric isometries.
- `Papers.arxiv_2009_04142.ckaScore_isometry_opt_eq_one`,
  `Papers.arxiv_2009_04142.ckaScore_isometry_eq_one_iff_isometry_of_norm_eq`,
  `Papers.arxiv_2009_04142.ckaScore_maxMinBandwidth_similarity`: repaired Lemma
  `lem:degeneracy` for `ckaScore`, norm-matched isometry characterization, and max-min
  similarity degeneracy.
- `Papers.arxiv_2009_04142.kernelScore_self_eq_one_iff_const_rowSum`,
  `Papers.arxiv_2009_04142.erratum_literal_kernelScore_lt_one_and_not_maximized`,
  `Papers.arxiv_2009_04142.erratum_fin_two_nonisometric_score_eq_one`,
  `Papers.arxiv_2009_04142.erratum_fin_three_ckaScore_eq_one_nonisometric`: exact condition
  for `kernelScore = 1` and compiling counterexamples to the literal Lemma `lem:degeneracy`
  statement.

## Source correspondence

Formalizes Section 4.3 (`sec:degen`, Lemma `lem:degeneracy`) and Appendix B (`ap:normpf`) of
`main.tex` (`arXiv:2009.04142v1`).

## Formalization Notes

Lemma `lem:degeneracy` (`main.tex:441-444`, proved in `ap:normpf`, `main.tex:749-765`) has
three discrepancies in the literal formulation: (1) `Tr(Kx * H * Ky * H)` equals
`⟪H * Kx * H, H * Ky * H⟫_ℝ` rather than `⟪Kx * H, Ky * H⟫_ℝ`, so the literal `kernelScore`
fails `s(ω*) = 1` and can fail to be maximized at `ω*`
(`erratum_literal_kernelScore_lt_one_and_not_maximized`);
(2) scale normalization in `ckaScore` permits `H * Kx * H = c • (H * Ky * H)` for `c ≠ 1`,
allowing non-isometric trajectories to achieve `ckaScore = 1`
(`erratum_fin_two_nonisometric_score_eq_one`, `erratum_fin_three_ckaScore_eq_one_nonisometric`);
(3) constant equal bandwidths `ε_x = ε_y` are needed (whereas adaptive max-min bandwidth yields
similarity invariance). All results hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_04142

open Matrix
open scoped Congruent InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Unit-Norm Frobenius Inner Product Maximization (Appendix B) -/

section UnitNormFrobenius

/-- Appendix B identity: for unit-norm elements `A, B` in a real inner product space,
`⟪A, B⟫_ℝ = 1 - ‖B - A‖ ^ 2 / 2`. -/
theorem inner_eq_one_sub_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : E} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) :
    ⟪A, B⟫_ℝ = 1 - ‖B - A‖ ^ 2 / 2 := by
  have hsub := norm_sub_sq_real B A
  rw [hB, hA, one_pow] at hsub
  linarith [real_inner_comm B A]

/-- Unit-norm equality characterization (`ap:normpf`): `⟪A, B⟫_ℝ = 1 ↔ A = B`. -/
theorem inner_eq_one_iff_eq_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : E} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) :
    ⟪A, B⟫_ℝ = 1 ↔ A = B := by
  rw [inner_eq_one_sub_half_norm_sq_sub hA hB]
  constructor
  · intro h
    have h0 : ‖B - A‖ ^ 2 = 0 := by linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  · rintro rfl
    simp

/-- Normalized inner product `⟪A, B⟫_ℝ / (‖A‖ * ‖B‖) = 1` holds for nonzero vectors iff
`B = c • A` for some `c > 0`. -/
theorem inner_div_norm_mul_eq_one_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : E} (hA : A ≠ 0) (hB : B ≠ 0) :
    ⟪A, B⟫_ℝ / (‖A‖ * ‖B‖) = 1 ↔ ∃ c : ℝ, 0 < c ∧ B = c • A := by
  have hnA : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hnB : 0 < ‖B‖ := norm_pos_iff.mpr hB
  let uA : E := ‖A‖⁻¹ • A
  let uB : E := ‖B‖⁻¹ • B
  have huA : ‖uA‖ = 1 := by simp [uA, norm_smul, hnA.ne']
  have huB : ‖uB‖ = 1 := by simp [uB, norm_smul, hnB.ne']
  have hinner : ⟪A, B⟫_ℝ / (‖A‖ * ‖B‖) = ⟪uA, uB⟫_ℝ := by
    simp only [uA, uB, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [hnA.ne', hnB.ne']
  rw [hinner, inner_eq_one_iff_eq_of_norm_eq_one huA huB]
  constructor
  · intro h
    refine ⟨‖B‖ / ‖A‖, div_pos hnB hnA, ?_⟩
    calc
      B = ‖B‖ • uB := by simp only [uB, smul_smul, mul_inv_cancel₀ hnB.ne', one_smul]
      _ = ‖B‖ • uA := by rw [h]
      _ = (‖B‖ / ‖A‖) • A := by simp only [uA, smul_smul, div_eq_mul_inv]
  · rintro ⟨c, hc, rfl⟩
    have hnorm : ‖c • A‖ = c * ‖A‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    simp only [uA, uB, hnorm, smul_smul]
    congr 1
    field_simp [hc.ne', hnA.ne']

/-- Frobenius normalized inner product equals `1` for nonzero real matrices iff `B = c • A` for
some `c > 0` under standard matrix scalar multiplication. -/
theorem matrix_inner_div_norm_mul_eq_one_iff {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    ⟪A, B⟫_ℝ / (‖A‖ * ‖B‖) = 1 ↔ ∃ c : ℝ, 0 < c ∧ B = c • A := by
  have hnA : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hnB : 0 < ‖B‖ := norm_pos_iff.mpr hB
  let uA : Matrix (Fin m) (Fin n) ℝ := ‖A‖⁻¹ • A
  let uB : Matrix (Fin m) (Fin n) ℝ := ‖B‖⁻¹ • B
  have huA : ‖uA‖ = 1 := by simp [uA, norm_smul, hnA.ne']
  have huB : ‖uB‖ = 1 := by simp [uB, norm_smul, hnB.ne']
  have hinner : ⟪A, B⟫_ℝ / (‖A‖ * ‖B‖) = ⟪uA, uB⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [uA, uB, Matrix.smul_apply, smul_eq_mul]
    calc
      (∑ i : Fin m, ∑ j : Fin n, A i j * B i j) / (‖A‖ * ‖B‖)
        = ‖A‖⁻¹ * ‖B‖⁻¹ * ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by ring
      _ = ∑ i : Fin m, ∑ j : Fin n, ‖A‖⁻¹ * A i j * (‖B‖⁻¹ * B i j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
  rw [hinner, inner_eq_one_iff_eq_of_norm_eq_one huA huB]
  constructor
  · intro h
    refine ⟨‖B‖ / ‖A‖, div_pos hnB hnA, ?_⟩
    calc
      B = ‖B‖ • uB := by simp only [uB, smul_smul, mul_inv_cancel₀ hnB.ne', one_smul]
      _ = ‖B‖ • uA := by rw [h]
      _ = (‖B‖ / ‖A‖) • A := by simp only [uA, smul_smul, div_eq_mul_inv]
  · rintro ⟨c, hc, rfl⟩
    have hnorm : ‖c • A‖ = c * ‖A‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    simp only [uA, uB, hnorm, smul_smul]
    congr 1
    field_simp [hc.ne', hnA.ne']

end UnitNormFrobenius

/-! ### 2. Kernel of Double Centering and CKA Rigidity -/

section DoubleCenteringKernel

/-- If a symmetric matrix `M` has constant diagonal `α` and `H * M * H = 0`, then `M` is
identically `α` everywhere. -/
theorem eq_const_of_consensusProj_mul_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) (hHMH : Matrix.consensusProjMatrix (Fin N) * M *
      Matrix.consensusProjMatrix (Fin N) = 0)
    {α : ℝ} (hdiag : ∀ i : Fin N, M i i = α) (i j : Fin N) :
    M i j = α := by
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 i
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    set H := Matrix.consensusProjMatrix (Fin N)
    let r : Fin N → ℝ := fun a ↦ (∑ k : Fin N, M a k) / (N : ℝ)
    let μ : ℝ := (∑ a : Fin N, r a) / (N : ℝ)
    have hHM : ∀ u v : Fin N, (H * M) u v = M u v - r v := by
      intro u v
      have heq : (H * M) u v = (H *ᵥ fun k ↦ M k v) u := rfl
      rw [heq, Matrix.consensusProjMatrix_mulVec_apply, Fintype.card_fin]
      congr 1
      simp only [r]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ congrFun (congrFun hM.eq v) k
    have hentry : ∀ a b : Fin N, (H * M * H) a b = M a b - r a - r b + μ := by
      intro a b
      have heq : (H * M * H) a b = (H *ᵥ fun k ↦ (H * M) a k) b := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hHsym : H k b = H b k := by
          simp only [H, Matrix.consensusProjMatrix_apply, eq_comm]
        rw [hHsym, mul_comm]
      rw [heq, Matrix.consensusProjMatrix_mulVec_apply, Fintype.card_fin]
      simp_rw [hHM]
      have hsum_M : ∑ k : Fin N, M a k = (N : ℝ) * r a := by
        simp only [r, mul_div_cancel₀ _ hNne]
      have hsum_r : ∑ k : Fin N, r k = (N : ℝ) * μ := by
        simp only [μ, mul_div_cancel₀ _ hNne]
      rw [Finset.sum_sub_distrib, hsum_M, hsum_r]
      field_simp [hNne]
      ring
    have hzero : ∀ a b : Fin N, M a b - r a - r b + μ = 0 := fun a b ↦ by
      rw [← hentry a b, hHMH, Matrix.zero_apply]
    have hdiag_a : ∀ a : Fin N, r a = (α + μ) / 2 := fun a ↦ by
      have ha := hzero a a
      rw [hdiag a] at ha
      linarith
    have hij := hzero i j
    rw [hdiag_a i, hdiag_a j] at hij
    linarith

/-- For symmetric matrices `K₁, K₂` with unit diagonal, `H * K₁ * H = H * K₂ * H ↔ K₁ = K₂`. -/
theorem consensusProj_conj_eq_iff_of_diag_eq {N : ℕ} {K₁ K₂ : Matrix (Fin N) (Fin N) ℝ}
    (hK₁ : K₁.IsSymm) (hK₂ : K₂.IsSymm)
    (hdiag₁ : ∀ i : Fin N, K₁ i i = 1) (hdiag₂ : ∀ i : Fin N, K₂ i i = 1) :
    Matrix.consensusProjMatrix (Fin N) * K₁ * Matrix.consensusProjMatrix (Fin N) =
      Matrix.consensusProjMatrix (Fin N) * K₂ * Matrix.consensusProjMatrix (Fin N) ↔
      K₁ = K₂ := by
  constructor
  · intro heq
    set H := Matrix.consensusProjMatrix (Fin N)
    have hdiff_symm : (K₁ - K₂).IsSymm := by
      ext a b
      have h1 : K₁ b a = K₁ a b := congrFun (congrFun hK₁.eq a) b
      have h2 : K₂ b a = K₂ a b := congrFun (congrFun hK₂.eq a) b
      simp only [Matrix.transpose_apply, Matrix.sub_apply, h1, h2]
    have hdiff_zero : H * (K₁ - K₂) * H = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, heq, sub_self]
    have hdiff_diag : ∀ i : Fin N, (K₁ - K₂) i i = 0 := fun i ↦ by
      simp [hdiag₁ i, hdiag₂ i]
    ext i j
    have hij := eq_const_of_consensusProj_mul_eq_zero hdiff_symm hdiff_zero hdiff_diag i j
    exact sub_eq_zero.mp hij
  · rintro rfl; rfl

/-- Exact CKA equality characterization for symmetric matrices with unit diagonal:
`ckaScore K₁ K₂ = 1 ↔ ∃ c > 0, ∀ i j, K₁ i j = c * K₂ i j + (1 - c)`. -/
theorem ckaScore_eq_one_iff_affineKernel {N : ℕ} {K₁ K₂ : Matrix (Fin N) (Fin N) ℝ}
    (hK₁ : K₁.IsSymm) (hK₂ : K₂.IsSymm)
    (hdiag₁ : ∀ i : Fin N, K₁ i i = 1) (hdiag₂ : ∀ i : Fin N, K₂ i i = 1)
    (hHK₁ : Matrix.consensusProjMatrix (Fin N) * K₁ * Matrix.consensusProjMatrix (Fin N) ≠ 0)
    (hHK₂ : Matrix.consensusProjMatrix (Fin N) * K₂ * Matrix.consensusProjMatrix (Fin N) ≠ 0) :
    ckaScore K₁ K₂ = 1 ↔ ∃ c : ℝ, 0 < c ∧ ∀ i j : Fin N, K₁ i j = c * K₂ i j + (1 - c) := by
  set H := Matrix.consensusProjMatrix (Fin N)
  rw [ckaScore_def, hsic_eq_inner_doublyCentered hK₁,
    matrix_inner_div_norm_mul_eq_one_iff hHK₁ hHK₂]
  constructor
  · rintro ⟨a, ha, heq⟩
    have ha0 : a ≠ 0 := ha.ne'
    refine ⟨a⁻¹, inv_pos.mpr ha, fun i j ↦ ?_⟩
    let M : Matrix (Fin N) (Fin N) ℝ := K₁ - a⁻¹ • K₂
    have hMsymm : M.IsSymm := by
      ext u v
      have h1 : K₁ v u = K₁ u v := congrFun (congrFun hK₁.eq u) v
      have h2 : K₂ v u = K₂ u v := congrFun (congrFun hK₂.eq u) v
      simp only [M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        h1, h2]
    have hHMH : H * M * H = 0 := by
      simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [heq, smul_smul, inv_mul_cancel₀ ha0, one_smul, sub_self]
    have hMdiag : ∀ u : Fin N, M u u = 1 - a⁻¹ := fun u ↦ by
      simp [M, hdiag₁ u, hdiag₂ u]
    have hij := eq_const_of_consensusProj_mul_eq_zero hMsymm hHMH hMdiag i j
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij
    linarith
  · rintro ⟨c, hc, haff⟩
    have hc0 : c ≠ 0 := hc.ne'
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    have hconst : H * (Matrix.of fun _ _ : Fin N ↦ (1 - c : ℝ)) * H = 0 := by
      have hrow : ∀ u v : Fin N, (H * Matrix.of fun _ _ : Fin N ↦ (1 - c : ℝ)) u v = 0 := by
        intro u v
        change (H *ᵥ fun _ ↦ (1 - c : ℝ)) u = 0
        rw [Matrix.consensusProjMatrix_mulVec_const, Pi.zero_apply]
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      simp_rw [hrow i _, zero_mul, Finset.sum_const_zero]
    have hK₁_eq : K₁ = c • K₂ + Matrix.of fun _ _ : Fin N ↦ (1 - c : ℝ) := by
      ext i j
      simp [haff i j]
    have hconj : H * K₁ * H = c • (H * K₂ * H) := by
      rw [hK₁_eq, Matrix.mul_add, Matrix.add_mul, hconst, add_zero, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [hconj, smul_smul, inv_mul_cancel₀ hc0, one_smul]

end DoubleCenteringKernel

/-! ### 3. Finite Euclidean Congruence Extension -/

section FiniteEuclideanCongruence

/-- Every finite (or arbitrary indexed) congruent family of points in a finite-dimensional real
inner product space is related by a global `AffineIsometryEquiv ℝ E E`. -/
theorem exists_affineIsometryEquiv_of_congruent {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {v₁ v₂ : ι → E} (h : Congruent v₁ v₂) :
    ∃ T : E ≃ᵃⁱ[ℝ] E, ∀ i : ι, T (v₂ i) = v₁ i := by
  by_cases hι : IsEmpty ι
  · exact ⟨AffineIsometryEquiv.refl ℝ E, fun i ↦ (hι.false i).elim⟩
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    let i₀ : ι := Classical.arbitrary ι
    let u : ι → E := fun i ↦ v₁ i - v₁ i₀
    let w : ι → E := fun i ↦ v₂ i - v₂ i₀
    have hdist : ∀ i j : ι, dist (v₁ i) (v₁ j) = dist (v₂ i) (v₂ j) :=
      congruent_iff_dist_eq.mp h
    have hinner : ∀ i j : ι, ⟪u i, u j⟫_ℝ = ⟪w i, w j⟫_ℝ := by
      intro i j
      have h1 : ‖u i‖ = ‖w i‖ := by simpa [u, w, dist_eq_norm] using hdist i i₀
      have h2 : ‖u j‖ = ‖w j‖ := by simpa [u, w, dist_eq_norm] using hdist j i₀
      have h3 : ‖u i - u j‖ = ‖w i - w j‖ := by
        have hu : u i - u j = v₁ i - v₁ j := by simp [u]
        have hw : w i - w j = v₂ i - v₂ j := by simp [w]
        rw [hu, hw]
        simpa [dist_eq_norm] using hdist i j
      have hu_eq : ⟪u i, u j⟫_ℝ = (‖u i‖ ^ 2 + ‖u j‖ ^ 2 - ‖u i - u j‖ ^ 2) / 2 := by
        linarith [norm_sub_sq_real (u i) (u j)]
      have hw_eq : ⟪w i, w j⟫_ℝ = (‖w i‖ ^ 2 + ‖w j‖ ^ 2 - ‖w i - w j‖ ^ 2) / 2 := by
        linarith [norm_sub_sq_real (w i) (w j)]
      rw [hu_eq, hw_eq, h1, h2, h3]
    let f : (ι →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ w
    let g : (ι →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ u
    have hnorm_fg : ∀ c : ι →₀ ℝ, ‖g c‖ = ‖f c‖ := by
      intro c
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [f, g, Finsupp.linearCombination_apply, Finsupp.sum]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hinner i j]
    have hker : ∀ c₁ c₂ : ι →₀ ℝ, f c₁ = f c₂ → g c₁ = g c₂ := by
      intro c₁ c₂ hfc
      have hf0 : f (c₁ - c₂) = 0 := by rw [map_sub, hfc, sub_self]
      have hg0 : ‖g (c₁ - c₂)‖ = 0 := by rw [hnorm_fg, hf0, norm_zero]
      exact sub_eq_zero.mp (by rw [← map_sub]; exact norm_eq_zero.mp hg0)
    let S : Submodule ℝ E := Submodule.span ℝ (Set.range w)
    have hmem : ∀ s : S, ∃ c : ι →₀ ℝ, f c = s := fun s ↦
      Finsupp.mem_span_range_iff_exists_finsupp.mp s.2
    let Lfun : S → E := fun s ↦ g (hmem s).choose
    have hL_eval : ∀ c : ι →₀ ℝ, (hc : f c ∈ S) → Lfun ⟨f c, hc⟩ = g c := fun c hc ↦
      hker _ _ (hmem ⟨f c, hc⟩).choose_spec
    let Llin : S →ₗ[ℝ] E :=
      { toFun := Lfun
        map_add' := fun s₁ s₂ ↦ by
          obtain ⟨c₁, hc₁⟩ := hmem s₁
          obtain ⟨c₂, hc₂⟩ := hmem s₂
          have hs1 : s₁ = ⟨f c₁, by rw [hc₁]; exact s₁.2⟩ := Subtype.ext hc₁.symm
          have hs2 : s₂ = ⟨f c₂, by rw [hc₂]; exact s₂.2⟩ := Subtype.ext hc₂.symm
          have hs12 : s₁ + s₂ = ⟨f (c₁ + c₂), by
            rw [map_add, hc₁, hc₂]
            exact S.add_mem s₁.2 s₂.2⟩ := Subtype.ext (by simp [map_add, hc₁, hc₂])
          have hR1 : Lfun s₁ = g c₁ := by rw [hs1, hL_eval]
          have hR2 : Lfun s₂ = g c₂ := by rw [hs2, hL_eval]
          rw [hs12, hL_eval, hR1, hR2, map_add]
        map_smul' := fun r s ↦ by
          obtain ⟨c, hc⟩ := hmem s
          have hs : s = ⟨f c, by rw [hc]; exact s.2⟩ := Subtype.ext hc.symm
          have hrs : r • s = ⟨f (r • c), by
            rw [map_smul, hc]
            exact S.smul_mem r s.2⟩ := Subtype.ext (by simp [map_smul, hc])
          have hR : Lfun s = g c := by rw [hs, hL_eval]
          rw [hrs, hL_eval, hR, map_smul, RingHom.id_apply] }
    let L : S →ₗᵢ[ℝ] E :=
      { toLinearMap := Llin
        norm_map' := fun s ↦ by
          obtain ⟨c, hc⟩ := hmem s
          have hs : s = ⟨f c, by rw [hc]; exact s.2⟩ := Subtype.ext hc.symm
          rw [hs]
          change ‖Lfun ⟨f c, _⟩‖ = ‖(⟨f c, _⟩ : S)‖
          rw [hL_eval]
          exact hnorm_fg c }
    let U₀ : E →ₗᵢ[ℝ] E := L.extend
    let U : E ≃ₗᵢ[ℝ] E :=
      LinearIsometryEquiv.ofSurjective U₀
        (U₀.toLinearMap.surjective_of_injective U₀.injective)
    let T : E ≃ᵃⁱ[ℝ] E :=
      ((AffineIsometryEquiv.vaddConst ℝ (v₂ i₀)).symm.trans U.toAffineIsometryEquiv).trans
        (AffineIsometryEquiv.vaddConst ℝ (v₁ i₀))
    refine ⟨T, fun i ↦ ?_⟩
    have hLi : L ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ = u i := by
      change Lfun ⟨w i, _⟩ = u i
      have hsingle : f (Finsupp.single i 1) = w i := by simp [f]
      have hgsingle : g (Finsupp.single i 1) = u i := by simp [g]
      have hc : f (Finsupp.single i 1) ∈ S := by
        rw [hsingle]; exact Submodule.subset_span ⟨i, rfl⟩
      have heq : (⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ : S) = ⟨f (Finsupp.single i 1), hc⟩ :=
        Subtype.ext hsingle.symm
      rw [heq, hL_eval, hgsingle]
    simp only [T, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_vaddConst_symm, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      AffineIsometryEquiv.coe_vaddConst, vsub_eq_sub, vadd_eq_add]
    have hUw : U (w i) = u i := by
      change U₀ (w i) = u i
      have hwS : w i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      calc
        U₀ (w i) = L.extend (⟨w i, hwS⟩ : S) := rfl
        _ = L ⟨w i, hwS⟩ := L.extend_apply _
        _ = u i := hLi
    change U (w i) + v₁ i₀ = v₁ i
    rw [hUw]
    simp [u]

/-- Congruence in finite-dimensional real inner product spaces is equivalent to existence of an
`AffineIsometryEquiv ℝ E E` mapping one family onto the other. -/
theorem congruent_iff_exists_affineIsometryEquiv {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v₁ v₂ : ι → E) :
    Congruent v₁ v₂ ↔ ∃ T : E ≃ᵃⁱ[ℝ] E, ∀ i : ι, T (v₂ i) = v₁ i := by
  constructor
  · exact exists_affineIsometryEquiv_of_congruent
  · rintro ⟨T, hT⟩
    rw [congruent_iff_dist_eq]
    intro i j
    rw [← hT i, ← hT j, T.dist_map]

/-- Congruence in finite-dimensional real inner product spaces is equivalent to existence of an
`IsometryEquiv E E` mapping one family onto the other. -/
theorem congruent_iff_exists_isometryEquiv {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v₁ v₂ : ι → E) :
    Congruent v₁ v₂ ↔ ∃ T : E ≃ᵢ E, ∀ i : ι, T (v₂ i) = v₁ i := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := exists_affineIsometryEquiv_of_congruent h
    exact ⟨T.toIsometryEquiv, hT⟩
  · rintro ⟨T, hT⟩
    rw [congruent_iff_dist_eq]
    intro i j
    rw [← hT i, ← hT j, T.dist_eq]

end FiniteEuclideanCongruence

/-! ### 4. Repaired Lemma 1 (`lem:degeneracy`) and Literal Score Counterexamples -/

section RepairedLemmaAndErrata

/-- Repaired Lemma `lem:degeneracy` (optimality): when `y = G ∘ xStar` for an isometry `G`,
both using equal bandwidth `0 < ε` and non-degenerate doubly-centered kernel `H * K^y * H ≠ 0`,
`ckaScore` attains its global maximum `1` at `xStar`. -/
theorem ckaScore_isometry_opt_eq_one {d D N : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)} (hG : Isometry G)
    {xStar : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hHK : Matrix.consensusProjMatrix (Fin N) * gaussianGram xStar ε *
      Matrix.consensusProjMatrix (Fin N) ≠ 0) :
    let y : Fin N → EuclideanSpace ℝ (Fin D) := G ∘ xStar
    ckaScore (gaussianGram xStar ε) (gaussianGram y ε) = 1 ∧
      ∀ z : Fin N → EuclideanSpace ℝ (Fin d),
        ckaScore (gaussianGram z ε) (gaussianGram y ε) ≤ 1 := by
  intro y
  have hy : gaussianGram y ε = gaussianGram xStar ε := gaussianGram_comp_isometry hG xStar ε
  constructor
  · rw [hy, ckaScore_def, hsic_eq_inner_doublyCentered (isSymm_gaussianGram xStar ε),
      real_inner_self_eq_norm_sq, sq]
    have hn : ‖Matrix.consensusProjMatrix (Fin N) * gaussianGram xStar ε *
        Matrix.consensusProjMatrix (Fin N)‖ ≠ 0 := norm_ne_zero_iff.mpr hHK
    exact div_self (mul_ne_zero hn hn)
  · intro z
    exact ckaScore_le_one (isSymm_gaussianGram z ε)

/-- Repaired Lemma `lem:degeneracy` (norm-matched isometry characterization): when
`y = G ∘ xStar` (`G` an isometry), `0 < ε`, and `‖H * Kx z * H‖ = ‖H * Ky * H‖ ≠ 0`,
`ckaScore (gaussianGram z ε) (gaussianGram y ε) = 1` iff `z` and `xStar` are related by a
global affine Euclidean isometry `T : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
theorem ckaScore_isometry_eq_one_iff_isometry_of_norm_eq {d D N : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)} (hG : Isometry G)
    {xStar z : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 < ε)
    (hHKy : Matrix.consensusProjMatrix (Fin N) * gaussianGram (G ∘ xStar) ε *
      Matrix.consensusProjMatrix (Fin N) ≠ 0)
    (hnorm : ‖Matrix.consensusProjMatrix (Fin N) * gaussianGram z ε *
        Matrix.consensusProjMatrix (Fin N)‖ =
      ‖Matrix.consensusProjMatrix (Fin N) * gaussianGram (G ∘ xStar) ε *
        Matrix.consensusProjMatrix (Fin N)‖) :
    ckaScore (gaussianGram z ε) (gaussianGram (G ∘ xStar) ε) = 1 ↔
      ∃ T : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ i : Fin N, T (xStar i) = z i := by
  set H := Matrix.consensusProjMatrix (Fin N)
  have hHKz : H * gaussianGram z ε * H ≠ 0 := by
    intro hz
    apply hHKy
    rw [← norm_eq_zero, ← hnorm, hz, norm_zero]
  have hy : gaussianGram (G ∘ xStar) ε = gaussianGram xStar ε :=
    gaussianGram_comp_isometry hG xStar ε
  constructor
  · intro hscore
    rw [ckaScore_def, hsic_eq_inner_doublyCentered (isSymm_gaussianGram z ε),
      matrix_inner_div_norm_mul_eq_one_iff hHKz hHKy] at hscore
    obtain ⟨c, hc, hce⟩ := hscore
    have hc1 : c = 1 := by
      have hn : ‖H * gaussianGram (G ∘ xStar) ε * H‖ =
          c * ‖H * gaussianGram z ε * H‖ := by
        rw [hce, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      have hne : ‖H * gaussianGram z ε * H‖ ≠ 0 := norm_ne_zero_iff.mpr hHKz
      have hmul : c * ‖H * gaussianGram z ε * H‖ = 1 * ‖H * gaussianGram z ε * H‖ := by
        linarith [hnorm, hn]
      exact mul_right_cancel₀ hne hmul
    have hconj : H * gaussianGram z ε * H = H * gaussianGram xStar ε * H := by
      rw [← hy, hce, hc1, one_smul]
    have hKeq : gaussianGram z ε = gaussianGram xStar ε :=
      (consensusProj_conj_eq_iff_of_diag_eq (isSymm_gaussianGram z ε)
        (isSymm_gaussianGram xStar ε) (gaussianGram_diag z ε)
        (gaussianGram_diag xStar ε)).mp hconj
    have hcong : Congruent z xStar := by
      rw [congruent_iff_dist_eq]
      intro i j
      have hij : gaussianGram z ε i j = gaussianGram xStar ε i j := congrFun (congrFun hKeq i) j
      rw [gaussianGram_apply, gaussianGram_apply, Real.exp_eq_exp] at hij
      have hmul := congrArg (· * ε) hij
      simp only [div_mul_cancel₀ _ hε.ne', neg_inj] at hmul
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hmul
    exact exists_affineIsometryEquiv_of_congruent hcong
  · rintro ⟨T, hT⟩
    have hKeq : gaussianGram z ε = gaussianGram (G ∘ xStar) ε := by
      rw [hy]
      ext i j
      simp only [gaussianGram_apply, ← hT i, ← hT j, T.dist_map]
    rw [hKeq, ckaScore_def, hsic_eq_inner_doublyCentered (isSymm_gaussianGram _ ε),
      real_inner_self_eq_norm_sq, sq]
    have hn : ‖H * gaussianGram (G ∘ xStar) ε * H‖ ≠ 0 := norm_ne_zero_iff.mpr hHKy
    exact div_self (mul_ne_zero hn hn)

/-- Under the adaptive max-min bandwidth `eq:MaxMin`, any positive scaling + isometry
`z i = α • (T (xStar i))` (`α > 0`) yields `ckaScore = 1` (similarity degeneracy). -/
theorem ckaScore_maxMinBandwidth_similarity {d D N : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)} (hG : Isometry G)
    {xStar : Fin N → EuclideanSpace ℝ (Fin d)}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα : 0 < α) (hbw : 0 < maxMinBandwidth xStar)
    (hHK : Matrix.consensusProjMatrix (Fin N) *
      gaussianGram xStar (maxMinBandwidth xStar) *
      Matrix.consensusProjMatrix (Fin N) ≠ 0) :
    let y : Fin N → EuclideanSpace ℝ (Fin D) := G ∘ xStar
    let z : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ α • T (xStar i)
    ckaScore (gaussianGram z (maxMinBandwidth z))
      (gaussianGram y (maxMinBandwidth y)) = 1 := by
  intro y z
  have hy_dist : ∀ i j : Fin N, dist (y i) (y j) = dist (xStar i) (xStar j) := fun i j ↦
    hG.dist_eq (xStar i) (xStar j)
  have hbw_y : maxMinBandwidth y = maxMinBandwidth xStar := by
    simp only [maxMinBandwidth_def, hy_dist]
  have hy_gram : gaussianGram y (maxMinBandwidth y) =
      gaussianGram xStar (maxMinBandwidth xStar) := by
    rw [hbw_y]
    exact gaussianGram_comp_isometry hG xStar (maxMinBandwidth xStar)
  have hTx_bw : maxMinBandwidth (fun i ↦ T (xStar i)) = maxMinBandwidth xStar := by
    simp only [maxMinBandwidth_def, T.dist_map]
  have hTx_gram : gaussianGram (fun i ↦ T (xStar i))
      (maxMinBandwidth (fun i ↦ T (xStar i))) =
      gaussianGram xStar (maxMinBandwidth xStar) := by
    rw [hTx_bw]
    ext i j
    simp only [gaussianGram_apply, T.dist_map]
  have hbw_Tx : 0 < maxMinBandwidth (fun i ↦ T (xStar i)) := by rwa [hTx_bw]
  have hz_gram : gaussianGram z (maxMinBandwidth z) =
      gaussianGram xStar (maxMinBandwidth xStar) := by
    calc
      gaussianGram z (maxMinBandwidth z)
        = gaussianGram (fun i ↦ T (xStar i)) (maxMinBandwidth (fun i ↦ T (xStar i))) :=
          gaussianGram_maxMinBandwidth_smul hα.ne' (fun i ↦ T (xStar i)) hbw_Tx
      _ = gaussianGram xStar (maxMinBandwidth xStar) := hTx_gram
  rw [hz_gram, hy_gram, ckaScore_def,
    hsic_eq_inner_doublyCentered (isSymm_gaussianGram xStar (maxMinBandwidth xStar)),
    real_inner_self_eq_norm_sq, sq]
  have hn : ‖Matrix.consensusProjMatrix (Fin N) *
      gaussianGram xStar (maxMinBandwidth xStar) *
      Matrix.consensusProjMatrix (Fin N)‖ ≠ 0 := norm_ne_zero_iff.mpr hHK
  exact div_self (mul_ne_zero hn hn)

/-- Exact condition for the paper's literal score `kernelScore K K = 1`: when `H * K * H ≠ 0`,
`kernelScore K K = 1` holds iff all row sums of `K` are equal. -/
theorem kernelScore_self_eq_one_iff_const_rowSum {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsSymm)
    (hHK : Matrix.consensusProjMatrix (Fin N) * K * Matrix.consensusProjMatrix (Fin N) ≠ 0) :
    kernelScore K K = 1 ↔ ∀ i j : Fin N, ∑ k : Fin N, K i k = ∑ k : Fin N, K j k := by
  set H := Matrix.consensusProjMatrix (Fin N)
  have hKH : K * H ≠ 0 := by
    intro h0
    apply hHK
    rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
  have hKH_pos : 0 < ‖K * H‖ := norm_pos_iff.mpr hKH
  have hHKH_pos : 0 < ‖H * K * H‖ := norm_pos_iff.mpr hHK
  rw [kernelScore_def, hsic_eq_inner_doublyCentered hK, real_inner_self_eq_norm_sq,
    div_eq_one_iff_eq (mul_pos hKH_pos hKH_pos).ne', ← sq,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_doublyCentered_eq_iff,
    one_sub_H_mul_symm_mul_H_eq_zero_iff_const_rowSum hK]

private lemma exp_neg_inv_add_bound {t : ℝ} (ht : 0 ≤ t) :
    1 - t ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ (1 + t)⁻¹ := by
  refine ⟨?_, ?_⟩
  · linarith [Real.add_one_le_exp (-t)]
  · rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])

private lemma exp_neg_large_le {t : ℝ} (ht : 90 ≤ t) :
    Real.exp (-t) ≤ (10 : ℝ)⁻¹ ^ 10 := by
  have h1 : Real.exp (-t) ≤ Real.exp (-90) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-90) = (Real.exp (-9)) ^ 10 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp (-9) ≤ (10 : ℝ)⁻¹ := by
    have := (exp_neg_inv_add_bound (by norm_num : (0 : ℝ) ≤ 9)).2
    linarith
  exact h1.trans (h2 ▸ pow_le_pow_left₀ (Real.exp_pos _).le h3 10)

/-- Counterexample 1 (`README.md#formalization-notes`): on `d = D = 1`, `N = 3`, `ε = 1`, `G = id`,
with
`x* = ![0, 1/10, 10]` and `x' = ![0, 2/5, 10]`, the literal score `kernelScore` satisfies
`kernelScore (K x*) (K x*) < 1` and `kernelScore (K x*) (K x*) < kernelScore (K x') (K x*)`,
so `x*` neither attains `1` nor maximizes `kernelScore`. -/
theorem erratum_literal_kernelScore_lt_one_and_not_maximized :
    let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 ![r]
    let xStar : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![pt 0, pt (1 / 10), pt 10]
    let xAlt : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![pt 0, pt (2 / 5), pt 10]
    let KStar := gaussianGram xStar 1
    let KAlt := gaussianGram xAlt 1
    kernelScore KStar KStar < 1 ∧ kernelScore KStar KStar < kernelScore KAlt KStar := by
  intro pt xStar xAlt KStar KAlt
  have hdist : ∀ a b : ℝ, dist (pt a) (pt b) ^ 2 = (a - b) ^ 2 := fun a b ↦ by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp [pt]
  set p : ℝ := Real.exp (-(1 / 100 : ℝ))
  set r₁ : ℝ := Real.exp (-100)
  set r₂ : ℝ := Real.exp (-(9801 / 100 : ℝ))
  set q : ℝ := Real.exp (-(4 / 25 : ℝ))
  set s₂ : ℝ := Real.exp (-(2304 / 25 : ℝ))
  set t : ℝ := Real.exp (-(1 / 200 : ℝ))
  have ht_lo : (199 / 200 : ℝ) ≤ t := by
    have := (exp_neg_inv_add_bound (by norm_num : (0 : ℝ) ≤ 1 / 200)).1
    linarith
  have ht_hi : t ≤ 200 / 201 := by
    have := (exp_neg_inv_add_bound (by norm_num : (0 : ℝ) ≤ 1 / 200)).2
    linarith
  have hp_eq : t ^ 2 = p := by rw [← Real.exp_nat_mul]; norm_num [p, t]
  set s : ℝ := Real.exp (-(1 / 25 : ℝ))
  have hs_eq : t ^ 8 = s := by rw [← Real.exp_nat_mul]; norm_num [s, t]
  have hq_eq : s ^ 4 = q := by rw [← Real.exp_nat_mul]; norm_num [q, s]
  have hp_lo : (99 / 100 : ℝ) ≤ p :=
    (by norm_num : (99 / 100 : ℝ) ≤ (199 / 200) ^ 2).trans
      (hp_eq ▸ pow_le_pow_left₀ (by norm_num) ht_lo 2)
  have hp_hi : p ≤ 9901 / 10000 :=
    (hp_eq ▸ pow_le_pow_left₀ (Real.exp_pos _).le ht_hi 2).trans
      (by norm_num : ((200 / 201 : ℝ) ^ 2) ≤ 9901 / 10000)
  have hs_lo : (9606 / 10000 : ℝ) ≤ s :=
    (by norm_num : (9606 / 10000 : ℝ) ≤ (199 / 200) ^ 8).trans
      (hs_eq ▸ pow_le_pow_left₀ (by norm_num) ht_lo 8)
  have hs_hi : s ≤ 9609 / 10000 :=
    (hs_eq ▸ pow_le_pow_left₀ (Real.exp_pos _).le ht_hi 8).trans
      (by norm_num : ((200 / 201 : ℝ) ^ 8) ≤ 9609 / 10000)
  have hq_lo : (8514 / 10000 : ℝ) ≤ q :=
    (by norm_num : (8514 / 10000 : ℝ) ≤ (9606 / 10000) ^ 4).trans
      (hq_eq ▸ pow_le_pow_left₀ (by norm_num) hs_lo 4)
  have hq_hi : q ≤ 8526 / 10000 :=
    (hq_eq ▸ pow_le_pow_left₀ (Real.exp_pos _).le hs_hi 4).trans
      (by norm_num : ((9609 / 10000 : ℝ) ^ 4) ≤ 8526 / 10000)
  have hr1_nn : 0 ≤ r₁ := (Real.exp_pos _).le
  have hr2_nn : 0 ≤ r₂ := (Real.exp_pos _).le
  have hs2_nn : 0 ≤ s₂ := (Real.exp_pos _).le
  have hr1_hi : r₁ ≤ (10 : ℝ)⁻¹ ^ 10 := exp_neg_large_le (by norm_num)
  have hr2_hi : r₂ ≤ (10 : ℝ)⁻¹ ^ 10 := exp_neg_large_le (by norm_num)
  have hs2_hi : s₂ ≤ (10 : ℝ)⁻¹ ^ 10 := exp_neg_large_le (by norm_num)
  have hKStar_eq : KStar = Matrix.of ![![1, p, r₁], ![p, 1, r₂], ![r₁, r₂, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KStar, gaussianGram_apply, xStar, hdist] <;> norm_num [p, r₁, r₂]
  have hKAlt_eq : KAlt = Matrix.of ![![1, q, r₁], ![q, 1, s₂], ![r₁, s₂, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KAlt, gaussianGram_apply, xAlt, hdist] <;> norm_num [q, r₁, s₂]
  have hHK_ne : Matrix.consensusProjMatrix (Fin 3) * KStar *
      Matrix.consensusProjMatrix (Fin 3) ≠ 0 := by
    intro h0
    have h01 := eq_const_of_consensusProj_mul_eq_zero (isSymm_gaussianGram xStar 1) h0
      (gaussianGram_diag xStar 1) 0 1
    change KStar 0 1 = 1 at h01
    rw [hKStar_eq] at h01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    linarith
  have hlt1 : kernelScore KStar KStar < 1 := by
    have hle := (le_abs_self (kernelScore KStar KStar)).trans
      (abs_kernelScore_le_one (isSymm_gaussianGram xStar 1))
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hrow := (kernelScore_self_eq_one_iff_const_rowSum (isSymm_gaussianGram xStar 1)
      hHK_ne).mp heq 0 2
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hrow
    change KStar 0 0 + KStar 0 1 + KStar 0 2 = KStar 2 0 + KStar 2 1 + KStar 2 2 at hrow
    rw [hKStar_eq] at hrow
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hrow
    have hpr : r₂ < p := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  refine ⟨hlt1, ?_⟩
  -- Compare squares via polynomial expansion of `hsic` and Frobenius norms
  have hH_sym : ∀ (a b c : ℝ),
      let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, a, b], ![a, 1, c], ![b, c, 1]]
      ‖M * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 =
        2 - (4 / 3 : ℝ) * (a + b + c) + (4 / 3 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) -
          (2 / 3 : ℝ) * (a * b + a * c + b * c) := by
    intro a b c M
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [M, Matrix.mul_apply, Fin.sum_univ_three, Matrix.consensusProjMatrix_apply,
      Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  have hhsic_poly : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ),
      let M₁ : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![1, a₁, b₁], ![a₁, 1, c₁], ![b₁, c₁, 1]]
      let M₂ : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![1, a₂, b₂], ![a₂, 1, c₂], ![b₂, c₂, 1]]
      hsic M₁ M₂ =
        2 - (2 / 3 : ℝ) * (a₁ + b₁ + c₁ + a₂ + b₂ + c₂) +
          (10 / 9 : ℝ) * (a₁ * a₂ + b₁ * b₂ + c₁ * c₂) -
          (2 / 9 : ℝ) * (a₁ * b₂ + a₁ * c₂ + b₁ * a₂ + b₁ * c₂ + c₁ * a₂ + c₁ * b₂) := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ M₁ M₂
    simp only [hsic_def, M₁, M₂, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.consensusProjMatrix_apply, Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  -- Check signs and numerical bounds directly via linear interval bounds on quadratic terms
  have hden_star_pos : 0 < ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hHK_ne
    rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
  have hden_alt_pos : 0 < ‖KAlt * Matrix.consensusProjMatrix (Fin 3)‖ := by
    rw [norm_pos_iff]
    intro h0
    have e01 := congrFun (congrFun h0 0) 1
    simp only [hKAlt_eq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.consensusProjMatrix_apply,
      Matrix.of_apply, Fin.isValue, Matrix.zero_apply] at e01
    norm_num at e01
    linarith
  have hp_nn : 0 ≤ p := by linarith
  have hq_nn : 0 ≤ q := by linarith
  have hp_sq_lo : (99 / 100 : ℝ) ^ 2 ≤ p ^ 2 := by nlinarith
  have hp_sq_hi : p ^ 2 ≤ (9901 / 10000 : ℝ) ^ 2 := by nlinarith
  have hq_sq_nn : 0 ≤ q ^ 2 := sq_nonneg _
  have hq_sq_hi : q ^ 2 ≤ (8526 / 10000 : ℝ) ^ 2 := by nlinarith
  have hr1_sq_nn : 0 ≤ r₁ ^ 2 := sq_nonneg _
  have hr2_sq_nn : 0 ≤ r₂ ^ 2 := sq_nonneg _
  have hs2_sq_nn : 0 ≤ s₂ ^ 2 := sq_nonneg _
  have hr1_sq_hi : r₁ ^ 2 ≤ ((10 : ℝ)⁻¹ ^ 10) ^ 2 := by nlinarith
  have hr2_sq_hi : r₂ ^ 2 ≤ ((10 : ℝ)⁻¹ ^ 10) ^ 2 := by nlinarith
  have hs2_sq_hi : s₂ ^ 2 ≤ ((10 : ℝ)⁻¹ ^ 10) ^ 2 := by nlinarith
  have hpr1_nn : 0 ≤ p * r₁ := mul_nonneg hp_nn hr1_nn
  have hpr2_nn : 0 ≤ p * r₂ := mul_nonneg hp_nn hr2_nn
  have hr1r2_nn : 0 ≤ r₁ * r₂ := mul_nonneg hr1_nn hr2_nn
  have hqr1_nn : 0 ≤ q * r₁ := mul_nonneg hq_nn hr1_nn
  have hqs2_nn : 0 ≤ q * s₂ := mul_nonneg hq_nn hs2_nn
  have hr1s2_nn : 0 ≤ r₁ * s₂ := mul_nonneg hr1_nn hs2_nn
  have hpr1_hi : p * r₁ ≤ (9901 / 10000 : ℝ) * (10 : ℝ)⁻¹ ^ 10 :=
    mul_le_mul hp_hi hr1_hi hr1_nn (by norm_num)
  have hpr2_hi : p * r₂ ≤ (9901 / 10000 : ℝ) * (10 : ℝ)⁻¹ ^ 10 :=
    mul_le_mul hp_hi hr2_hi hr2_nn (by norm_num)
  have hr1r2_hi : r₁ * r₂ ≤ (10 : ℝ)⁻¹ ^ 10 * (10 : ℝ)⁻¹ ^ 10 :=
    mul_le_mul hr1_hi hr2_hi hr2_nn (by norm_num)
  have hqr1_hi : q * r₁ ≤ (8526 / 10000 : ℝ) * (10 : ℝ)⁻¹ ^ 10 :=
    mul_le_mul hq_hi hr1_hi hr1_nn (by norm_num)
  have hqs2_hi : q * s₂ ≤ (8526 / 10000 : ℝ) * (10 : ℝ)⁻¹ ^ 10 :=
    mul_le_mul hq_hi hs2_hi hs2_nn (by norm_num)
  have hr1s2_hi : r₁ * s₂ ≤ (10 : ℝ)⁻¹ ^ 10 * (10 : ℝ)⁻¹ ^ 10 :=
    mul_le_mul hr1_hi hs2_hi hs2_nn (by norm_num)
  have hps2_hi : p * s₂ ≤ (9901 / 10000 : ℝ) * (10 : ℝ)⁻¹ ^ 10 :=
    mul_le_mul hp_hi hs2_hi hs2_nn (by norm_num)
  have hqr2_hi : q * r₂ ≤ (8526 / 10000 : ℝ) * (10 : ℝ)⁻¹ ^ 10 :=
    mul_le_mul hq_hi hr2_hi hr2_nn (by norm_num)
  have hr2s2_nn : 0 ≤ r₂ * s₂ := mul_nonneg hr2_nn hs2_nn
  have hpq_lo : (8514 / 10000 : ℝ) * (99 / 100) ≤ q * p :=
    mul_le_mul hq_lo hp_lo (by norm_num) (by linarith)
  have hsq_s_lb : (1986 / 1000 : ℝ) ≤ ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 := by
    rw [hKStar_eq, hH_sym]; linarith
  have hsq_a_ub : ‖KAlt * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 ≤ 1835 / 1000 := by
    rw [hKAlt_eq, hH_sym]; linarith
  have hhsic_s_ub : hsic KStar KStar ≤ 177 / 100 := by
    rw [hKStar_eq, hhsic_poly]; linarith
  have hhsic_a_lb : (1707 / 1000 : ℝ) ≤ hsic KAlt KStar := by
    rw [hKAlt_eq, hKStar_eq, hhsic_poly]; linarith
  have hhsic_star_nn : 0 ≤ hsic KStar KStar := by
    rw [hsic_eq_inner_doublyCentered (isSymm_gaussianGram xStar 1), real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hhsic_alt_nn : 0 ≤ hsic KAlt KStar := by linarith
  have hKS_nn : 0 ≤ kernelScore KStar KStar := by
    rw [kernelScore_def]
    exact div_nonneg hhsic_star_nn (mul_nonneg hden_star_pos.le hden_star_pos.le)
  have hKA_nn : 0 ≤ kernelScore KAlt KStar := by
    rw [kernelScore_def]
    exact div_nonneg hhsic_alt_nn (mul_nonneg hden_alt_pos.le hden_star_pos.le)
  rw [← sq_lt_sq₀ hKS_nn hKA_nn]
  simp only [kernelScore_def, div_pow, mul_pow]
  have hd_s4 : 0 < ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 *
      ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 := by positivity
  have hd_a4 : 0 < ‖KAlt * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 *
      ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 := by positivity
  rw [div_lt_div_iff₀ hd_s4 hd_a4]
  have hLHS_ub : hsic KStar KStar ^ 2 *
      (‖KAlt * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 *
        ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2) ≤
      (177 / 100 : ℝ) ^ 2 * ((1835 / 1000 : ℝ) *
        ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2) := by
    gcongr
  have hRHS_lb : (1707 / 1000 : ℝ) ^ 2 *
      ((1986 / 1000 : ℝ) * ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2) ≤
      hsic KAlt KStar ^ 2 *
        (‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 *
          ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2) := by
    gcongr
  have hden_s2_pos : 0 < ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2 :=
    sq_pos_of_pos hden_star_pos
  have hgap : (177 / 100 : ℝ) ^ 2 * ((1835 / 1000 : ℝ) *
        ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2) <
      (1707 / 1000 : ℝ) ^ 2 * ((1986 / 1000 : ℝ) *
        ‖KStar * Matrix.consensusProjMatrix (Fin 3)‖ ^ 2) := by
    have hcoeff : (177 / 100 : ℝ) ^ 2 * (1835 / 1000) <
        (1707 / 1000 : ℝ) ^ 2 * (1986 / 1000) := by
      norm_num
    rw [← mul_assoc, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hcoeff hden_s2_pos
  linarith

/-- Counterexample 2 (`README.md#formalization-notes`): on `d = D = 1`, `N = 2`, `ε = 1`,
`x* = ![0, 1]` and
`x' = ![0, 2]` are non-congruent yet attain both `kernelScore = 1` and `ckaScore = 1`. -/
theorem erratum_fin_two_nonisometric_score_eq_one :
    let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 ![r]
    let xStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt 0, pt 1]
    let xAlt : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt 0, pt 2]
    kernelScore (gaussianGram xAlt 1) (gaussianGram xStar 1) = 1 ∧
      ckaScore (gaussianGram xAlt 1) (gaussianGram xStar 1) = 1 ∧
      ¬ Congruent xAlt xStar := by
  intro pt xStar xAlt
  have hdist : ∀ a b : ℝ, dist (pt a) (pt b) ^ 2 = (a - b) ^ 2 := fun a b ↦ by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp [pt]
  set p : ℝ := Real.exp (-1)
  set q : ℝ := Real.exp (-4)
  have hp1 : p < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hKs : gaussianGram xStar 1 = Matrix.of ![![1, p], ![p, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gaussianGram_apply, xStar, hdist] <;>
      norm_num [p]
  have hKa : gaussianGram xAlt 1 = Matrix.of ![![1, q], ![q, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gaussianGram_apply, xAlt, hdist] <;>
      norm_num [q]
  have hKaH : ‖gaussianGram xAlt 1 * Matrix.consensusProjMatrix (Fin 2)‖ = 1 - q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith), ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [hKa, Matrix.mul_apply, Fin.sum_univ_two, Matrix.consensusProjMatrix_apply,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  have hKsH : ‖gaussianGram xStar 1 * Matrix.consensusProjMatrix (Fin 2)‖ = 1 - p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith), ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [hKs, Matrix.mul_apply, Fin.sum_univ_two, Matrix.consensusProjMatrix_apply,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  have hHKaH : ‖Matrix.consensusProjMatrix (Fin 2) * gaussianGram xAlt 1 *
      Matrix.consensusProjMatrix (Fin 2)‖ = 1 - q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith), ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [hKa, Matrix.mul_apply, Fin.sum_univ_two, Matrix.consensusProjMatrix_apply,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  have hHKsH : ‖Matrix.consensusProjMatrix (Fin 2) * gaussianGram xStar 1 *
      Matrix.consensusProjMatrix (Fin 2)‖ = 1 - p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith), ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [hKs, Matrix.mul_apply, Fin.sum_univ_two, Matrix.consensusProjMatrix_apply,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  have hhsic : hsic (gaussianGram xAlt 1) (gaussianGram xStar 1) = (1 - q) * (1 - p) := by
    simp only [hsic_def, hKa, hKs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.consensusProjMatrix_apply, Matrix.of_apply, Fin.isValue]
    norm_num; ring
  have hnz : (1 - q) * (1 - p) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [kernelScore_def, hhsic, hKaH, hKsH, div_self hnz]
  · rw [ckaScore_def, hhsic, hHKaH, hHKsH, div_self hnz]
  · intro hcong
    have h01 := (congruent_iff_dist_eq.mp hcong 0 1)
    have hsq := congrArg (· ^ 2) h01
    simp only [xAlt, xStar, Matrix.cons_val_zero, Matrix.cons_val_one, hdist] at hsq
    norm_num at hsq

/-- Counterexample 3 (`README.md#formalization-notes`): on `d = D = 2`, `N = 3`, `ε = 1`, there
exist non-congruent
3-point trajectories `x'` and `x*` with `K' = (1/2) K* + (1/2) J` attaining `ckaScore = 1`. -/
theorem erratum_fin_three_ckaScore_eq_one_nonisometric :
    let pt2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun u v ↦ WithLp.toLp 2 ![u, v]
    let xStar : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 1 0, pt2 2 0]
    let a : ℝ := Real.sqrt (-Real.log ((Real.exp (-1) + 1) / 2))
    let c : ℝ := Real.sqrt (-Real.log ((Real.exp (-4) + 1) / 2))
    let h : ℝ := Real.sqrt (a ^ 2 - (c / 2) ^ 2)
    let xAlt : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 (c / 2) h, pt2 c 0]
    ckaScore (gaussianGram xAlt 1) (gaussianGram xStar 1) = 1 ∧ ¬ Congruent xAlt xStar := by
  intro pt2 xStar a c h xAlt
  have hdist : ∀ u₁ v₁ u₂ v₂ : ℝ, dist (pt2 u₁ v₁) (pt2 u₂ v₂) ^ 2 =
      (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := fun u₁ v₁ u₂ v₂ ↦ by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp [pt2, Fin.sum_univ_two]
  have hp_pos : 0 < (Real.exp (-1) + 1) / 2 := by positivity
  have hp_lt1 : (Real.exp (-1) + 1) / 2 < 1 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hq_pos : 0 < (Real.exp (-4) + 1) / 2 := by positivity
  have hq_lt1 : (Real.exp (-4) + 1) / 2 < 1 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-4 : ℝ) < 0)]
  have ha_sq : a ^ 2 = -Real.log ((Real.exp (-1) + 1) / 2) :=
    Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp_lt1.le))
  have hc_sq : c ^ 2 = -Real.log ((Real.exp (-4) + 1) / 2) :=
    Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_lt1.le))
  have hc_lt_2a : c ^ 2 < 4 * a ^ 2 := by
    rw [ha_sq, hc_sq]
    have hp_ub : (Real.exp (-1) + 1) / 2 < 7 / 10 := by linarith [Real.exp_neg_one_lt_d9]
    have hpow_lt : ((Real.exp (-1) + 1) / 2) ^ 4 < (Real.exp (-4) + 1) / 2 := by
      have h1 : ((Real.exp (-1) + 1) / 2) ^ 4 < (7 / 10 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hp_ub hp_pos.le (by norm_num)
      have h2 : (7 / 10 : ℝ) ^ 4 < 1 / 2 := by norm_num
      have h3 : (1 / 2 : ℝ) < (Real.exp (-4) + 1) / 2 := by linarith [Real.exp_pos (-4)]
      linarith
    have hlog := Real.log_lt_log (pow_pos hp_pos 4) hpow_lt
    rw [Real.log_pow] at hlog
    linarith
  have hh_sq : h ^ 2 = a ^ 2 - (c / 2) ^ 2 :=
    Real.sq_sqrt (by linarith)
  have h01_eq : gaussianGram xAlt 1 0 1 =
      (1 / 2 : ℝ) * gaussianGram xStar 1 0 1 + (1 - 1 / 2) := by
    simp only [gaussianGram_apply, xAlt, xStar, Matrix.cons_val_zero, Matrix.cons_val_one, hdist]
    have hs : (0 - c / 2) ^ 2 + (0 - h) ^ 2 = a ^ 2 := by linarith [hh_sq]
    rw [hs, ha_sq, div_one, neg_neg, Real.exp_log hp_pos]
    norm_num [Real.exp_neg]; ring
  have h02_eq : gaussianGram xAlt 1 0 2 =
      (1 / 2 : ℝ) * gaussianGram xStar 1 0 2 + (1 - 1 / 2) := by
    simp only [gaussianGram_apply, xAlt, xStar, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hdist]
    have hs : (0 - c) ^ 2 + (0 - 0) ^ 2 = c ^ 2 := by ring
    rw [hs, hc_sq, div_one, neg_neg, Real.exp_log hq_pos]
    norm_num [Real.exp_neg]; ring
  have h12_eq : gaussianGram xAlt 1 1 2 =
      (1 / 2 : ℝ) * gaussianGram xStar 1 1 2 + (1 - 1 / 2) := by
    simp only [gaussianGram_apply, xAlt, xStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hdist, hdist]
    have hs : (c / 2 - c) ^ 2 + (h - 0) ^ 2 = a ^ 2 := by linarith [hh_sq]
    rw [hs, ha_sq, div_one, neg_neg, Real.exp_log hp_pos]
    norm_num [Real.exp_neg]; ring
  have h10_eq : gaussianGram xAlt 1 1 0 =
      (1 / 2 : ℝ) * gaussianGram xStar 1 1 0 + (1 - 1 / 2) := by
    have hKa_sym := (isSymm_gaussianGram xAlt 1).eq
    have hKs_sym := (isSymm_gaussianGram xStar 1).eq
    rw [← congrFun (congrFun hKa_sym 1) 0, ← congrFun (congrFun hKs_sym 1) 0]
    exact h01_eq
  have h20_eq : gaussianGram xAlt 1 2 0 =
      (1 / 2 : ℝ) * gaussianGram xStar 1 2 0 + (1 - 1 / 2) := by
    have hKa_sym := (isSymm_gaussianGram xAlt 1).eq
    have hKs_sym := (isSymm_gaussianGram xStar 1).eq
    rw [← congrFun (congrFun hKa_sym 2) 0, ← congrFun (congrFun hKs_sym 2) 0]
    exact h02_eq
  have h21_eq : gaussianGram xAlt 1 2 1 =
      (1 / 2 : ℝ) * gaussianGram xStar 1 2 1 + (1 - 1 / 2) := by
    have hKa_sym := (isSymm_gaussianGram xAlt 1).eq
    have hKs_sym := (isSymm_gaussianGram xStar 1).eq
    rw [← congrFun (congrFun hKa_sym 2) 1, ← congrFun (congrFun hKs_sym 2) 1]
    exact h12_eq
  have haff : ∀ i j : Fin 3,
      gaussianGram xAlt 1 i j = (1 / 2 : ℝ) * gaussianGram xStar 1 i j + (1 - 1 / 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only
    · simp
    · exact h01_eq
    · exact h02_eq
    · exact h10_eq
    · simp
    · exact h12_eq
    · exact h20_eq
    · exact h21_eq
    · simp
  have hHKs_ne : Matrix.consensusProjMatrix (Fin 3) * gaussianGram xStar 1 *
      Matrix.consensusProjMatrix (Fin 3) ≠ 0 := by
    intro h0
    have hKs_sym := isSymm_gaussianGram xStar 1
    have h12 := eq_const_of_consensusProj_mul_eq_zero hKs_sym h0
      (gaussianGram_diag xStar 1) 0 2
    simp only [gaussianGram_apply, xStar, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h12
    rw [hdist] at h12
    norm_num at h12
  have hHKa_ne : Matrix.consensusProjMatrix (Fin 3) * gaussianGram xAlt 1 *
      Matrix.consensusProjMatrix (Fin 3) ≠ 0 := by
    intro h0
    have hKa_sym := isSymm_gaussianGram xAlt 1
    have h01 := eq_const_of_consensusProj_mul_eq_zero hKa_sym h0 (gaussianGram_diag xAlt 1) 0 1
    rw [haff 0 1] at h01
    simp only [gaussianGram_apply, xStar, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    rw [hdist] at h01
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num at h01
    linarith
  refine ⟨?_, ?_⟩
  · exact (ckaScore_eq_one_iff_affineKernel (isSymm_gaussianGram xAlt 1)
      (isSymm_gaussianGram xStar 1) (gaussianGram_diag xAlt 1)
      (gaussianGram_diag xStar 1) hHKa_ne hHKs_ne).mpr ⟨1 / 2, by norm_num, haff⟩
  · intro hcong
    have h01 := congrArg (· ^ 2) (congruent_iff_dist_eq.mp hcong 0 1)
    simp only [xAlt, xStar, Matrix.cons_val_zero, Matrix.cons_val_one, hdist] at h01
    have ha1 : a ^ 2 = 1 := by linarith [hh_sq]
    have hlog : Real.log ((Real.exp (-1) + 1) / 2) = -1 := by linarith [ha_sq]
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log hp_pos] at hexp
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end RepairedLemmaAndErrata

end Papers.arxiv_2009_04142
