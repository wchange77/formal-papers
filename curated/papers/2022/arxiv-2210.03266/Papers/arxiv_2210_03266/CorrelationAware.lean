module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan R. Pote, Bhaskar D. Rao, "Maximum
   Likelihood-based Gridless DoA Estimation Using Structured Covariance Matrix Recovery and SBL
   with Grid Refinement", arXiv:2210.03266 (v1), https://arxiv.org/abs/2210.03266v1, DOI:
   https://doi.org/10.1109/TSP.2023.3254919. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03266.Defs
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Correlation-Aware SBL, Constrained SBL Equivalence, and KL Mismatch (Section II)

This module formalizes Section II and Appendix A of `arXiv:2210.03266v1`, built on the shared
carriers in `Papers.arxiv_2210_03266.Defs`, `PaperLib.LinearAlgebra.Matrix.CrossApproximation`,
`PaperLib.Analysis.Matrix.ComplexLogDet`, and
`PaperLib.Analysis.Toeplitz.VandermondeDecomposition`:

- **Angle-direction bijection (`Set.BijOn`)**: `sin_mem_Ico`, `arcsin_mem_Ico`, `arcsin_sin_Ico`,
  `sin_arcsin_Ico`, `bijOn_sin_Ico`, `bijOn_arcsin_Ico` via `angleDirEquiv`.
- **Section II.A (Proposition 1)**: `sblCov_signal_eq_khatriRao`,
  `sblCov_eq_of_khatriRao_mulVec_eq`, `sblCost_eq_of_khatriRao_mulVec_eq`, and
  `exists_const_sblCost_on_khatriRao_fiber` via `Matrix.khatriRao`.
- **Section II.B (`\label{eq:qiaocorraw}`, Proposition 2
  `\label{prop:toepcon}`, Appendix A `\label{sec:app_prop}`)**: `colVec`,
  `khatriRaoConj_mulVec_eq_colVec`, Euclidean–Frobenius constraint equivalence, `IsGlobalMinSBL`,
  `IsGlobalMinConstrainedSBL`, and `isGlobalMinConstrainedSBL_iff`.
- **Section II.C (`\label{eq:Toepcost}`, Remark 2)**: `structCovMLECost_ulaGridArray`,
  `structCovFeasible_ulaGridArray_iff`, `exists_ula_vandermonde_doa_of_not_posDef`,
  `ula_vandermonde_doa_unique`, and `existsUnique_ula_vandermonde_doa_of_not_posDef`.
- **Section II.D**: `gaussianKLDivergence`,
  `klDivergence_eq_gaussNegLogLik_sub`, `isMinOn_klDivergence_iff_isMinOn_gaussNegLogLik`,
  `gaussianKLDivergence_nonneg`, `gaussianKLDivergence_eq_zero_iff`, `correlatedSourceCov`, and
  `isMinOn_klDivergence_correlatedSourceCov_iff`.
- **Non-vacuity witness**: `correlationAware_nonvacuity_witness`.

## Source correspondence

- `main.tex` Section II.A (lines 555–586): angle-to-direction bijection and Khatri–Rao fiber
  invariance of the SBL cost (Proposition 1).
- `main.tex` Section II.B (lines 588–612) and Appendix A (lines 961–982): Khatri–Rao diversity
  minimization constraint, constrained SBL, and
  global minimizer equivalence.
- `main.tex` Section II.C (lines 613–625): ULA `Toep(v)` objective and
  low-rank Carathéodory–Fejér Vandermonde DoA uniqueness (Remark 2).
- `main.tex` Section II.D (lines 638–648): KL divergence mismatch under correlated sources.

## Formalization Notes

- In Appendix A (`main.tex` line 981), with `B = Φ Γ* Φ^H + λ* I` and `C = α I` for
  `α ∈ (0, λ*)`, the matrix `B - C` corresponds to `(Γ*, λ* - α)` rather than `(Γ*, λ* + α)`;
  the proof of `isGlobalMinConstrainedSBL_iff` uses `lamStar - α`.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2210_03266

/-! ### 1. Angle-to-Direction Bijection (`Set.BijOn`) -/

section AngleBijection

/-- `Real.sin` maps `[-π / 2, π / 2)` into `[-1, 1)`. -/
theorem sin_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) :
    Real.sin θ ∈ Set.Ico (-1 : ℝ) 1 := by
  simpa only [coe_angleDirEquiv] using (angleDirEquiv ⟨θ, hθ⟩).2

/-- `Real.arcsin` maps `[-1, 1)` into `[-π / 2, π / 2)`. -/
theorem arcsin_mem_Ico {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    Real.arcsin u ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2) := by
  simpa only [coe_angleDirEquiv_symm] using (angleDirEquiv.symm ⟨u, hu⟩).2

/-- `Real.arcsin` is a left inverse to `Real.sin` on `[-π / 2, π / 2)`. -/
theorem arcsin_sin_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) :
    Real.arcsin (Real.sin θ) = θ := by
  have h := congrArg Subtype.val (angleDirEquiv.symm_apply_apply ⟨θ, hθ⟩)
  simpa only [coe_angleDirEquiv_symm, coe_angleDirEquiv] using h

/-- `Real.sin` is a left inverse to `Real.arcsin` on `[-1, 1)`. -/
theorem sin_arcsin_Ico {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    Real.sin (Real.arcsin u) = u := by
  have h := congrArg Subtype.val (angleDirEquiv.apply_symm_apply ⟨u, hu⟩)
  simpa only [coe_angleDirEquiv, coe_angleDirEquiv_symm] using h

/-- `Real.sin` is a bijection from `[-π / 2, π / 2)` onto `[-1, 1)`. -/
theorem bijOn_sin_Ico :
    Set.BijOn Real.sin (Set.Ico (-Real.pi / 2) (Real.pi / 2)) (Set.Ico (-1 : ℝ) 1) :=
  Set.InvOn.bijOn ⟨fun _ hθ ↦ arcsin_sin_Ico hθ, fun _ hu ↦ sin_arcsin_Ico hu⟩
    (fun _ hθ ↦ sin_mem_Ico hθ) (fun _ hu ↦ arcsin_mem_Ico hu)

/-- `Real.arcsin` is a bijection from `[-1, 1)` onto `[-π / 2, π / 2)`. -/
theorem bijOn_arcsin_Ico :
    Set.BijOn Real.arcsin (Set.Ico (-1 : ℝ) 1) (Set.Ico (-Real.pi / 2) (Real.pi / 2)) :=
  Set.InvOn.bijOn ⟨fun _ hu ↦ sin_arcsin_Ico hu, fun _ hθ ↦ arcsin_sin_Ico hθ⟩
    (fun _ hu ↦ arcsin_mem_Ico hu) (fun _ hθ ↦ sin_mem_Ico hθ)

end AngleBijection

/-! ### 2. Section II.A — Khatri–Rao Invariance (Proposition 1) -/

section KhatriRaoInvariance

/-- Entrywise identity for `Φ diag(z) Φ^H` via `Matrix.khatriRao Φ (Φ.map star)`. -/
theorem mul_diagonal_mul_conjTranspose_eq_khatriRao {M G : ℕ}
    (Φ : Matrix (Fin M) (Fin G) ℂ) (z : Fin G → ℂ) (m n : Fin M) :
    (Φ * Matrix.diagonal z * Φᴴ) m n =
      (Matrix.khatriRao Φ (Φ.map star) *ᵥ z) (m, n) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Matrix.khatriRao_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  ring

/-- The `(m, n)` entry of the SBL signal covariance `Φ diag(γ) Φ^H` equals the `(m, n)` entry of
`(Φ ⊙ Φ^c) *ᵥ γ` (`main.tex` Proposition 1). -/
theorem sblCov_signal_eq_khatriRao {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (γ : Fin G → ℝ)
    (m n : Fin M) :
    (Φ * Matrix.diagonal (fun g ↦ (γ g : ℂ)) * Φᴴ) m n =
      (Matrix.khatriRao Φ (Φ.map star) *ᵥ fun g ↦ (γ g : ℂ)) (m, n) :=
  mul_diagonal_mul_conjTranspose_eq_khatriRao Φ (fun g ↦ (γ g : ℂ)) m n

/-- Equal `Φ ⊙ Φ^c` image vectors yield identical SBL model covariances `sblCov`. -/
theorem sblCov_eq_of_khatriRao_mulVec_eq {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    {γ₁ γ₂ : Fin G → ℝ} (lam : ℝ)
    (h : (Matrix.khatriRao Φ (Φ.map star) *ᵥ fun g ↦ (γ₁ g : ℂ)) =
      (Matrix.khatriRao Φ (Φ.map star) *ᵥ fun g ↦ (γ₂ g : ℂ))) :
    sblCov Φ γ₁ lam = sblCov Φ γ₂ lam := by
  ext m n
  rw [sblCov_def, sblCov_def, Matrix.add_apply, Matrix.add_apply,
    sblCov_signal_eq_khatriRao, sblCov_signal_eq_khatriRao, h]

/-- **Khatri–Rao invariance of SBL cost** (`main.tex` Section II.A, Proposition 1):
`sblCost Φ R γ lam` depends on `γ` solely through `Matrix.khatriRao Φ (Φ.map star) *ᵥ γ`. -/
theorem sblCost_eq_of_khatriRao_mulVec_eq {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) {γ₁ γ₂ : Fin G → ℝ} (lam : ℝ)
    (h : (Matrix.khatriRao Φ (Φ.map star) *ᵥ fun g ↦ (γ₁ g : ℂ)) =
      (Matrix.khatriRao Φ (Φ.map star) *ᵥ fun g ↦ (γ₂ g : ℂ))) :
    sblCost Φ R γ₁ lam = sblCost Φ R γ₂ lam := by
  rw [sblCost_def, sblCost_def, sblCov_eq_of_khatriRao_mulVec_eq Φ lam h]

/-- **Proposition 1 (`main.tex` L581–586)**: for any fixed `w : Fin M × Fin M → ℂ` and `lam : ℝ`,
the SBL objective `sblCost Φ R γ lam` is constant on the nonnegative Khatri–Rao fiber
`{γ ≥ 0 | (Φ ⊙ Φ^c) γ = w}`. -/
theorem exists_const_sblCost_on_khatriRao_fiber {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) (lam : ℝ) (w : Fin M × Fin M → ℂ) :
    ∃ c : ℝ, ∀ γ ∈ {γ : Fin G → ℝ |
      (∀ g, 0 ≤ γ g) ∧ (Matrix.khatriRao Φ (Φ.map star) *ᵥ fun g ↦ (γ g : ℂ)) = w},
      sblCost Φ R γ lam = c := by
  classical
  let S : Set (Fin G → ℝ) :=
    {γ : Fin G → ℝ |
      (∀ g, 0 ≤ γ g) ∧ (Matrix.khatriRao Φ (Φ.map star) *ᵥ fun g ↦ (γ g : ℂ)) = w}
  by_cases hne : S.Nonempty
  · obtain ⟨γ₀, hγ₀⟩ := hne
    refine ⟨sblCost Φ R γ₀ lam, fun γ hγ ↦ ?_⟩
    exact sblCost_eq_of_khatriRao_mulVec_eq Φ R lam (hγ.2.trans hγ₀.2.symm)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun γ hγ ↦ ?_⟩
    exfalso
    exact (hne ▸ hγ : γ ∈ (∅ : Set (Fin G → ℝ)))

end KhatriRaoInvariance

/-! ### 3. Section II.B — Diversity Minimization (`eq:qiaocorraw`) & Constrained SBL -/

section DiversityAndConstrainedSBL

/-- Column-major vectorization `vec(A)` of a matrix `A : Matrix m n R`, indexed by `n × m` via
`(j, i) ↦ A i j` (`main.tex` `\label{eq:qiaocorraw}`). -/
def colVec {m n R : Type*} (A : Matrix m n R) : n × m → R :=
  fun ji ↦ A ji.2 ji.1

/-- Definitional expansion of `colVec`. -/
theorem colVec_def {m n R : Type*} (A : Matrix m n R) :
    colVec A = fun ji ↦ A ji.2 ji.1 := by
  rfl

/-- Entrywise evaluation of `colVec`. -/
@[simp, grind =]
theorem colVec_apply {m n R : Type*} (A : Matrix m n R) (ji : n × m) :
    colVec A ji = A ji.2 ji.1 := by
  rfl

/-- Linearity of `colVec` under matrix subtraction. -/
theorem colVec_sub {m n R : Type*} [Sub R] (A B : Matrix m n R) :
    colVec (A - B) = colVec A - colVec B := by
  rfl

/-- Entrywise identity for `Φ_KR = Φ^c ⊙ Φ` in `\label{eq:qiaocorraw}`:
`((Φ^c ⊙ Φ) *ᵥ z) (j, i) = (Φ diag(z) Φ^H) i j`. -/
theorem khatriRaoConj_mulVec_apply {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (z : Fin G → ℂ)
    (i j : Fin M) :
    (Matrix.khatriRao (Φ.map star) Φ *ᵥ z) (j, i) = (Φ * Matrix.diagonal z * Φᴴ) i j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Matrix.khatriRao_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  ring

/-- Vectorization identity `Φ_KR z = vec(Φ diag(z) Φ^H)` for `Φ_KR = Φ^c ⊙ Φ`. -/
theorem khatriRaoConj_mulVec_eq_colVec {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (z : Fin G → ℂ) :
    Matrix.khatriRao (Φ.map star) Φ *ᵥ z = colVec (Φ * Matrix.diagonal z * Φᴴ) := by
  ext ⟨j, i⟩
  rw [khatriRaoConj_mulVec_apply, colVec_apply]

/-- Squared Euclidean residual `‖vec(R) - Φ_KR z‖₂²` equals the squared Frobenius residual
`‖R - Φ diag(z) Φ^H‖_F²`. -/
theorem sum_norm_sq_colVec_sub_khatriRao_eq {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) (z : Fin G → ℂ) :
    ∑ p : Fin M × Fin M, ‖colVec R p - (Matrix.khatriRao (Φ.map star) Φ *ᵥ z) p‖ ^ 2 =
      ∑ i : Fin M, ∑ j : Fin M, ‖R i j - (Φ * Matrix.diagonal z * Φᴴ) i j‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colVec_apply, khatriRaoConj_mulVec_apply]

/-- Euclidean residual constraint `‖vec(R) - Φ_KR z‖₂ ≤ ε` is equivalent to the Frobenius
residual constraint `‖R - Φ diag(z) Φ^H‖_F ≤ ε`. -/
theorem sqrt_sum_norm_sq_colVec_sub_khatriRao_le_iff {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) (z : Fin G → ℂ) (ε : ℝ) :
    Real.sqrt (∑ p : Fin M × Fin M,
        ‖colVec R p - (Matrix.khatriRao (Φ.map star) Φ *ᵥ z) p‖ ^ 2) ≤ ε ↔
      Real.sqrt (∑ i : Fin M, ∑ j : Fin M,
        ‖R i j - (Φ * Matrix.diagonal z * Φᴴ) i j‖ ^ 2) ≤ ε := by
  rw [sum_norm_sq_colVec_sub_khatriRao_eq]

open scoped Matrix.Norms.Frobenius in
/-- `EuclideanSpace` `ℓ₂` norm of `vec(R) - Φ_KR z` equals the Frobenius norm of
`R - Φ diag(z) Φ^H`. -/
theorem norm_toLp_colVec_sub_khatriRao_eq_frobenius {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) (z : Fin G → ℂ) :
    ‖WithLp.toLp 2 (colVec R - Matrix.khatriRao (Φ.map star) Φ *ᵥ z)‖ =
      ‖R - Φ * Matrix.diagonal z * Φᴴ‖ := by
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  simp only [Real.rpow_two]
  change ∑ p : Fin M × Fin M, ‖colVec R p - (Matrix.khatriRao (Φ.map star) Φ *ᵥ z) p‖ ^ 2 =
      ∑ i : Fin M, ∑ j : Fin M, ‖(R - Φ * Matrix.diagonal z * Φᴴ) i j‖ ^ 2
  rw [sum_norm_sq_colVec_sub_khatriRao_eq Φ R z]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- `ℓ₂`-constraint equivalence `‖vec(R) - Φ_KR z‖₂ ≤ ε ↔ ‖R - Φ diag(z) Φ^H‖_F ≤ ε`. -/
theorem norm_toLp_colVec_sub_khatriRao_le_iff_frobenius {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) (z : Fin G → ℂ) (ε : ℝ) :
    ‖WithLp.toLp 2 (colVec R - Matrix.khatriRao (Φ.map star) Φ *ᵥ z)‖ ≤ ε ↔
      ‖R - Φ * Matrix.diagonal z * Φᴴ‖ ≤ ε := by
  rw [norm_toLp_colVec_sub_khatriRao_eq_frobenius]

/-- Global minimizer predicate for the unconstrained SBL problem over
`(γ, lam)` with `γ ≥ 0`, `lam ≥ 0`, and `sblCov Φ γ lam` positive definite. -/
def IsGlobalMinSBL {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) (γStar : Fin G → ℝ) (lamStar : ℝ) : Prop :=
  (∀ g, 0 ≤ γStar g) ∧ 0 ≤ lamStar ∧ (sblCov Φ γStar lamStar).PosDef ∧
    ∀ γ lam, (∀ g, 0 ≤ γ g) → 0 ≤ lam → (sblCov Φ γ lam).PosDef →
      sblCost Φ R γStar lamStar ≤ sblCost Φ R γ lam

/-- Definitional expansion of `IsGlobalMinSBL`. -/
theorem isGlobalMinSBL_def {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) (γStar : Fin G → ℝ) (lamStar : ℝ) :
    IsGlobalMinSBL Φ R γStar lamStar ↔
      (∀ g, 0 ≤ γStar g) ∧ 0 ≤ lamStar ∧ (sblCov Φ γStar lamStar).PosDef ∧
        ∀ γ lam, (∀ g, 0 ≤ γ g) → 0 ≤ lam → (sblCov Φ γ lam).PosDef →
          sblCost Φ R γStar lamStar ≤ sblCost Φ R γ lam := by
  rfl

/-- Global minimizer predicate for the Mahalanobis-constrained SBL problem
minimizing `log Re det(sblCov Φ γ lam)` subject to `Re tr((sblCov Φ γ lam)⁻¹ R) ≤ ε`. -/
def IsGlobalMinConstrainedSBL {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (γStar : Fin G → ℝ) (lamStar : ℝ) : Prop :=
  (∀ g, 0 ≤ γStar g) ∧ 0 ≤ lamStar ∧ (sblCov Φ γStar lamStar).PosDef ∧
    Complex.re ((sblCov Φ γStar lamStar)⁻¹ * R).trace ≤ ε ∧
    ∀ γ lam, (∀ g, 0 ≤ γ g) → 0 ≤ lam → (sblCov Φ γ lam).PosDef →
      Complex.re ((sblCov Φ γ lam)⁻¹ * R).trace ≤ ε →
      Real.log (Complex.re (sblCov Φ γStar lamStar).det) ≤
        Real.log (Complex.re (sblCov Φ γ lam).det)

/-- Definitional expansion of `IsGlobalMinConstrainedSBL`. -/
theorem isGlobalMinConstrainedSBL_def {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (γStar : Fin G → ℝ) (lamStar : ℝ) :
    IsGlobalMinConstrainedSBL Φ R ε γStar lamStar ↔
      (∀ g, 0 ≤ γStar g) ∧ 0 ≤ lamStar ∧ (sblCov Φ γStar lamStar).PosDef ∧
        Complex.re ((sblCov Φ γStar lamStar)⁻¹ * R).trace ≤ ε ∧
        ∀ γ lam, (∀ g, 0 ≤ γ g) → 0 ≤ lam → (sblCov Φ γ lam).PosDef →
          Complex.re ((sblCov Φ γ lam)⁻¹ * R).trace ≤ ε →
          Real.log (Complex.re (sblCov Φ γStar lamStar).det) ≤
            Real.log (Complex.re (sblCov Φ γ lam).det) := by
  rfl

private lemma continuousAt_re_trace_inv_sub_smul_one {M : ℕ}
    {B R : Matrix (Fin M) (Fin M) ℂ} (hB : B.PosDef) :
    ContinuousAt (fun α : ℝ ↦
      Complex.re ((B - (α : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ * R).trace) 0 := by
  let f : ℝ → Matrix (Fin M) (Fin M) ℂ :=
    fun α ↦ B - (α : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hf : Continuous f :=
    continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)
  have hdet0 : (f 0).det ≠ 0 := by
    have hpos : 0 < Complex.re B.det := hB.complex_re_det_pos
    intro h0
    have h0' : B.det = 0 := by simpa [f] using h0
    rw [h0', Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hinv_det : ContinuousAt (fun α : ℝ ↦ Ring.inverse (f α).det) 0 := by
    simpa only [Ring.inverse_eq_inv', Pi.inv_def] using
      ((hf.matrix_det.continuousAt (x := 0)).inv₀ hdet0)
  have hinv_mat : ContinuousAt (fun α : ℝ ↦ (f α)⁻¹) 0 := by
    simp_rw [Matrix.inv_def]
    exact hinv_det.smul hf.matrix_adjugate.continuousAt
  have htr_cont : Continuous (fun A : Matrix (Fin M) (Fin M) ℂ ↦ Complex.re (A * R).trace) :=
    Complex.continuous_re.comp (continuous_id.mul continuous_const).matrix_trace
  have htr : ContinuousAt (fun α : ℝ ↦ Complex.re ((f α)⁻¹ * R).trace) 0 :=
    htr_cont.continuousAt.comp hinv_mat
  simpa [f] using htr

/-- **Proposition 2 (`main.tex` `\label{prop:toepcon}`, Appendix A `\label{sec:app_prop}`)**:
if `(γStar, lamStar)` globally minimizes the unconstrained SBL cost with `0 < lamStar`, then
`(γStar, lamStar)` globally minimizes the constrained SBL problem with bound `ε` if and only if
`ε = Re tr((sblCov Φ γStar lamStar)⁻¹ R)`. -/
theorem isGlobalMinConstrainedSBL_iff {M G : ℕ} [NeZero M]
    (Φ : Matrix (Fin M) (Fin G) ℂ) {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef)
    {ε : ℝ} {γStar : Fin G → ℝ} {lamStar : ℝ}
    (hmin : IsGlobalMinSBL Φ R γStar lamStar) (hlam : 0 < lamStar) :
    IsGlobalMinConstrainedSBL Φ R ε γStar lamStar ↔
      ε = Complex.re ((sblCov Φ γStar lamStar)⁻¹ * R).trace := by
  obtain ⟨hγStar, hlamStar, hB_pd, hopt⟩ := hmin
  set B : Matrix (Fin M) (Fin M) ℂ := sblCov Φ γStar lamStar
  constructor
  · intro hcmin
    obtain ⟨_, _, _, hfeas, hcon⟩ := hcmin
    by_contra hne
    have hlt : Complex.re (B⁻¹ * R).trace < ε := lt_of_le_of_ne hfeas (Ne.symm hne)
    have hcont := continuousAt_re_trace_inv_sub_smul_one (R := R) hB_pd
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε - Complex.re (B⁻¹ * R).trace)
      (sub_pos.mpr hlt)
    set α : ℝ := min (δ / 2) (lamStar / 2)
    have hα_pos : 0 < α := lt_min (half_pos hδ_pos) (half_pos hlam)
    have hα_lt_lam : α < lamStar := (min_le_right _ _).trans_lt (half_lt_self hlam)
    have hα_lt_δ : α < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hBα_eq : B - (α : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        sblCov Φ γStar (lamStar - α) := by
      dsimp only [B]
      rw [sblCov_def, sblCov_def, add_sub_assoc, ← sub_smul, Complex.ofReal_sub]
    have hBα_pd : (sblCov Φ γStar (lamStar - α)).PosDef :=
      posDef_sblCov Φ hγStar (sub_pos.mpr hα_lt_lam)
    have hdiff_pd : (B - sblCov Φ γStar (lamStar - α)).PosDef := by
      rw [← hBα_eq, sub_sub_cancel]
      simpa [Complex.real_smul] using (Matrix.PosDef.one (n := Fin M) (R := ℂ)).smul hα_pos
    have hBα_le : sblCov Φ γStar (lamStar - α) ≤ B :=
      Matrix.le_iff.mpr (Matrix.PosDef.posSemidef hdiff_pd)
    have htr_ge : Complex.re (B⁻¹ * R).trace ≤
        Complex.re ((sblCov Φ γStar (lamStar - α))⁻¹ * R).trace :=
      Matrix.re_trace_inv_mul_le_of_le hBα_pd hBα_le hR
    have hdist : dist α 0 < δ := by
      simpa [Real.dist_eq, sub_zero, abs_of_pos hα_pos] using hα_lt_δ
    have htr_near := hδ hdist
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, Real.dist_eq] at htr_near
    rw [hBα_eq, abs_of_nonneg (sub_nonneg.mpr htr_ge)] at htr_near
    have htr_le : Complex.re ((sblCov Φ γStar (lamStar - α))⁻¹ * R).trace ≤ ε := by linarith
    have hlog_le : Real.log (Complex.re B.det) ≤
        Real.log (Complex.re (sblCov Φ γStar (lamStar - α)).det) :=
      hcon γStar (lamStar - α) hγStar (sub_pos.mpr hα_lt_lam).le hBα_pd htr_le
    have hlog_lt : Real.log (Complex.re (sblCov Φ γStar (lamStar - α)).det) <
        Real.log (Complex.re B.det) :=
      Matrix.re_log_det_lt_of_posDef_sub hBα_pd hdiff_pd
    exact (hlog_lt.trans_le hlog_le).false
  · rintro rfl
    refine ⟨hγStar, hlamStar, hB_pd, le_rfl, fun γ lam hγ hlam' hC_pd htr_le ↦ ?_⟩
    have hcost := hopt γ lam hγ hlam' hC_pd
    rw [sblCost_def, sblCost_def, gaussNegLogLik_def, gaussNegLogLik_def] at hcost
    linarith

end DiversityAndConstrainedSBL

/-! ### 4. Section II.C — ULA `Toep(v)` Objective & Carathéodory–Fejér DoA Uniqueness -/

section ULAToeplitzAndUniqueness

/-- On a uniform linear array `ulaGridArray M hM`, `structCovMLECost` reduces to the Toeplitz
objective `log Re det(Toep(v) + λ I) + Re tr((Toep(v) + λ I)⁻¹ R)`. -/
theorem structCovMLECost_ulaGridArray {M : ℕ} (hM : 0 < M) (R : Matrix (Fin M) (Fin M) ℂ)
    (v : Fin M → ℂ) (lam : ℝ) :
    structCovMLECost (ulaGridArray M hM) R v lam =
      gaussNegLogLik (Matrix.toeplitzFromFirstRow M v + (lam : ℂ) • 1) R := by
  have h := structCovMLECost_def (ulaGridArray M hM) R v lam
  rw [h, structCovMat_ulaGridArray hM v]

/-- Feasibility characterization for `StructCovFeasible` on `ulaGridArray M hM`. -/
theorem structCovFeasible_ulaGridArray_iff {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) (lam : ℝ) :
    StructCovFeasible (ulaGridArray M hM) v lam ↔
      (Matrix.toeplitzFromFirstRow M v).PosSemidef ∧ 0 ≤ lam ∧
        (Matrix.toeplitzFromFirstRow M v + (lam : ℂ) • 1).PosDef := by
  have h := structCovFeasible_def (ulaGridArray M hM) v lam
  simp only [h, ulaGridArray_aperture, structCovMat_ulaGridArray hM v]

private lemma injOn_steeringNode_Ico :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp (-(Real.sin θ : ℂ) * Real.pi * Complex.I))
      (Set.Ico (-Real.pi / 2) (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hu := Matrix.injOn_exp_neg_pi_mul_I (sin_mem_Ico hθ₁) (sin_mem_Ico hθ₂) heq
  have h1 := congrArg Real.arcsin hu
  rwa [arcsin_sin_Ico hθ₁, arcsin_sin_Ico hθ₂] at h1

/-- Existence of a sub-full-rank Vandermonde DoA decomposition for a singular positive semidefinite
ULA Toeplitz matrix (`main.tex` Section II.C, Remark 2). -/
theorem exists_ula_vandermonde_doa_of_not_posDef {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ)
    (hPSD : (Matrix.toeplitzFromFirstRow M v).PosSemidef)
    (hNotPD : ¬ (Matrix.toeplitzFromFirstRow M v).PosDef) :
    ∃ (D : ℕ) (p : Fin D → ℝ) (θ : Fin D → Set.Ico (-Real.pi / 2) (Real.pi / 2)),
      D < M ∧ (∀ k, 0 < p k) ∧ Function.Injective θ ∧
        Matrix.toeplitzFromFirstRow M v =
          ∑ k : Fin D, (p k : ℂ) •
            Matrix.vecMulVec (steeringVec (ulaPositions M) (Real.sin (θ k).1))
              (star (steeringVec (ulaPositions M) (Real.sin (θ k).1))) := by
  classical
  have hT_toep : (Matrix.toeplitzFromFirstRow M v).IsToeplitz :=
    Matrix.isToeplitz_toeplitzFromFirstRow v
  obtain ⟨D, p, z, hD_lt, hp_pos, hz_inj, hz_norm, hT_eq⟩ :=
    Matrix.exists_vandermonde_decomposition_of_not_posDef hM hT_toep hPSD hNotPD
  have hu : ∀ k : Fin D, ∃ u : ℝ, u ∈ Set.Ico (-1 : ℝ) 1 ∧
      Complex.exp (-(u : ℂ) * Real.pi * Complex.I) = z k :=
    fun k ↦ (Matrix.existsUnique_mem_Ico_exp_neg_pi_mul_I (hz_norm k)).exists
  let u : Fin D → ℝ := fun k ↦ Classical.choose (hu k)
  have hu_mem : ∀ k, u k ∈ Set.Ico (-1 : ℝ) 1 := fun k ↦ (Classical.choose_spec (hu k)).1
  have hu_exp : ∀ k, Complex.exp (-(u k : ℂ) * Real.pi * Complex.I) = z k :=
    fun k ↦ (Classical.choose_spec (hu k)).2
  let θ : Fin D → Set.Ico (-Real.pi / 2) (Real.pi / 2) :=
    fun k ↦ angleDirEquiv.symm ⟨u k, hu_mem k⟩
  have hsin_θ : ∀ k, Real.sin (θ k).1 = u k := fun k ↦ by
    have h := congrArg Subtype.val (angleDirEquiv.apply_symm_apply ⟨u k, hu_mem k⟩)
    simpa only [θ, coe_angleDirEquiv, coe_angleDirEquiv_symm] using h
  have hθ_inj : Function.Injective θ := by
    intro k₁ k₂ hθ_eq
    apply hz_inj
    rw [← hu_exp k₁, ← hu_exp k₂, ← hsin_θ k₁, ← hsin_θ k₂, hθ_eq]
  refine ⟨D, p, θ, hD_lt, hp_pos, hθ_inj, ?_⟩
  rw [hT_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [steeringVec_ulaPositions_eq_toeplitzSteeringVec, hsin_θ k, hu_exp k]

/-- Uniqueness of sub-full-rank (`D < M`) ULA Vandermonde DoA decompositions up to a unique
permutation `e : Fin D₁ ≃ Fin D₂` (`main.tex` Section II.C, Remark 2). -/
theorem ula_vandermonde_doa_unique {M D₁ D₂ : ℕ} (hD₁ : D₁ < M) (hD₂ : D₂ < M)
    {p₁ : Fin D₁ → ℝ} {p₂ : Fin D₂ → ℝ} (hp₁ : ∀ k, 0 < p₁ k) (hp₂ : ∀ k, 0 < p₂ k)
    {θ₁ : Fin D₁ → Set.Ico (-Real.pi / 2) (Real.pi / 2)}
    {θ₂ : Fin D₂ → Set.Ico (-Real.pi / 2) (Real.pi / 2)}
    (hθ₁ : Function.Injective θ₁) (hθ₂ : Function.Injective θ₂)
    (heq : ∑ k : Fin D₁, (p₁ k : ℂ) •
        Matrix.vecMulVec (steeringVec (ulaPositions M) (Real.sin (θ₁ k).1))
          (star (steeringVec (ulaPositions M) (Real.sin (θ₁ k).1))) =
      ∑ k : Fin D₂, (p₂ k : ℂ) •
        Matrix.vecMulVec (steeringVec (ulaPositions M) (Real.sin (θ₂ k).1))
          (star (steeringVec (ulaPositions M) (Real.sin (θ₂ k).1)))) :
    ∃! e : Fin D₁ ≃ Fin D₂, (∀ k, θ₂ (e k) = θ₁ k) ∧ (∀ k, p₂ (e k) = p₁ k) := by
  let z₁ : Fin D₁ → ℂ := fun k ↦ Complex.exp (-(Real.sin (θ₁ k).1 : ℂ) * Real.pi * Complex.I)
  let z₂ : Fin D₂ → ℂ := fun k ↦ Complex.exp (-(Real.sin (θ₂ k).1 : ℂ) * Real.pi * Complex.I)
  have hz₁_inj : Function.Injective z₁ := fun k₁ k₂ h ↦
    hθ₁ (Subtype.ext (injOn_steeringNode_Ico (θ₁ k₁).2 (θ₁ k₂).2 h))
  have hz₂_inj : Function.Injective z₂ := fun k₁ k₂ h ↦
    hθ₂ (Subtype.ext (injOn_steeringNode_Ico (θ₂ k₁).2 (θ₂ k₂).2 h))
  have heq' : ∑ k : Fin D₁, (p₁ k : ℂ) •
        Matrix.vecMulVec (Matrix.toeplitzSteeringVec M (z₁ k))
          (star (Matrix.toeplitzSteeringVec M (z₁ k))) =
      ∑ k : Fin D₂, (p₂ k : ℂ) •
        Matrix.vecMulVec (Matrix.toeplitzSteeringVec M (z₂ k))
          (star (Matrix.toeplitzSteeringVec M (z₂ k))) := by
    simpa only [steeringVec_ulaPositions_eq_toeplitzSteeringVec] using heq
  obtain ⟨e, he_z, he_p⟩ :=
    Matrix.vandermonde_decomposition_unique hD₁ hD₂ hp₁ hp₂ hz₁_inj hz₂_inj heq'
  have he_θ : ∀ k, θ₂ (e k) = θ₁ k := fun k ↦
    Subtype.ext (injOn_steeringNode_Ico (θ₂ (e k)).2 (θ₁ k).2 (he_z k))
  refine ⟨e, ⟨he_θ, he_p⟩, fun e' ⟨he'_θ, _⟩ ↦ ?_⟩
  ext k
  exact congrArg Fin.val (hθ₂ ((he'_θ k).trans (he_θ k).symm))

/-- **Existence and uniqueness of low-rank Carathéodory–Fejér DoA decomposition** (`main.tex`
Section II.C, Remark 2): every singular PSD ULA Toeplitz matrix `Toep(v)` admits a decomposition
into `D < M` positive-weighted rank-1 steering outer products at distinct angles in
`[-π / 2, π / 2)`, unique up to a unique permutation of `{0, ..., D - 1}`. -/
theorem existsUnique_ula_vandermonde_doa_of_not_posDef {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ)
    (hPSD : (Matrix.toeplitzFromFirstRow M v).PosSemidef)
    (hNotPD : ¬ (Matrix.toeplitzFromFirstRow M v).PosDef) :
    (∃ (D : ℕ) (p : Fin D → ℝ) (θ : Fin D → Set.Ico (-Real.pi / 2) (Real.pi / 2)),
      D < M ∧ (∀ k, 0 < p k) ∧ Function.Injective θ ∧
        Matrix.toeplitzFromFirstRow M v =
          ∑ k : Fin D, (p k : ℂ) •
            Matrix.vecMulVec (steeringVec (ulaPositions M) (Real.sin (θ k).1))
              (star (steeringVec (ulaPositions M) (Real.sin (θ k).1)))) ∧
      ∀ {D₁ D₂ : ℕ} (_hD₁ : D₁ < M) (_hD₂ : D₂ < M)
        {p₁ : Fin D₁ → ℝ} {p₂ : Fin D₂ → ℝ} (_hp₁ : ∀ k, 0 < p₁ k) (_hp₂ : ∀ k, 0 < p₂ k)
        {θ₁ : Fin D₁ → Set.Ico (-Real.pi / 2) (Real.pi / 2)}
        {θ₂ : Fin D₂ → Set.Ico (-Real.pi / 2) (Real.pi / 2)}
        (_hθ₁ : Function.Injective θ₁) (_hθ₂ : Function.Injective θ₂),
        Matrix.toeplitzFromFirstRow M v =
          ∑ k : Fin D₁, (p₁ k : ℂ) •
            Matrix.vecMulVec (steeringVec (ulaPositions M) (Real.sin (θ₁ k).1))
              (star (steeringVec (ulaPositions M) (Real.sin (θ₁ k).1))) →
        Matrix.toeplitzFromFirstRow M v =
          ∑ k : Fin D₂, (p₂ k : ℂ) •
            Matrix.vecMulVec (steeringVec (ulaPositions M) (Real.sin (θ₂ k).1))
              (star (steeringVec (ulaPositions M) (Real.sin (θ₂ k).1))) →
        ∃! e : Fin D₁ ≃ Fin D₂, (∀ k, θ₂ (e k) = θ₁ k) ∧ (∀ k, p₂ (e k) = p₁ k) := by
  refine ⟨exists_ula_vandermonde_doa_of_not_posDef hM v hPSD hNotPD, ?_⟩
  intro D₁ D₂ hD₁ hD₂ p₁ p₂ hp₁ hp₂ θ₁ θ₂ hθ₁ hθ₂ h1 h2
  exact ula_vandermonde_doa_unique hD₁ hD₂ hp₁ hp₂ hθ₁ hθ₂ (h1.symm.trans h2)

end ULAToeplitzAndUniqueness

/-! ### 5. Section II.D — KL Divergence Mismatch under Correlated Sources -/

section KLDivergenceMismatch

/-- Kullback–Leibler divergence
`D(p_y ‖ f_{y | Ψ}) = log Re det(C) - log Re det(R) - M + Re tr(C⁻¹ R)` between zero-mean
complex Gaussian distributions with covariances `R` and `C` (`main.tex` Section II.D). -/
def gaussianKLDivergence {M : ℕ} (R C : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Real.log (Complex.re C.det) - Real.log (Complex.re R.det) - (M : ℝ) +
    Complex.re (C⁻¹ * R).trace

/-- Definitional expansion of `gaussianKLDivergence`. -/
theorem gaussianKLDivergence_def {M : ℕ} (R C : Matrix (Fin M) (Fin M) ℂ) :
    gaussianKLDivergence R C =
      Real.log (Complex.re C.det) - Real.log (Complex.re R.det) - (M : ℝ) +
        Complex.re (C⁻¹ * R).trace := by
  rfl

/-- `gaussianKLDivergence R C` differs from `gaussNegLogLik C R` by a constant independent of `C`
(`main.tex` `\label{eq:ObFnmain}`). -/
theorem klDivergence_eq_gaussNegLogLik_sub {M : ℕ} (R C : Matrix (Fin M) (Fin M) ℂ) :
    gaussianKLDivergence R C =
      gaussNegLogLik C R - (Real.log (Complex.re R.det) + (M : ℝ)) := by
  rw [gaussianKLDivergence_def, gaussNegLogLik_def]
  ring

/-- Minimizing `gaussianKLDivergence R C` over any set `S` is equivalent to minimizing
`gaussNegLogLik C R` over `S`. -/
theorem isMinOn_klDivergence_iff_isMinOn_gaussNegLogLik {M : ℕ}
    (R : Matrix (Fin M) (Fin M) ℂ) (S : Set (Matrix (Fin M) (Fin M) ℂ))
    (CStar : Matrix (Fin M) (Fin M) ℂ) :
    IsMinOn (fun C ↦ gaussianKLDivergence R C) S CStar ↔
      IsMinOn (fun C ↦ gaussNegLogLik C R) S CStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    klDivergence_eq_gaussNegLogLik_sub, sub_le_sub_iff_right]

private lemma re_trace_inv_mul_sub_eq {M : ℕ} {C R : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosDef) :
    Complex.re (C⁻¹ * (R - C)).trace = Complex.re (C⁻¹ * R).trace - (M : ℝ) := by
  have hunit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  rw [mul_sub, Matrix.nonsing_inv_mul C hunit, Matrix.trace_sub, Matrix.trace_one,
    Complex.sub_re, Complex.natCast_re, Fintype.card_fin]

/-- **Nonnegativity of complex Gaussian KL divergence** (Gibbs' inequality): for all positive
definite `R` and `C`, `0 ≤ gaussianKLDivergence R C`. -/
theorem gaussianKLDivergence_nonneg {M : ℕ} {R C : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosDef) (hC : C.PosDef) : 0 ≤ gaussianKLDivergence R C := by
  have htan := Matrix.re_log_det_le_add_re_trace_mul_sub hC hR
  rw [re_trace_inv_mul_sub_eq hC] at htan
  rw [gaussianKLDivergence_def]
  linarith

/-- **Zero-divergence characterization**: for positive definite `R` and `C`,
`gaussianKLDivergence R C = 0` if and only if `C = R`. -/
theorem gaussianKLDivergence_eq_zero_iff {M : ℕ} {R C : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosDef) (hC : C.PosDef) : gaussianKLDivergence R C = 0 ↔ C = R := by
  have heq := Matrix.re_log_det_eq_add_re_trace_mul_sub_iff hC hR
  rw [re_trace_inv_mul_sub_eq hC] at heq
  rw [gaussianKLDivergence_def]
  constructor
  · intro h0
    exact heq.mp (by linarith)
  · rintro rfl
    have h0 := heq.mpr rfl
    linarith

/-- True received-signal covariance `R_y = Φ_θ R_x Φ_θ^H + σ² I` under arbitrarily correlated
sources with source covariance `Rx : Matrix (Fin K) (Fin K) ℂ` and noise variance `σsq : ℝ`
(`main.tex` Section II.D). -/
def correlatedSourceCov {M K : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ)
    (Rx : Matrix (Fin K) (Fin K) ℂ) (σsq : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  parametricDict p θ * Rx * (parametricDict p θ)ᴴ + (σsq : ℂ) • 1

/-- Definitional expansion of `correlatedSourceCov`. -/
theorem correlatedSourceCov_def {M K : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ)
    (Rx : Matrix (Fin K) (Fin K) ℂ) (σsq : ℝ) :
    correlatedSourceCov p θ Rx σsq =
      parametricDict p θ * Rx * (parametricDict p θ)ᴴ + (σsq : ℂ) • 1 := by
  rfl

/-- `correlatedSourceCov p θ Rx σsq` is Hermitian whenever `Rx` is Hermitian. -/
theorem isHermitian_correlatedSourceCov {M K : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ)
    {Rx : Matrix (Fin K) (Fin K) ℂ} (hRx : Rx.IsHermitian) (σsq : ℝ) :
    (correlatedSourceCov p θ Rx σsq).IsHermitian := by
  rw [correlatedSourceCov_def]
  have hI : ((σsq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  exact (Matrix.isHermitian_mul_mul_conjTranspose (parametricDict p θ) hRx).add hI

/-- `correlatedSourceCov p θ Rx σsq` is positive semidefinite when `Rx.PosSemidef` and
`0 ≤ σsq`. -/
theorem posSemidef_correlatedSourceCov {M K : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ)
    {Rx : Matrix (Fin K) (Fin K) ℂ} (hRx : Rx.PosSemidef) {σsq : ℝ} (hσ : 0 ≤ σsq) :
    (correlatedSourceCov p θ Rx σsq).PosSemidef := by
  rw [correlatedSourceCov_def]
  have hsig : (parametricDict p θ * Rx * (parametricDict p θ)ᴴ).PosSemidef :=
    hRx.mul_mul_conjTranspose_same (parametricDict p θ)
  have hnoise : ((σsq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσ)
  exact hsig.add hnoise

/-- `correlatedSourceCov p θ Rx σsq` is positive definite when `Rx.PosSemidef` and `0 < σsq`. -/
theorem posDef_correlatedSourceCov {M K : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ)
    {Rx : Matrix (Fin K) (Fin K) ℂ} (hRx : Rx.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq) :
    (correlatedSourceCov p θ Rx σsq).PosDef := by
  rw [correlatedSourceCov_def, add_comm]
  have hsig : (parametricDict p θ * Rx * (parametricDict p θ)ᴴ).PosSemidef :=
    hRx.mul_mul_conjTranspose_same (parametricDict p θ)
  have hnoise : ((σsq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
    simpa [Complex.real_smul] using (Matrix.PosDef.one (n := Fin M) (R := ℂ)).smul hσ
  exact hnoise.add_posSemidef hsig

/-- Minimizing the KL divergence `D(p_y ‖ f_{y | (v, lam)})` over any feasible parameter set `S`
is equivalent to minimizing `structCovMLECost A R v lam` over `S`. -/
theorem isMinOn_klDivergence_iff_isMinOn_structCovMLECost {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (S : Set ((Fin A.aperture → ℂ) × ℝ))
    (ψStar : (Fin A.aperture → ℂ) × ℝ) :
    IsMinOn (fun ψ ↦ gaussianKLDivergence R (structCovMat A ψ.1 + (ψ.2 : ℂ) • 1)) S ψStar ↔
      IsMinOn (fun ψ ↦ structCovMLECost A R ψ.1 ψ.2) S ψStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    klDivergence_eq_gaussNegLogLik_sub, structCovMLECost_def, sub_le_sub_iff_right]

/-- **KL mismatch minimization equivalence (`main.tex` `\label{eq:ObFnmain}`)**: for a ULA
`(ulaGridArray M hM)` and arbitrarily correlated sources with true covariance
`R_y = correlatedSourceCov (ulaPositions M) θ Rx σsq`, minimizing `D(p_y ‖ f_{y | (v, lam)})`
over `{ψ | StructCovFeasible (ulaGridArray M hM) ψ.1 ψ.2}` is equivalent to minimizing
`structCovMLECost (ulaGridArray M hM) R_y ψ.1 ψ.2`. -/
theorem isMinOn_klDivergence_correlatedSourceCov_iff {M K : ℕ} (hM : 0 < M)
    (θ : Fin K → ℝ) (Rx : Matrix (Fin K) (Fin K) ℂ) (σsq : ℝ)
    (ψStar : (Fin M → ℂ) × ℝ) :
    let R_y := correlatedSourceCov (ulaPositions M) θ Rx σsq
    let S : Set ((Fin M → ℂ) × ℝ) := {ψ | StructCovFeasible (ulaGridArray M hM) ψ.1 ψ.2}
    IsMinOn (fun ψ ↦ gaussianKLDivergence R_y (Matrix.toeplitzFromFirstRow M ψ.1 + (ψ.2 : ℂ) • 1))
        S ψStar ↔
      IsMinOn (fun ψ ↦ structCovMLECost (ulaGridArray M hM) R_y ψ.1 ψ.2) S ψStar := by
  intro R_y S
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    klDivergence_eq_gaussNegLogLik_sub, structCovMLECost_ulaGridArray, sub_le_sub_iff_right]

end KLDivergenceMismatch

/-! ### 6. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

private lemma omega3_cube :
    Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I) ^ 3 = 1 := by
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (-(2 / 3 : ℝ) * Real.pi * Complex.I) =
      (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma omega3_ne_one :
    Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I) ≠ 1 := by
  have h0 : (0 : ℝ) ∈ Set.Ico (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h23 : (2 / 3 : ℝ) ∈ Set.Ico (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  intro heq
  have hinj := Matrix.injOn_exp_neg_pi_mul_I h23 h0 (by simpa using heq)
  norm_num at hinj

private lemma omega3_sum :
    1 + Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I) +
      Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I) ^ 2 = 0 := by
  set z := Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I)
  have hfac : (z - 1) * (1 + z + z ^ 2) = z ^ 3 - 1 := by ring
  rw [omega3_cube, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega3_ne_one)

private lemma omega3_star :
    star (Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I)) =
      Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I) ^ 2 := by
  set z := Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I)
  have hnorm : ‖z‖ = 1 := Matrix.norm_exp_neg_pi_mul_I (2 / 3)
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  calc star z = (z * z ^ 2) * star z := by rw [show z * z ^ 2 = z ^ 3 by ring, omega3_cube, one_mul]
    _ = z ^ 2 * (z * star z) := by ring
    _ = z ^ 2 := by rw [hzz, mul_one]

private lemma omega3_star_sq :
    star (Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I) ^ 2) =
      Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I) := by
  rw [star_pow, omega3_star, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, omega3_cube,
    one_mul, pow_one]

private lemma dft3_basis_relations :
    let z := Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I)
    let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 1, 1], ![1, z, z ^ 2], ![1, z ^ 2, z]]
    Vᴴ * V = (3 : ℂ) • 1 ∧ V * Vᴴ = (3 : ℂ) • 1 ∧ Vᴴ.det * V.det = 27 := by
  intro z V
  have hcube : z ^ 3 = 1 := omega3_cube
  have hsum : 1 + z + z ^ 2 = 0 := omega3_sum
  have hstar' : starRingEnd ℂ z = z ^ 2 := omega3_star
  have hz6 : z ^ 6 = 1 := by linear_combination (z ^ 3 + 1) * hcube
  have hz5 : z ^ 5 = z ^ 2 := by linear_combination z ^ 2 * hcube
  have hz4 : z ^ 4 = z := by linear_combination z * hcube
  have hz2 : z ^ 2 = -1 - z := by linear_combination hsum
  have hVhV : Vᴴ * V = (3 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.cons_val_fin_one, RCLike.star_def, Fin.sum_univ_three, map_one, map_pow, mul_one,
        one_mul, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, smul_eq_mul, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk] <;>
      (try rw [hstar']) <;> ring_nf <;>
      (try rw [hz6]) <;> (try rw [hz5]) <;> (try rw [hz4]) <;>
      (try rw [hcube]) <;> (try rw [hz2]) <;> ring
  have hVVh : V * Vᴴ = (3 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.cons_val_fin_one, RCLike.star_def, Fin.sum_univ_three, map_one, map_pow, mul_one,
        one_mul, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, smul_eq_mul, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk] <;>
      (try rw [hstar']) <;> ring_nf <;>
      (try rw [hz6]) <;> (try rw [hz5]) <;> (try rw [hz4]) <;>
      (try rw [hcube]) <;> (try rw [hz2]) <;> ring
  have hdet : Vᴴ.det * V.det = 27 := by
    rw [← Matrix.det_mul, hVhV, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  exact ⟨hVhV, hVVh, hdet⟩

private lemma real_log_add_div_ge {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.log c + 1 ≤ Real.log x + c / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hc hx)
  rw [Real.log_div hc.ne' hx.ne'] at h
  linarith

/-- **Concrete non-degenerate ULA non-vacuity witness** (`M = 3`, `G = 2`, `L = 2`):
1. For 3-sensor ULA `ulaPositions 3`, directions `u = ![0, 2 / 3]`, dictionary
   `Φ = dictionaryMatrix (ulaPositions 3) u`, and 2 snapshots `Y` yielding the non-diagonal
   rank-2 sample covariance `R = sampleCov Y`, `(γStar, lamStar) = (![7 / 2, 0], 3 / 2)` is a
   strictly positive-noise global minimizer `IsGlobalMinSBL Φ R γStar lamStar`.
2. By `isGlobalMinConstrainedSBL_iff`, `IsGlobalMinConstrainedSBL Φ R ε γStar lamStar` holds at
   `ε = 3` and fails at `ε = 4`.
3. For `vStar = fun _ ↦ (7 / 2 : ℂ)`, `StructCovFeasible (ulaGridArray 3 _) vStar lamStar`
   holds, `structCovMLECost (ulaGridArray 3 _) R vStar lamStar = sblCost Φ R γStar lamStar`, and
   `Matrix.toeplitzFromFirstRow 3 vStar` is singular PSD with a unique `D = 1 < 3` DoA
   decomposition.
4. On the 6-column ULA dictionary
   `Φ₆ = dictionaryMatrix (ulaPositions 3) ![0, 2 / 3, -2 / 3, 1 / 3, -1 / 3, -1]`,
   distinct nonnegative vectors `γ₁ = ![1, 1, 1, 0, 0, 0]` and `γ₂ = ![0, 0, 0, 1, 1, 1]` share
   the same `Matrix.khatriRao Φ₆ (Φ₆.map star)` image and attain identical SBL cost.
5. For coherent sources `Rx = ![![1, 1], ![1, 1]]` and `σsq = 1`, `correlatedSourceCov` is
   positive definite, non-Toeplitz, and has nonnegative KL divergence to
   `Matrix.toeplitzFromFirstRow 3 vStar + (lamStar : ℂ) • 1`. -/
theorem correlationAware_nonvacuity_witness :
    let z : ℂ := Complex.exp (-(2 / 3 : ℝ) * Real.pi * Complex.I)
    let φ₀ : Fin 3 → ℂ := ![1, 1, 1]
    let φ₂ : Fin 3 → ℂ := ![1, z ^ 2, z]
    let u : Fin 2 → ℝ := ![0, 2 / 3]
    let Φ : Matrix (Fin 3) (Fin 2) ℂ := dictionaryMatrix (ulaPositions 3) u
    let Y : Fin 2 → Fin 3 → ℂ := ![fun m ↦ 2 * φ₀ m + φ₂ m, fun m ↦ 2 * φ₀ m - φ₂ m]
    let R : Matrix (Fin 3) (Fin 3) ℂ := sampleCov Y
    let γStar : Fin 2 → ℝ := ![7 / 2, 0]
    let lamStar : ℝ := 3 / 2
    let A : UniformGridArray 3 := ulaGridArray 3 (by norm_num)
    let vStar : Fin A.aperture → ℂ := fun _ ↦ (7 / 2 : ℂ)
    let u₆ : Fin 6 → ℝ := ![0, 2 / 3, -2 / 3, 1 / 3, -1 / 3, -1]
    let Φ₆ : Matrix (Fin 3) (Fin 6) ℂ := dictionaryMatrix (ulaPositions 3) u₆
    let γ₁ : Fin 6 → ℝ := ![1, 1, 1, 0, 0, 0]
    let γ₂ : Fin 6 → ℝ := ![0, 0, 0, 1, 1, 1]
    let θc : Fin 2 → ℝ := ![0, Real.arcsin (2 / 3)]
    let Rx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 1]]
    let Rcorr : Matrix (Fin 3) (Fin 3) ℂ := correlatedSourceCov (ulaPositions 3) θc Rx 1
    R.PosSemidef ∧ R 0 1 ≠ 0 ∧
      IsGlobalMinSBL Φ R γStar lamStar ∧
      IsGlobalMinConstrainedSBL Φ R 3 γStar lamStar ∧
      ¬ IsGlobalMinConstrainedSBL Φ R 4 γStar lamStar ∧
      StructCovFeasible A vStar lamStar ∧
      structCovMLECost A R vStar lamStar = sblCost Φ R γStar lamStar ∧
      ¬ (Matrix.toeplitzFromFirstRow 3 vStar).PosDef ∧
      (∀ g, 0 ≤ γ₁ g) ∧ (∀ g, 0 ≤ γ₂ g) ∧ γ₁ ≠ γ₂ ∧
      (Matrix.khatriRao Φ₆ (Φ₆.map star) *ᵥ fun g ↦ (γ₁ g : ℂ)) =
        (Matrix.khatriRao Φ₆ (Φ₆.map star) *ᵥ fun g ↦ (γ₂ g : ℂ)) ∧
      sblCost Φ₆ R γ₁ lamStar = sblCost Φ₆ R γ₂ lamStar ∧
      Rcorr.PosDef ∧ ¬ Rcorr.IsToeplitz ∧
      0 ≤ gaussianKLDivergence Rcorr (Matrix.toeplitzFromFirstRow 3 vStar + (lamStar : ℂ) • 1) := by
  intro z φ₀ φ₂ u Φ Y R γStar lamStar A vStar u₆ Φ₆ γ₁ γ₂ θc Rx Rcorr
  have hcube : z ^ 3 = 1 := omega3_cube
  have hsum : 1 + z + z ^ 2 = 0 := omega3_sum
  have hstar : star z = z ^ 2 := omega3_star
  have hstar2 : star (z ^ 2) = z := omega3_star_sq
  let φ₁ : Fin 3 → ℂ := ![1, z, z ^ 2]
  let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![φ₀, φ₁, φ₂]
  have hV_basis := dft3_basis_relations
  obtain ⟨hVhV, hVVh, hVdet⟩ := hV_basis
  have hΦ_eq : Φ = Matrix.of ![![1, 1], ![1, z], ![1, z ^ 2]] := by
    ext m g
    fin_cases m <;> fin_cases g
    · simp [Φ, u, dictionaryMatrix_apply]
    · simp [Φ, u, dictionaryMatrix_apply]
    · simp [Φ, u, dictionaryMatrix_apply]
    · dsimp only [Φ]
      rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
      change Complex.exp (-((1 : ℕ) : ℂ) * Real.pi * Complex.I * ((2 / 3 : ℝ) : ℂ)) = z
      dsimp only [z]
      congr 1; push_cast; ring
    · simp [Φ, u, dictionaryMatrix_apply]
    · dsimp only [Φ]
      rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
      change Complex.exp (-((2 : ℕ) : ℂ) * Real.pi * Complex.I * ((2 / 3 : ℝ) : ℂ)) = z ^ 2
      dsimp only [z]
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hR_psd : R.PosSemidef := posSemidef_sampleCov Y
  have hstar' : starRingEnd ℂ z = z ^ 2 := hstar
  have hz6 : z ^ 6 = 1 := by linear_combination (z ^ 3 + 1) * hcube
  have hz5 : z ^ 5 = z ^ 2 := by linear_combination z ^ 2 * hcube
  have hz4 : z ^ 4 = z := by linear_combination z * hcube
  have hz2 : z ^ 2 = -1 - z := by linear_combination hsum
  have hR_eq : R = (1 / 9 : ℂ) • (V * Matrix.diagonal ![36, 0, 9] * Vᴴ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [R, sampleCov_def, Y, V, φ₀, φ₁, φ₂, Matrix.vecMulVec_apply, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Nat.cast_ofNat, one_div, Complex.ofReal_inv, Complex.ofReal_ofNat,
        smul_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.cons_val_fin_one, Pi.star_apply, RCLike.star_def, star_add, star_sub,
        star_pow, star_ofNat, star_one, map_one, map_pow, mul_one, one_mul, mul_zero, add_zero,
        Matrix.cons_mul, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.vecMul_vecMul,
        Matrix.diagonal_mul, Matrix.conjTranspose_apply] <;>
      (try rw [hstar']) <;> ring_nf
  have hR01 : R 0 1 ≠ 0 := by
    have h01 : R 0 1 = 4 + z := by
      simp [R, sampleCov_def, Y, φ₀, φ₂, Matrix.vecMulVec_apply, hstar2]
      ring
    rw [h01]
    intro hzero
    have hnorm1 : ‖z‖ = 1 := Matrix.norm_exp_neg_pi_mul_I (2 / 3)
    have hz4' : z = -4 := eq_neg_of_add_eq_zero_right hzero
    rw [hz4', norm_neg, Complex.norm_ofNat] at hnorm1
    norm_num at hnorm1
  have hsbl_decomp : ∀ (γ : Fin 2 → ℝ) (lam : ℝ),
      sblCov Φ γ lam = (1 / 9 : ℂ) •
        (V * Matrix.diagonal ![9 * (γ 0 : ℂ) + 3 * (lam : ℂ),
          9 * (γ 1 : ℂ) + 3 * (lam : ℂ), 3 * (lam : ℂ)] * Vᴴ) := by
    intro γ lam
    rw [sblCov_def, hΦ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [V, φ₀, φ₁, φ₂, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Complex.coe_smul,
        Complex.real_smul, one_div, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.cons_val_fin_one, RCLike.star_def, map_one, map_pow, mul_one,
        one_mul, Matrix.cons_mul, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.vecMul_vecMul,
        Matrix.diagonal_mul, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true, smul_zero, add_zero] <;>
      (try rw [hstar']) <;> ring_nf <;>
      (try rw [hz6]) <;> (try rw [hz5]) <;> (try rw [hz4]) <;>
      (try rw [hcube]) <;> (try rw [hz2]) <;> ring
  have hsbl_det : ∀ (γ : Fin 2 → ℝ) (lam : ℝ),
      (sblCov Φ γ lam).det =
        ((3 * γ 0 + lam) * (3 * γ 1 + lam) * lam : ℝ) := by
    intro γ lam
    let D : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal ![9 * (γ 0 : ℂ) + 3 * (lam : ℂ),
        9 * (γ 1 : ℂ) + 3 * (lam : ℂ), 3 * (lam : ℂ)]
    have hmul_det : (sblCov Φ γ lam).det * 27 =
        27 * (((3 * γ 0 + lam) * (3 * γ 1 + lam) * lam : ℝ) : ℂ) := by
      calc (sblCov Φ γ lam).det * 27
          = Vᴴ.det * (sblCov Φ γ lam).det * V.det := by rw [mul_right_comm, hVdet]; ring
        _ = (Vᴴ * sblCov Φ γ lam * V).det := by simp only [Matrix.det_mul]
        _ = (Vᴴ * ((1 / 9 : ℂ) • (V * D * Vᴴ)) * V).det := by rw [hsbl_decomp]
        _ = ((1 / 9 : ℂ) • ((Vᴴ * V) * D * (Vᴴ * V))).det := by
              congr 1
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((1 / 9 : ℂ) • ((3 : ℂ) • 1 * D * ((3 : ℂ) • 1))).det := by rw [hVhV]
        _ = D.det := by
              congr 1
              ext i j
              fin_cases i <;> fin_cases j <;> simp [D] <;> ring
        _ = 27 * (((3 * γ 0 + lam) * (3 * γ 1 + lam) * lam : ℝ) : ℂ) := by
              simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
              ring
    exact mul_right_cancel₀ (by norm_num : (27 : ℂ) ≠ 0) (by linear_combination hmul_det)
  have hsbl_lam_pos : ∀ (γ : Fin 2 → ℝ) (lam : ℝ),
      (sblCov Φ γ lam).PosDef → 0 < lam := by
    intro γ lam hpd
    have hne : φ₂ ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 0
      simp [φ₂] at h
    have hpos := hpd.re_dotProduct_pos hne
    have hquad : star φ₂ ⬝ᵥ sblCov Φ γ lam *ᵥ φ₂ = 3 * (lam : ℂ) := by
      have hz10 : z ^ 10 = z := by linear_combination (z ^ 7 + z ^ 4 + z) * hcube
      have hz9 : z ^ 9 = 1 := by linear_combination (z ^ 6 + z ^ 3 + 1) * hcube
      have hz8 : z ^ 8 = z ^ 2 := by linear_combination (z ^ 5 + z ^ 2) * hcube
      rw [sblCov_def, hΦ_eq]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Matrix.mulVec, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_mul, Matrix.empty_mul, Equiv.symm_apply_apply,
        Matrix.vecMul_vecMul, Complex.coe_smul, Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.vecMul, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
        Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, one_mul,
        Matrix.cons_val_one, Matrix.smul_apply, Complex.real_smul, Fin.sum_univ_three, map_one,
        mul_one, Matrix.cons_val, map_pow, Matrix.one_apply_eq, ne_eq, zero_ne_one,
        not_false_eq_true, Matrix.one_apply_ne, mul_zero, add_zero, Fin.reduceEq, one_ne_zero,
        φ₂]
      rw [hstar']
      ring_nf
      rw [hz10, hz9, hz8, hz6, hz5, hz4, hcube, hz2]
      ring
    rw [hquad] at hpos
    simp at hpos
    linarith
  have hsbl_tr : ∀ (γ : Fin 2 → ℝ) (lam : ℝ), (∀ g, 0 ≤ γ g) → 0 < lam →
      ((sblCov Φ γ lam)⁻¹ * R).trace =
        ((12 / (3 * γ 0 + lam) + 3 / lam : ℝ) : ℂ) := by
    intro γ lam hγ hlam_pos
    have h0_ne : (3 * (γ 0 : ℂ) + lam) ≠ 0 := by
      have : 0 < 3 * γ 0 + lam := by linarith [hγ 0]
      exact_mod_cast this.ne'
    have h1_ne : (3 * (γ 1 : ℂ) + lam) ≠ 0 := by
      have : 0 < 3 * γ 1 + lam := by linarith [hγ 1]
      exact_mod_cast this.ne'
    have hl_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    let Dinv : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal ![(3 * (γ 0 : ℂ) + lam)⁻¹, (3 * (γ 1 : ℂ) + lam)⁻¹, (lam : ℂ)⁻¹]
    let Cinv : Matrix (Fin 3) (Fin 3) ℂ := (1 / 3 : ℂ) • (V * Dinv * Vᴴ)
    have hCinv : (sblCov Φ γ lam)⁻¹ = Cinv := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hsbl_decomp]
      have hmid : Matrix.diagonal ![9 * (γ 0 : ℂ) + 3 * (lam : ℂ),
          9 * (γ 1 : ℂ) + 3 * (lam : ℂ), 3 * (lam : ℂ)] * ((3 : ℂ) • 1) * Dinv =
          (9 : ℂ) • 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Dinv] <;> field_simp <;> ring
      calc (1 / 9 : ℂ) • (V * Matrix.diagonal ![9 * (γ 0 : ℂ) + 3 * (lam : ℂ),
              9 * (γ 1 : ℂ) + 3 * (lam : ℂ), 3 * (lam : ℂ)] * Vᴴ) *
            ((1 / 3 : ℂ) • (V * Dinv * Vᴴ))
          = (1 / 27 : ℂ) • (V * (Matrix.diagonal ![9 * (γ 0 : ℂ) + 3 * (lam : ℂ),
              9 * (γ 1 : ℂ) + 3 * (lam : ℂ), 3 * (lam : ℂ)] * (Vᴴ * V) * Dinv) * Vᴴ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            ring_nf
        _ = (1 / 27 : ℂ) • (V * ((9 : ℂ) • 1) * Vᴴ) := by
            rw [hVhV, hmid]
        _ = (1 / 3 : ℂ) • (V * Vᴴ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
            ring_nf
        _ = 1 := by
            rw [hVVh, smul_smul]
            norm_num
    rw [hCinv, hR_eq]
    calc ((1 / 3 : ℂ) • (V * Dinv * Vᴴ) *
            ((1 / 9 : ℂ) • (V * Matrix.diagonal ![36, 0, 9] * Vᴴ))).trace
        = (1 / 27 : ℂ) * (V * (Dinv * (Vᴴ * V) * Matrix.diagonal ![36, 0, 9]) * Vᴴ).trace := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul,
            smul_eq_mul, Matrix.mul_assoc]
          ring_nf
      _ = (1 / 27 : ℂ) * ((Vᴴ * V) * (Dinv * (Vᴴ * V) * Matrix.diagonal ![36, 0, 9])).trace := by
          rw [Matrix.trace_mul_comm (V * (Dinv * (Vᴴ * V) * Matrix.diagonal ![36, 0, 9])) Vᴴ]
          simp only [Matrix.mul_assoc]
      _ = (1 / 3 : ℂ) * (Dinv * Matrix.diagonal ![36, 0, 9]).trace := by
          rw [hVhV]
          have htr_eq : ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) *
              (Dinv * ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
                Matrix.diagonal ![36, 0, 9])).trace =
              (9 : ℂ) * (Dinv * Matrix.diagonal ![36, 0, 9]).trace := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
              Matrix.trace_smul, smul_eq_mul]
            ring
          rw [htr_eq]
          ring
      _ = ((12 / (3 * γ 0 + lam) + 3 / lam : ℝ) : ℂ) := by
          simp [Matrix.trace, Dinv, Fin.sum_univ_three]
          ring
  have hsbl_cost_eq : ∀ (γ : Fin 2 → ℝ) (lam : ℝ), (∀ g, 0 ≤ γ g) → 0 < lam →
      sblCost Φ R γ lam =
        Real.log ((3 * γ 0 + lam) * (3 * γ 1 + lam) * lam) +
          (12 / (3 * γ 0 + lam) + 3 / lam) := by
    intro γ lam hγ hlam_pos
    rw [sblCost_def, gaussNegLogLik_def, hsbl_det, hsbl_tr γ lam hγ hlam_pos,
      Complex.ofReal_re, Complex.ofReal_re]
  have hγStar_nn : ∀ g, 0 ≤ γStar g := fun g ↦ by fin_cases g <;> norm_num [γStar]
  have hlamStar_pos : 0 < lamStar := by norm_num [lamStar]
  have hB_pd : (sblCov Φ γStar lamStar).PosDef := posDef_sblCov Φ hγStar_nn hlamStar_pos
  have hstar_cost : sblCost Φ R γStar lamStar = Real.log 27 + 3 := by
    rw [hsbl_cost_eq γStar lamStar hγStar_nn hlamStar_pos]
    norm_num [γStar, lamStar]
  have hmin : IsGlobalMinSBL Φ R γStar lamStar := by
    refine ⟨hγStar_nn, hlamStar_pos.le, hB_pd, fun γ lam hγ _ hpd ↦ ?_⟩
    have hlam_pos : 0 < lam := hsbl_lam_pos γ lam hpd
    rw [hstar_cost, hsbl_cost_eq γ lam hγ hlam_pos]
    have h0_pos : 0 < 3 * γ 0 + lam := by linarith [hγ 0]
    have h1_pos : 0 < 3 * γ 1 + lam := by linarith [hγ 1]
    rw [Real.log_mul (mul_pos h0_pos h1_pos).ne' hlam_pos.ne',
      Real.log_mul h0_pos.ne' h1_pos.ne']
    have hlog1 : Real.log lam ≤ Real.log (3 * γ 1 + lam) :=
      Real.log_le_log hlam_pos (by linarith [hγ 1])
    have hb1 : Real.log 12 + 1 ≤ Real.log (3 * γ 0 + lam) + 12 / (3 * γ 0 + lam) :=
      real_log_add_div_ge (by norm_num) h0_pos
    have hb2 : Real.log (3 / 2) + 1 ≤ Real.log lam + (3 / 2) / lam :=
      real_log_add_div_ge (by norm_num) hlam_pos
    have hdiv_eq : 2 * ((3 / 2 : ℝ) / lam) = 3 / lam := by ring
    have h27 : Real.log 27 = Real.log 12 + 2 * Real.log (3 / 2) := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2) 2,
        ← Real.log_mul (by norm_num) (by positivity)]
      norm_num
    linarith
  have htr_star : Complex.re ((sblCov Φ γStar lamStar)⁻¹ * R).trace = 3 := by
    rw [hsbl_tr γStar lamStar hγStar_nn hlamStar_pos, Complex.ofReal_re]
    norm_num [γStar, lamStar]
  have hcon3 : IsGlobalMinConstrainedSBL Φ R 3 γStar lamStar :=
    (isGlobalMinConstrainedSBL_iff Φ hR_psd hmin hlamStar_pos).mpr htr_star.symm
  have hcon4 : ¬ IsGlobalMinConstrainedSBL Φ R 4 γStar lamStar := by
    rw [isGlobalMinConstrainedSBL_iff Φ hR_psd hmin hlamStar_pos, htr_star]
    norm_num
  let vStar3 : Fin 3 → ℂ := fun _ ↦ (7 / 2 : ℂ)
  have hv_eq : Matrix.toeplitzFromFirstRow 3 vStar3 =
      ((7 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (Matrix.toeplitzSteeringVec 3 1)
        (star (Matrix.toeplitzSteeringVec 3 1)) := by
    ext i j
    by_cases hij : i ≤ j
    · rw [Matrix.toeplitzFromFirstRow_apply_le vStar3 hij]
      simp [vStar3, Matrix.vecMulVec_apply]
    · have hlt : j < i := lt_of_not_ge hij
      rw [Matrix.toeplitzFromFirstRow_apply_lt vStar3 hlt]
      simp [vStar3, Matrix.vecMulVec_apply]
  have hvStar_psd : (Matrix.toeplitzFromFirstRow A.aperture vStar).PosSemidef := by
    change (Matrix.toeplitzFromFirstRow 3 vStar3).PosSemidef
    rw [hv_eq]
    exact Matrix.posSemidef_smul_vecMulVec_toeplitzSteeringVec (by norm_num : (0 : ℝ) ≤ 7 / 2) 1
  have hvStar_notPD : ¬ (Matrix.toeplitzFromFirstRow 3 vStar).PosDef := by
    have hv_sum : Matrix.toeplitzFromFirstRow 3 vStar3 =
        ∑ k : Fin 1, ((![7 / 2] k : ℝ) : ℂ) •
          Matrix.vecMulVec (Matrix.toeplitzSteeringVec 3 (![1] k))
            (star (Matrix.toeplitzSteeringVec 3 (![1] k))) := by
      simpa using hv_eq
    change ¬ (Matrix.toeplitzFromFirstRow 3 vStar3).PosDef
    rw [hv_sum]
    exact Matrix.not_posDef_sum_vecMulVec_toeplitzSteeringVec_of_lt (by norm_num : 1 < 3) _ _
  have hfeas : StructCovFeasible A vStar lamStar :=
    structCovFeasible_of_pos A hvStar_psd hlamStar_pos
  have hstruct_eq : structCovMat A vStar =
      Φ * Matrix.diagonal (fun g ↦ (γStar g : ℂ)) * Φᴴ := by
    have hm : structCovMat (ulaGridArray 3 (by norm_num)) vStar3 =
        Matrix.toeplitzFromFirstRow 3 vStar3 :=
      structCovMat_ulaGridArray (by norm_num) vStar3
    change structCovMat (ulaGridArray 3 (by norm_num)) vStar3 = _
    rw [hm, hv_eq, hΦ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.vecMul_diagonal, Fin.sum_univ_two, γStar]
  have hcost_struct : structCovMLECost A R vStar lamStar = sblCost Φ R γStar lamStar := by
    rw [structCovMLECost_def, sblCost_def, sblCov_def, hstruct_eq]
  have hγ₁_nn : ∀ g, 0 ≤ γ₁ g := fun g ↦ by fin_cases g <;> norm_num [γ₁]
  have hγ₂_nn : ∀ g, 0 ≤ γ₂ g := fun g ↦ by fin_cases g <;> norm_num [γ₂]
  have hγ_ne : γ₁ ≠ γ₂ := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [γ₁, γ₂] at h0
  have hKR : (Matrix.khatriRao Φ₆ (Φ₆.map star) *ᵥ fun g ↦ (γ₁ g : ℂ)) =
      (Matrix.khatriRao Φ₆ (Φ₆.map star) *ᵥ fun g ↦ (γ₂ g : ℂ)) := by
    generalize hw_eq : Complex.exp (-(1 / 3 : ℝ) * Real.pi * Complex.I) = w
    have hw3 : w ^ 3 = -1 := by
      rw [← hw_eq, ← Complex.exp_nat_mul]
      have h : ((3 : ℕ) : ℂ) * (-(1 / 3 : ℝ) * Real.pi * Complex.I) =
          -(Real.pi * Complex.I) := by
        push_cast; ring
      rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have hw_ne : w ≠ -1 := by
      have h13 : (1 / 3 : ℝ) ∈ Set.Ico (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hm1 : (-1 : ℝ) ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      intro heq
      have hneg1 : Complex.exp (-((-1 : ℝ) : ℂ) * Real.pi * Complex.I) = -1 := by
        rw [show -((-1 : ℝ) : ℂ) * Real.pi * Complex.I = Real.pi * Complex.I by push_cast; ring,
          Complex.exp_pi_mul_I]
      have hinj := Matrix.injOn_exp_neg_pi_mul_I h13 hm1
        (by simpa [← hw_eq, hneg1] using heq)
      norm_num at hinj
    have hw_sum : 1 - w + w ^ 2 = 0 := by
      have hfac : (w + 1) * (1 - w + w ^ 2) = w ^ 3 + 1 := by ring
      rw [hw3, neg_add_cancel] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left fun h ↦ hw_ne (eq_neg_of_add_eq_zero_left h)
    have hw_star : star w = -w ^ 2 := by
      have hnorm : ‖w‖ = 1 := by rw [← hw_eq]; exact Matrix.norm_exp_neg_pi_mul_I (1 / 3)
      have hww : w * star w = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
        norm_num
      calc star w = -(w * w ^ 2) * star w := by
            rw [show w * w ^ 2 = w ^ 3 by ring, hw3]; ring
        _ = -w ^ 2 * (w * star w) := by ring
        _ = -w ^ 2 := by rw [hww, mul_one]
    have hw_star2 : star (w ^ 2) = -w := by
      rw [star_pow, hw_star]
      calc (-w ^ 2) ^ 2 = w ^ 3 * w := by ring
        _ = -w := by rw [hw3]; ring
    have hexp_eval : (∀ m : Fin 3, Φ₆ m 0 = φ₀ m) ∧
        (∀ m : Fin 3, Φ₆ m 1 = φ₁ m) ∧
        (∀ m : Fin 3, Φ₆ m 2 = φ₂ m) ∧
        (∀ m : Fin 3, Φ₆ m 3 = ![1, w, w ^ 2] m) ∧
        (∀ m : Fin 3, Φ₆ m 4 = ![1, -w ^ 2, -w] m) ∧
        (∀ m : Fin 3, Φ₆ m 5 = ![1, -1, 1] m) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m; fin_cases m <;> simp [Φ₆, u₆, φ₀, dictionaryMatrix_apply, steeringVec_apply]
      · intro m
        fin_cases m
        · simp [Φ₆, u₆, φ₁, dictionaryMatrix_apply]
        · dsimp only [Φ₆]
          rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
          change Complex.exp (-((1 : ℕ) : ℂ) * Real.pi * Complex.I * ((2 / 3 : ℝ) : ℂ)) = z
          dsimp only [z]
          congr 1; push_cast; ring
        · dsimp only [Φ₆]
          rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
          change Complex.exp (-((2 : ℕ) : ℂ) * Real.pi * Complex.I * ((2 / 3 : ℝ) : ℂ)) = z ^ 2
          dsimp only [z]
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      · intro m
        fin_cases m
        · simp [Φ₆, u₆, φ₂, dictionaryMatrix_apply]
        · dsimp only [Φ₆]
          rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
          change Complex.exp (-((1 : ℕ) : ℂ) * Real.pi * Complex.I * ((-2 / 3 : ℝ) : ℂ)) =
            z ^ 2
          have h1 : Complex.exp (-((1 : ℕ) : ℂ) * Real.pi * Complex.I * ((-2 / 3 : ℝ) : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I +
                ((2 : ℕ) : ℂ) * (-(2 / 3 : ℝ) * Real.pi * Complex.I)) := by
            congr 1; push_cast; ring
          rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_nat_mul]; dsimp only [z]
          ring
        · dsimp only [Φ₆]
          rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
          change Complex.exp (-((2 : ℕ) : ℂ) * Real.pi * Complex.I * ((-2 / 3 : ℝ) : ℂ)) = z
          have h2 : Complex.exp (-((2 : ℕ) : ℂ) * Real.pi * Complex.I * ((-2 / 3 : ℝ) : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I + -(2 / 3 : ℝ) * Real.pi * Complex.I) := by
            congr 1; push_cast; ring
          rw [h2, Complex.exp_add, Complex.exp_two_pi_mul_I]; dsimp only [z]; ring
      · intro m
        fin_cases m
        · simp [Φ₆, u₆, dictionaryMatrix_apply]
        · dsimp only [Φ₆]
          rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
          change Complex.exp (-((1 : ℕ) : ℂ) * Real.pi * Complex.I * ((1 / 3 : ℝ) : ℂ)) = w
          rw [← hw_eq]; congr 1; push_cast; ring
        · dsimp only [Φ₆]
          rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
          change Complex.exp (-((2 : ℕ) : ℂ) * Real.pi * Complex.I * ((1 / 3 : ℝ) : ℂ)) = w ^ 2
          rw [← hw_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      · intro m
        fin_cases m
        · simp [Φ₆, u₆, dictionaryMatrix_apply]
        · dsimp only [Φ₆]
          rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
          change Complex.exp (-((1 : ℕ) : ℂ) * Real.pi * Complex.I * ((-1 / 3 : ℝ) : ℂ)) =
            -w ^ 2
          have h1 : Complex.exp (-((1 : ℕ) : ℂ) * Real.pi * Complex.I * ((-1 / 3 : ℝ) : ℂ)) =
              Complex.exp (Real.pi * Complex.I +
                ((2 : ℕ) : ℂ) * (-(1 / 3 : ℝ) * Real.pi * Complex.I)) := by
            congr 1; push_cast; ring
          rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, hw_eq]; ring
        · dsimp only [Φ₆]
          rw [dictionaryMatrix_apply, steeringVec_apply, ulaPositions_apply]
          change Complex.exp (-((2 : ℕ) : ℂ) * Real.pi * Complex.I * ((-1 / 3 : ℝ) : ℂ)) = -w
          have h2 : Complex.exp (-((2 : ℕ) : ℂ) * Real.pi * Complex.I * ((-1 / 3 : ℝ) : ℂ)) =
              Complex.exp (Real.pi * Complex.I + -(1 / 3 : ℝ) * Real.pi * Complex.I) := by
            congr 1; push_cast; ring
          rw [h2, Complex.exp_add, Complex.exp_pi_mul_I, hw_eq]; ring
      · intro m; fin_cases m <;> simp [Φ₆, u₆, dictionaryMatrix_apply, steeringVec_apply]
    have hLHS : ∀ i j : Fin 3,
        (Matrix.khatriRao Φ₆ (Φ₆.map star) *ᵥ fun g ↦ (γ₁ g : ℂ)) (i, j) =
          if i = j then 3 else 0 := by
      intro i j
      simp only [Matrix.mulVec, dotProduct, Matrix.khatriRao_apply, Matrix.map_apply,
        Fin.sum_univ_six, γ₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      fin_cases i <;> fin_cases j <;>
        simp [hexp_eval.1, hexp_eval.2.1, hexp_eval.2.2.1, φ₀, φ₁, φ₂, hstar, hstar2]
      · norm_num
      · linear_combination hsum
      · linear_combination hsum
      · linear_combination hsum
      · ring_nf; linear_combination 2 * hcube
      · linear_combination hsum + z * hcube
      · linear_combination hsum
      · linear_combination hsum + z * hcube
      · ring_nf; linear_combination 2 * hcube
    have hRHS : ∀ i j : Fin 3,
        (Matrix.khatriRao Φ₆ (Φ₆.map star) *ᵥ fun g ↦ (γ₂ g : ℂ)) (i, j) =
          if i = j then 3 else 0 := by
      intro i j
      simp only [Matrix.mulVec, dotProduct, Matrix.khatriRao_apply, Matrix.map_apply,
        Fin.sum_univ_six, γ₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      fin_cases i <;> fin_cases j <;>
        simp [hexp_eval.2.2.2.1, hexp_eval.2.2.2.2.1, hexp_eval.2.2.2.2.2,
          hw_star, hw_star2]
      · norm_num
      · linear_combination -hw_sum
      · linear_combination hw_sum
      · linear_combination -hw_sum
      · ring_nf; linear_combination -2 * hw3
      · linear_combination -hw_sum - w * hw3
      · linear_combination hw_sum
      · linear_combination -hw_sum - w * hw3
      · ring_nf; linear_combination -2 * hw3
    ext ⟨i, j⟩
    rw [hLHS i j, hRHS i j]
  have hKR_cost : sblCost Φ₆ R γ₁ lamStar = sblCost Φ₆ R γ₂ lamStar :=
    sblCost_eq_of_khatriRao_mulVec_eq Φ₆ R lamStar hKR
  have hRx_psd : Rx.PosSemidef := by
    have hvec : Rx = Matrix.vecMulVec ![1, 1] (star ![1, 1]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Rx, Matrix.vecMulVec_apply]
    rw [hvec]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hRcorr_pd : Rcorr.PosDef :=
    posDef_correlatedSourceCov (ulaPositions 3) θc hRx_psd zero_lt_one
  have hdict_eq : parametricDict (ulaPositions 3) θc = Φ := by
    rw [parametricDict_def]
    congr 1
    ext k
    fin_cases k
    · simp [θc, u]
    · simp [θc, u, Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)]
  have hRcorr_not_toep : ¬ Rcorr.IsToeplitz := by
    intro htoep
    have heq01_12 := htoep 0 1 1 2 (by simp)
    have h01 : Rcorr 0 1 = 2 + 2 * z ^ 2 := by
      simp [Rcorr, correlatedSourceCov_def, hdict_eq, hΦ_eq, Rx,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, hstar']
      ring
    have h12 : Rcorr 1 2 = z := by
      simp [Rcorr, correlatedSourceCov_def, hdict_eq, hΦ_eq, Rx,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, hstar']
      ring_nf
      linear_combination (z + z ^ 2) * hcube + hsum
    rw [h01, h12] at heq01_12
    have h3z : 3 * z = 0 := by linear_combination -heq01_12 + 2 * hsum
    have hz0 : z = 0 := (mul_eq_zero.mp h3z).resolve_left (by norm_num)
    have hnorm1 : ‖z‖ = 1 := Matrix.norm_exp_neg_pi_mul_I (2 / 3)
    rw [hz0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  have hToep_pd : (Matrix.toeplitzFromFirstRow 3 vStar + (lamStar : ℂ) • 1).PosDef := by
    have hm := structCovMat_ulaGridArray (by norm_num : 0 < 3) vStar3
    have hpd := ((structCovFeasible_def A vStar lamStar).mp hfeas).2.2
    change (structCovMat (ulaGridArray 3 (by norm_num)) vStar3 + (lamStar : ℂ) • 1).PosDef at hpd
    rw [hm] at hpd
    exact hpd
  have hKL_nn : 0 ≤
      gaussianKLDivergence Rcorr (Matrix.toeplitzFromFirstRow 3 vStar + (lamStar : ℂ) • 1) :=
    gaussianKLDivergence_nonneg hRcorr_pd hToep_pd
  exact ⟨hR_psd, hR01, hmin, hcon3, hcon4, hfeas, hcost_struct, hvStar_notPD,
    hγ₁_nn, hγ₂_nn, hγ_ne, hKR, hKR_cost, hRcorr_pd, hRcorr_not_toep, hKL_nn⟩

end NonVacuityWitness

end Papers.arxiv_2210_03266
