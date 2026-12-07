module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Wan, "LoRA-RC: Reservoir Computing
   with Low-Rank Adaptation", arXiv:2609.12327 (v1), https://arxiv.org/abs/2609.12327. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12327.Defs
public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Analysis.Matrix.CompactSVD

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Frobenius Metric Projections onto Spectral-Norm Balls and Singular-Value Clipping

Well-posedness and uniqueness of the Frobenius-distance projection onto closed spectral-norm balls
(and in particular the admissible core set `ℳ`), together with the closed-form singular-value
clipping characterization for Wenbin Wan, *LoRA-RC: Reservoir Computing with Low-Rank Adaptation*
(`arXiv:2609.12327v1`).

## Main declarations

- **Geometry of spectral-norm balls**:
  `nonempty_spectralBall`, `convex_spectralBall`, `isClosed_spectralBall`,
  `isBounded_spectralBall`, `isChebyshev_spectralBall`, `nonempty_admissibleSet`,
  `convex_admissibleSet`, `isClosed_admissibleSet`, `isBounded_admissibleSet`, and
  `isChebyshev_admissibleSet`.
- **Frobenius-distance projections**:
  `spectralBallProj`, `spectralBallProj_mem`, `spectralBallProj_eq_self_of_mem`,
  `eq_spectralBallProj_iff_forall_frobeniusNorm_sub_le`, `admissibleProj`,
  `admissibleProj_mem`, `admissibleProj_eq_self_of_mem`, `readoutProj`, and `readoutProj_mem`.
- **Singular-value clipping closed form (Section 3.2)**:
  `svdClipDiagonal`, `svdClipMatrix`, `admissibleProj_eq_svdClipMatrix`, and
  `admissibleProj_eq_fullSVD_clip`.

## Source correspondence

Corresponds to `z_main.tex` (`arXiv:2609.12327v1`), Section 3.2:
- Remark 2: `nonempty_admissibleSet`, `convex_admissibleSet`,
  `isClosed_admissibleSet`, `isBounded_admissibleSet`, `isChebyshev_admissibleSet`, and
  `admissibleProj`.
- Readout projection: `readoutProj` and `readoutProj_mem`.
- Singular-value clipping formula (Section 3.2, lines 343–350): `svdClipDiagonal`,
  `svdClipMatrix`, `admissibleProj_eq_svdClipMatrix`, and `admissibleProj_eq_fullSVD_clip`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_12327

open scoped Matrix

/-! ### 1. Closedness, Convexity, Boundedness, and Chebyshev Property of Spectral Balls -/

section SpectralBallGeometry

/-- The closed spectral-norm ball `spectralBall m n R` is nonempty whenever `0 ≤ R`. -/
theorem nonempty_spectralBall (m n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (spectralBall m n R).Nonempty :=
  ⟨0, by simp [hR]⟩

/-- The closed spectral-norm ball `spectralBall m n R` is convex over `ℝ`. -/
theorem convex_spectralBall (m n : ℕ) (R : ℝ) :
    Convex ℝ (spectralBall m n R) := by
  intro A hA B hB a b ha hb hab
  rw [mem_spectralBall_iff] at hA hB ⊢
  calc spectralNorm (a • A + b • B)
      ≤ spectralNorm (a • A) + spectralNorm (b • B) := spectralNorm_add_le _ _
    _ = |a| * spectralNorm A + |b| * spectralNorm B := by
        rw [spectralNorm_smul, spectralNorm_smul]
    _ = a * spectralNorm A + b * spectralNorm B := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := by
        gcongr
    _ = R := by linear_combination R * hab

/-- Continuity of `spectralNorm` on `Matrix (Fin m) (Fin n) ℝ` equipped with the Frobenius
topology. -/
theorem continuous_spectralNorm (m n : ℕ) :
    @Continuous (Matrix (Fin m) (Fin n) ℝ) ℝ
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace _
      spectralNorm := by
  open scoped Matrix.Norms.Frobenius in
  let toCLM : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
  have hcont : Continuous toCLM := LinearMap.continuous_of_finiteDimensional toCLM
  have heq : spectralNorm = fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖toCLM A‖ := by
    ext A
    exact Matrix.l2_opNorm_def A
  rw [heq]
  exact continuous_norm.comp hcont

/-- The closed spectral-norm ball `spectralBall m n R` is closed in the Frobenius topology. -/
theorem isClosed_spectralBall (m n : ℕ) (R : ℝ) :
    @IsClosed (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (spectralBall m n R) := by
  open scoped Matrix.Norms.Frobenius in
  exact isClosed_le (continuous_spectralNorm m n) continuous_const

/-- The closed spectral-norm ball `spectralBall m n R` is bounded in the Frobenius metric. -/
theorem isBounded_spectralBall (m n : ℕ) (R : ℝ) :
    @Bornology.IsBounded (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toBornology
      (spectralBall m n R) := by
  open scoped Matrix.Norms.Frobenius in
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin m) (Fin n) ℝ)]
  refine ⟨Real.sqrt (n : ℝ) * R, fun A hA ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A
  rw [Fintype.card_fin] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _))

/-- Every nonempty closed spectral-norm ball `spectralBall m n R` (`0 ≤ R`) is a Chebyshev set
in `Matrix (Fin m) (Fin n) ℝ` equipped with the Frobenius inner product and norm: every matrix
admits a unique Frobenius-closest element in `spectralBall m n R`. -/
theorem isChebyshev_spectralBall (m n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    @NormedSpace.IsChebyshev (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace
      (spectralBall m n R) := by
  open scoped Matrix.Norms.Frobenius in
  let _ : InnerProductSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusInnerProductSpace
  rw [NormedSpace.isChebyshev_iff_isProximinal_of_convex (convex_spectralBall m n R)]
  exact (isClosed_spectralBall m n R).isProximinal (nonempty_spectralBall m n hR)

/-- **Remark 2**: when `0 < κ₀ < κ < 1`, the admissible set
`admissibleSet r κ₀ κ` is nonempty, closed, bounded, convex, and Chebyshev in `ℝ^{r × r}` under
the Frobenius norm. -/
theorem nonempty_admissibleSet (r : ℕ) {κ₀ κ : ℝ} (hκ : κ₀ < κ) :
    (admissibleSet r κ₀ κ).Nonempty :=
  nonempty_spectralBall r r (coreRadius_pos hκ).le

/-- Convexity of `admissibleSet r κ₀ κ`. -/
theorem convex_admissibleSet (r : ℕ) (κ₀ κ : ℝ) :
    Convex ℝ (admissibleSet r κ₀ κ) :=
  convex_spectralBall r r (coreRadius κ₀ κ)

/-- Closedness of `admissibleSet r κ₀ κ` in the Frobenius topology. -/
theorem isClosed_admissibleSet (r : ℕ) (κ₀ κ : ℝ) :
    @IsClosed (Matrix (Fin r) (Fin r) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (admissibleSet r κ₀ κ) :=
  isClosed_spectralBall r r (coreRadius κ₀ κ)

/-- Boundedness of `admissibleSet r κ₀ κ` in the Frobenius metric. -/
theorem isBounded_admissibleSet (r : ℕ) (κ₀ κ : ℝ) :
    @Bornology.IsBounded (Matrix (Fin r) (Fin r) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toBornology
      (admissibleSet r κ₀ κ) :=
  isBounded_spectralBall r r (coreRadius κ₀ κ)

/-- Unique best-approximation (Chebyshev) property of `admissibleSet r κ₀ κ` under the Frobenius
distance. -/
theorem isChebyshev_admissibleSet (r : ℕ) {κ₀ κ : ℝ} (hκ : κ₀ < κ) :
    @NormedSpace.IsChebyshev (Matrix (Fin r) (Fin r) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace
      (admissibleSet r κ₀ κ) :=
  isChebyshev_spectralBall r r (coreRadius_pos hκ).le

end SpectralBallGeometry

/-! ### 2. Frobenius-Distance Projection Operators -/

section ProjectionOperators

/-- The unique Frobenius-distance projection `Proj_R(A)` onto `spectralBall m n R` for `0 ≤ R`. -/
noncomputable def spectralBallProj {m n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := by
  open scoped Matrix.Norms.Frobenius in
  exact NormedSpace.chebyshevProj (isChebyshev_spectralBall m n hR) A

/-- Definitional expansion of `spectralBallProj`. -/
theorem spectralBallProj_def {m n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralBallProj hR A =
      @NormedSpace.chebyshevProj (Matrix (Fin m) (Fin n) ℝ)
        Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace
        (spectralBall m n R) (isChebyshev_spectralBall m n hR) A :=
  rfl

/-- `spectralBallProj hR A` always belongs to `spectralBall m n R`. -/
theorem spectralBallProj_mem {m n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralBallProj hR A ∈ spectralBall m n R := by
  open scoped Matrix.Norms.Frobenius in
  exact NormedSpace.chebyshevProj_mem (isChebyshev_spectralBall m n hR) A

/-- `spectralBallProj hR` fixes every matrix already inside `spectralBall m n R`. -/
theorem spectralBallProj_eq_self_of_mem {m n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ spectralBall m n R) :
    spectralBallProj hR A = A := by
  open scoped Matrix.Norms.Frobenius in
  exact NormedSpace.chebyshevProj_eq_self_of_mem (isChebyshev_spectralBall m n hR) hA

/-- Variational optimality characterization of `spectralBallProj hR A`: a matrix `B` equals
`spectralBallProj hR A` iff `B ∈ spectralBall m n R` and `‖A - B‖_F ≤ ‖A - Z‖_F` for all
`Z ∈ spectralBall m n R`. -/
theorem eq_spectralBallProj_iff_forall_frobeniusNorm_sub_le {m n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {A B : Matrix (Fin m) (Fin n) ℝ} :
    B = spectralBallProj hR A ↔
      B ∈ spectralBall m n R ∧
        ∀ Z ∈ spectralBall m n R, frobeniusNorm (A - B) ≤ frobeniusNorm (A - Z) := by
  open scoped Matrix.Norms.Frobenius in
  exact NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le (isChebyshev_spectralBall m n hR)

/-- The Frobenius-distance projection `Proj_ℳ(M)` onto the admissible core set
`admissibleSet r κ₀ κ`. -/
noncomputable def admissibleProj (r : ℕ) {κ₀ κ : ℝ} (hκ : κ₀ < κ)
    (M : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  spectralBallProj (coreRadius_pos hκ).le M

/-- Definitional expansion of `admissibleProj`. -/
theorem admissibleProj_def (r : ℕ) {κ₀ κ : ℝ} (hκ : κ₀ < κ)
    (M : Matrix (Fin r) (Fin r) ℝ) :
    admissibleProj r hκ M = spectralBallProj (coreRadius_pos hκ).le M :=
  rfl

/-- `admissibleProj r hκ M` always belongs to `admissibleSet r κ₀ κ`. -/
theorem admissibleProj_mem (r : ℕ) {κ₀ κ : ℝ} (hκ : κ₀ < κ)
    (M : Matrix (Fin r) (Fin r) ℝ) :
    admissibleProj r hκ M ∈ admissibleSet r κ₀ κ :=
  spectralBallProj_mem (coreRadius_pos hκ).le M

/-- `admissibleProj r hκ` fixes every admissible core `M ∈ admissibleSet r κ₀ κ`. -/
theorem admissibleProj_eq_self_of_mem (r : ℕ) {κ₀ κ : ℝ} (hκ : κ₀ < κ)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M ∈ admissibleSet r κ₀ κ) :
    admissibleProj r hκ M = M :=
  spectralBallProj_eq_self_of_mem (coreRadius_pos hκ).le hM

/-- The Frobenius-distance projection `Proj_{\bar{R}}(W)` onto the readout spectral-norm ball
`spectralBall q n Rbar`. -/
noncomputable def readoutProj (q n : ℕ) {Rbar : ℝ} (hR : 0 < Rbar)
    (W : Matrix (Fin q) (Fin n) ℝ) : Matrix (Fin q) (Fin n) ℝ :=
  spectralBallProj hR.le W

/-- Definitional expansion of `readoutProj`. -/
theorem readoutProj_def (q n : ℕ) {Rbar : ℝ} (hR : 0 < Rbar)
    (W : Matrix (Fin q) (Fin n) ℝ) :
    readoutProj q n hR W = spectralBallProj hR.le W :=
  rfl

/-- `readoutProj q n hR W` always belongs to `spectralBall q n Rbar`. -/
theorem readoutProj_mem (q n : ℕ) {Rbar : ℝ} (hR : 0 < Rbar)
    (W : Matrix (Fin q) (Fin n) ℝ) :
    readoutProj q n hR W ∈ spectralBall q n Rbar :=
  spectralBallProj_mem hR.le W

end ProjectionOperators

/-! ### 3. Closed-Form Projection via Singular-Value Clipping -/

section SingularValueClipping

/-- Capped singular values `Σ̄_{ii} = min { Σ_{ii}, ρ_M }` (Section 3.2). -/
def svdClipDiagonal {r : ℕ} (s : Fin r → ℝ) (ρM : ℝ) : Fin r → ℝ :=
  fun i ↦ min (s i) ρM

/-- Definitional expansion of `svdClipDiagonal`. -/
theorem svdClipDiagonal_def {r : ℕ} (s : Fin r → ℝ) (ρM : ℝ) :
    svdClipDiagonal s ρM = fun i ↦ min (s i) ρM :=
  rfl

/-- Coordinate evaluation of `svdClipDiagonal`. -/
@[simp]
theorem svdClipDiagonal_apply {r : ℕ} (s : Fin r → ℝ) (ρM : ℝ) (i : Fin r) :
    svdClipDiagonal s ρM i = min (s i) ρM :=
  rfl

/-- Matrix obtained by capping singular values at `ρM`: `P diag(min(s_i, ρM)) Qᵀ`. -/
def svdClipMatrix {r : ℕ} (P Q : Matrix (Fin r) (Fin r) ℝ) (s : Fin r → ℝ) (ρM : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  P * Matrix.diagonal (svdClipDiagonal s ρM) * Qᵀ

/-- Definitional expansion of `svdClipMatrix`. -/
theorem svdClipMatrix_def {r : ℕ} (P Q : Matrix (Fin r) (Fin r) ℝ) (s : Fin r → ℝ) (ρM : ℝ) :
    svdClipMatrix P Q s ρM = P * Matrix.diagonal (svdClipDiagonal s ρM) * Qᵀ :=
  rfl

private def orthogonalToUnitary {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin r) ℝ) : Matrix.unitaryGroup (Fin r) ℝ :=
  ⟨P, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hP⟩

private theorem transpose_mem_orthogonalGroup {r : ℕ} {P : Matrix (Fin r) (Fin r) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    Pᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hP ⊢
  simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp
    ((Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mpr hP)

private theorem frobeniusNorm_orthogonal_conj {r : ℕ}
    {P Q : Matrix (Fin r) (Fin r) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    frobeniusNorm (P * A * Qᵀ) = frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  have h1 := Matrix.frobenius_norm_unitary_mul (orthogonalToUnitary P hP) (A * Qᵀ)
  have h2 := Matrix.frobenius_norm_mul_unitary A
    (orthogonalToUnitary Qᵀ (transpose_mem_orthogonalGroup hQ))
  calc frobeniusNorm (P * A * Qᵀ)
      = frobeniusNorm (((orthogonalToUnitary P hP : Matrix.unitaryGroup (Fin r) ℝ) :
          Matrix (Fin r) (Fin r) ℝ) * (A * Qᵀ)) := by
          simp [orthogonalToUnitary, Matrix.mul_assoc]
    _ = frobeniusNorm (A * Qᵀ) := h1
    _ = frobeniusNorm A := h2

private theorem spectralNorm_orthogonal_conj {r : ℕ}
    {P Q : Matrix (Fin r) (Fin r) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    spectralNorm (P * A * Qᵀ) = spectralNorm A := by
  have hP' : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hP
  have hQ' : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ
  exact spectralNorm_mul_transpose_of_orthonormal hP' hQ' A

private theorem scalar_clip_sq_le {s ρ z : ℝ} (hz : |z| ≤ ρ) :
    (s - min s ρ) ^ 2 ≤ (s - z) ^ 2 := by
  have hz_upper : z ≤ ρ := le_trans (le_abs_self z) hz
  by_cases hle : s ≤ ρ
  · rw [min_eq_left hle, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _
  · push Not at hle
    rw [min_eq_right hle.le]
    have h1 : 0 ≤ s - ρ := by linarith
    have h2 : s - ρ ≤ s - z := by linarith
    nlinarith

/-- **Closed-form singular-value clipping projection (Section 3.2, lines 343–350)**:
if `Mtilde = P * diagonal s * Qᵀ` is a real orthogonal singular value decomposition with
`P, Q ∈ orthogonalGroup (Fin r) ℝ` and `0 ≤ s i`, then the Frobenius-distance projection
`admissibleProj r hκ Mtilde` onto `ℳ = {M : ‖M‖ ≤ ρ_M}` equals
`P * diagonal (min(s_i, ρ_M)) * Qᵀ`. -/
theorem admissibleProj_eq_svdClipMatrix {r : ℕ} {κ₀ κ : ℝ} (hκ : κ₀ < κ)
    {Mtilde P Q : Matrix (Fin r) (Fin r) ℝ} {s : Fin r → ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hs : ∀ i : Fin r, 0 ≤ s i)
    (hSVD : Mtilde = P * Matrix.diagonal s * Qᵀ) :
    admissibleProj r hκ Mtilde = svdClipMatrix P Q s (coreRadius κ₀ κ) := by
  symm
  rw [admissibleProj_def, eq_spectralBallProj_iff_forall_frobeniusNorm_sub_le]
  set ρM : ℝ := coreRadius κ₀ κ
  have hρM : 0 ≤ ρM := (coreRadius_pos hκ).le
  refine ⟨?_, ?_⟩
  · rw [mem_spectralBall_iff, svdClipMatrix_def, spectralNorm_orthogonal_conj hP hQ]
    open scoped Matrix.Norms.L2Operator in
    have hdiag : spectralNorm (Matrix.diagonal (svdClipDiagonal s ρM)) =
        ‖svdClipDiagonal s ρM‖ := Matrix.l2_opNorm_diagonal _
    rw [hdiag, pi_norm_le_iff_of_nonneg hρM]
    intro i
    rw [svdClipDiagonal_apply, Real.norm_eq_abs, abs_of_nonneg (le_min (hs i) hρM)]
    exact min_le_right _ _
  · intro Z hZ
    rw [mem_spectralBall_iff] at hZ
    have hPinv : Pᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ := transpose_mem_orthogonalGroup hP
    have hQinv : Qᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ := transpose_mem_orthogonalGroup hQ
    let Zhat : Matrix (Fin r) (Fin r) ℝ := Pᵀ * Z * Q
    have hZhat_eq : Z = P * Zhat * Qᵀ := by
      have hPP : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hP
      have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
      calc Z = (P * Pᵀ) * Z * (Q * Qᵀ) := by rw [hPP, hQQ, Matrix.one_mul, Matrix.mul_one]
        _ = P * (Pᵀ * Z * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    have hZhat_norm : spectralNorm Zhat ≤ ρM := by
      have hconj : spectralNorm (Pᵀ * Z * Qᵀᵀ) = spectralNorm Z :=
        spectralNorm_orthogonal_conj hPinv hQinv Z
      simpa only [Zhat, Matrix.transpose_transpose] using hconj.trans_le hZ
    have hdiff_clip : Mtilde - svdClipMatrix P Q s ρM =
        P * (Matrix.diagonal s - Matrix.diagonal (svdClipDiagonal s ρM)) * Qᵀ := by
      rw [hSVD, svdClipMatrix_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hdiff_Z : Mtilde - Z = P * (Matrix.diagonal s - Zhat) * Qᵀ := by
      rw [hSVD, hZhat_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hsq : frobeniusNorm (Mtilde - svdClipMatrix P Q s ρM) ^ 2 ≤
        frobeniusNorm (Mtilde - Z) ^ 2 := by
      rw [hdiff_clip, hdiff_Z, frobeniusNorm_orthogonal_conj hP hQ,
        frobeniusNorm_orthogonal_conj hP hQ, frobeniusNorm_sq_eq_sum_sq,
        frobeniusNorm_sq_eq_sum_sq]
      calc ∑ i : Fin r, ∑ j : Fin r,
              (Matrix.diagonal s - Matrix.diagonal (svdClipDiagonal s ρM)) i j ^ 2
          = ∑ i : Fin r, (s i - min (s i) ρM) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · simp [svdClipDiagonal_apply]
              · intro j _ hji
                simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
              · intro hi
                exact absurd (Finset.mem_univ i) hi
        _ ≤ ∑ i : Fin r, (s i - Zhat i i) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hZii : |Zhat i i| ≤ ρM := by
                open scoped Matrix.Norms.L2Operator in
                exact (Matrix.norm_apply_le_l2_opNorm Zhat i i).trans hZhat_norm
              exact scalar_clip_sq_le hZii
        _ ≤ ∑ i : Fin r, ∑ j : Fin r, (Matrix.diagonal s - Zhat) i j ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hle_single := Finset.single_le_sum
                (f := fun j : Fin r ↦ (Matrix.diagonal s - Zhat) i j ^ 2)
                (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
              simpa [Matrix.diagonal_apply_eq] using hle_single
    nlinarith [frobeniusNorm_nonneg (Mtilde - svdClipMatrix P Q s ρM),
      frobeniusNorm_nonneg (Mtilde - Z)]

/-- Full-SVD specialization of `admissibleProj_eq_svdClipMatrix` for any `D : Matrix.FullSVD r r`
satisfying `D.IsFullSVD Mtilde` (and in particular for `Matrix.canonicalFullSVD Mtilde`). -/
theorem admissibleProj_eq_fullSVD_clip {r : ℕ} {κ₀ κ : ℝ} (hκ : κ₀ < κ)
    {Mtilde : Matrix (Fin r) (Fin r) ℝ} {D : Matrix.FullSVD r r}
    (hD : D.IsFullSVD Mtilde) :
    admissibleProj r hκ Mtilde =
      svdClipMatrix D.U D.V (D.s ∘ Fin.cast (Nat.min_self r).symm) (coreRadius κ₀ κ) := by
  rcases hD with ⟨hU, hV, hs, -, hEq⟩
  let s' : Fin r → ℝ := D.s ∘ Fin.cast (Nat.min_self r).symm
  have hsigma : D.sigmaMatrix = Matrix.diagonal s' := by
    ext i j
    simp only [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply, s', Function.comp_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceDIte, ↓reduceIte]
      congr 1
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h
      simp [h, hne]
  have hSVD : Mtilde = D.U * Matrix.diagonal s' * D.Vᵀ := by
    rw [hEq, Matrix.FullSVD.eval_def, hsigma]
  exact admissibleProj_eq_svdClipMatrix hκ hU hV (fun i ↦ hs _) hSVD

end SingularValueClipping

end Papers.arxiv_2609_12327
