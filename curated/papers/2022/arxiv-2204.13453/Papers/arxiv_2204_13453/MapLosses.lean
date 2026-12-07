module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Donati, Etienne Corman, Maks
   Ovsjanikov, "Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape
   Matching", arXiv:2204.13453 (v1), https://arxiv.org/abs/2204.13453. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13453.FunctionalMaps
import Mathlib.Tactic.FinCases

/-!
# Functional Map Losses, Gauge Invariance, and Anti-Holomorphic Cancellation

This module formalizes the unsupervised orthogonality and Laplacian commutativity losses on
functional maps and complex functional maps, their regularized estimation objectives, orthogonal and
unitary gauge invariance of the estimated maps and losses, and the anti-holomorphic cancellation
phenomenon under orientation-reversing tangent-frame alignments from Donati, Corman, and Ovsjanikov
(*Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape Matching*,
`arXiv:2204.13453v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13453.orthoLoss`, `Papers.arxiv_2204_13453.orthoLoss_def`,
  `Papers.arxiv_2204_13453.orthoLoss_nonneg`, `Papers.arxiv_2204_13453.orthoLoss_eq_zero_iff`,
  `Papers.arxiv_2204_13453.orthoLoss_correspondenceMatrix_bijective`: orthogonality loss for
  real functional maps and vanishing on all bijective point correspondences.
* `Papers.arxiv_2204_13453.isoLoss`, `Papers.arxiv_2204_13453.isoLoss_def`,
  `Papers.arxiv_2204_13453.isoLoss_nonneg`, `Papers.arxiv_2204_13453.isoLoss_eq_zero_iff`:
  Laplace–Beltrami commutativity loss.
* `Papers.arxiv_2204_13453.qOrthoLoss`, `Papers.arxiv_2204_13453.qOrthoLoss_def`,
  `Papers.arxiv_2204_13453.qOrthoLoss_nonneg`, `Papers.arxiv_2204_13453.qOrthoLoss_eq_zero_iff`,
  `Papers.arxiv_2204_13453.qIsoLoss`, `Papers.arxiv_2204_13453.qIsoLoss_def`,
  `Papers.arxiv_2204_13453.qIsoLoss_nonneg`, `Papers.arxiv_2204_13453.qIsoLoss_eq_zero_iff`,
  `Papers.arxiv_2204_13453.finalLoss`, `Papers.arxiv_2204_13453.finalLoss_def`,
  `Papers.arxiv_2204_13453.finalLoss_nonneg`, `Papers.arxiv_2204_13453.finalLoss_eq_zero_iff`:
  complex functional map losses and combined unsupervised training objective.
* `Papers.arxiv_2204_13453.fmapRegObjective`,
  `Papers.arxiv_2204_13453.complexFmapRegObjective`: regularized estimation objectives.
* `Papers.arxiv_2204_13453.orthoLoss_orth_mul`, `Papers.arxiv_2204_13453.orthoLoss_mul_orth`,
  `Papers.arxiv_2204_13453.qOrthoLoss_unitary_mul`,
  `Papers.arxiv_2204_13453.qOrthoLoss_mul_unitary`,
  `Papers.arxiv_2204_13453.isoLoss_conj`,
  `Papers.arxiv_2204_13453.qIsoLoss_conj`: orthogonal and unitary gauge invariance of the
  losses.
* `Papers.arxiv_2204_13453.holomorphicFeaturePair`,
  `Papers.arxiv_2204_13453.antiHolomorphicFeaturePair`,
  `Papers.arxiv_2204_13453.pinv_holomorphicFeaturePair`,
  `Papers.arxiv_2204_13453.estimatedComplexFunctionalMap_holomorphic_modes`,
  `Papers.arxiv_2204_13453.qOrthoLoss_estimatedComplexFunctionalMap_holomorphic_modes`,
  `Papers.arxiv_2204_13453.estimatedComplexFunctionalMap_antiHolomorphic_modes`,
  `Papers.arxiv_2204_13453.qOrthoLoss_zero`,
  `Papers.arxiv_2204_13453.qOrthoLoss_estimatedComplexFunctionalMap_antiHolomorphic_modes`,
  `Papers.arxiv_2204_13453.estimatedComplexFunctionalMap_holomorphic_one`,
  `Papers.arxiv_2204_13453.qOrthoLoss_estimatedComplexFunctionalMap_holomorphic_one`,
  `Papers.arxiv_2204_13453.estimatedComplexFunctionalMap_antiHolomorphic_one`,
  `Papers.arxiv_2204_13453.qOrthoLoss_estimatedComplexFunctionalMap_antiHolomorphic_one`:
  orientation-preserving complex functional map recovery and orientation-reversing anti-holomorphic
  cancellation (`Q = 0`, `qOrthoLoss Q = k`).

## Source correspondence

* `2backg.tex`:
  * Section 3.1, Eq. `\eqref{eq:fmaps}`: `fmapRegObjective`, `orthoLoss`, `isoLoss`.
  * Section 3.2, Eq. `\eqref{eq:Q_estimation}`: `qOrthoLoss`, `qIsoLoss`,
    `complexFmapRegObjective`.
* `3meth.tex`:
  * Section 4.2.2 (`sec:QFMap`): anti-holomorphic cancellation results.
  * Section 4.3 (`sec:losses`): `orthoLoss`, `isoLoss`, `qOrthoLoss`, `qIsoLoss`, `finalLoss`, and
    orthogonal/unitary invariance lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13453

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate

/-! ### 1. Matrix Frobenius Norm Invariance Helpers -/

section FrobeniusHelpers

private lemma frobenius_norm_sq_eq_trace {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (N : Matrix m n 𝕜) :
    ((‖N‖ ^ 2 : ℝ) : 𝕜) = (Nᴴ * N).trace := by
  classical
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜)]
  push_cast
  rfl

private lemma frobenius_norm_sq_conjTranspose {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) :
    ‖Mᴴ‖ ^ 2 = ‖M‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [frobenius_norm_sq_eq_trace Mᴴ, frobenius_norm_sq_eq_trace M,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

private lemma unitary_conjTranspose_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) : Uᴴ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using hU.1

private lemma unitary_conjTranspose_mem {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) :
    Uᴴ ∈ Matrix.unitaryGroup n 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact unitary_conjTranspose_mul hU

private lemma orth_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O ∈ Matrix.orthogonalGroup n ℝ) : Oᵀ * O = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hO.1

private lemma frobenius_norm_sq_unitary_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n]
    (U : Matrix m m 𝕜) (hU : U ∈ Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  have hUU : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [frobenius_norm_sq_eq_trace (U * A), frobenius_norm_sq_eq_trace A]
  have hmul : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU,
      Matrix.one_mul]
  rw [hmul]

private lemma frobenius_norm_sq_mul_unitary {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (V : Matrix n n 𝕜) (hV : V ∈ Matrix.unitaryGroup n 𝕜) :
    ‖A * V‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← frobenius_norm_sq_conjTranspose (A * V), ← frobenius_norm_sq_conjTranspose A,
    Matrix.conjTranspose_mul]
  exact frobenius_norm_sq_unitary_mul Vᴴ (unitary_conjTranspose_mem hV) Aᴴ

private lemma frobenius_norm_sq_orth_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (O : Matrix m m ℝ) (hO : O ∈ Matrix.orthogonalGroup m ℝ) (A : Matrix m n ℝ) :
    ‖O * A‖ ^ 2 = ‖A‖ ^ 2 :=
  frobenius_norm_sq_unitary_mul O hO A

private lemma frobenius_norm_sq_mul_orth {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (O : Matrix n n ℝ) (hO : O ∈ Matrix.orthogonalGroup n ℝ) :
    ‖A * O‖ ^ 2 = ‖A‖ ^ 2 :=
  frobenius_norm_sq_mul_unitary A O hO

end FrobeniusHelpers

/-! ### 2. Unsupervised Losses and Gauge Invariance -/

section LossesAndInvariance

/-- Unsupervised orthogonality loss `L_ortho(C) = ‖Cᵀ * C - 1‖ ^ 2` for a real functional map
`C`. -/
noncomputable def orthoLoss {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (C : Matrix k_N k_M ℝ) : ℝ :=
  ‖Cᵀ * C - 1‖ ^ 2

/-- Definitional unfolding of `orthoLoss`. -/
theorem orthoLoss_def {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (C : Matrix k_N k_M ℝ) :
    orthoLoss C = ‖Cᵀ * C - 1‖ ^ 2 := by
  rfl

/-- `orthoLoss` is nonnegative. -/
theorem orthoLoss_nonneg {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (C : Matrix k_N k_M ℝ) :
    0 ≤ orthoLoss C :=
  sq_nonneg _

/-- `orthoLoss C = 0` if and only if `Cᵀ * C = 1`. -/
@[simp]
theorem orthoLoss_eq_zero_iff {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (C : Matrix k_N k_M ℝ) :
    orthoLoss C = 0 ↔ Cᵀ * C = 1 := by
  rw [orthoLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Any bijective point-to-point correspondence (including orientation-reversing self-symmetries)
has zero `orthoLoss`. -/
theorem orthoLoss_correspondenceMatrix_bijective {V_M V_N : Type*}
    [Fintype V_M] [Fintype V_N] [DecidableEq V_N] {φ : V_M → V_N} (hφ : Function.Bijective φ) :
    orthoLoss (correspondenceMatrix φ) = 0 :=
  (orthoLoss_eq_zero_iff _).mpr (correspondenceMatrix_transpose_mul_eq_one hφ)

/-- Unsupervised Laplacian commutativity (isometry) loss `L_iso(C) = ‖C * Δ_N - Δ_M * C‖ ^ 2`
for a real functional map `C`. -/
noncomputable def isoLoss {k_N k_M : Type*} [Fintype k_N] [Fintype k_M]
    (C : Matrix k_N k_M ℝ) (Δ_M : Matrix k_N k_N ℝ) (Δ_N : Matrix k_M k_M ℝ) : ℝ :=
  ‖C * Δ_N - Δ_M * C‖ ^ 2

/-- Definitional unfolding of `isoLoss`. -/
theorem isoLoss_def {k_N k_M : Type*} [Fintype k_N] [Fintype k_M]
    (C : Matrix k_N k_M ℝ) (Δ_M : Matrix k_N k_N ℝ) (Δ_N : Matrix k_M k_M ℝ) :
    isoLoss C Δ_M Δ_N = ‖C * Δ_N - Δ_M * C‖ ^ 2 := by
  rfl

/-- `isoLoss` is nonnegative. -/
theorem isoLoss_nonneg {k_N k_M : Type*} [Fintype k_N] [Fintype k_M]
    (C : Matrix k_N k_M ℝ) (Δ_M : Matrix k_N k_N ℝ) (Δ_N : Matrix k_M k_M ℝ) :
    0 ≤ isoLoss C Δ_M Δ_N :=
  sq_nonneg _

/-- `isoLoss C Δ_M Δ_N = 0` if and only if `C * Δ_N = Δ_M * C`. -/
@[simp]
theorem isoLoss_eq_zero_iff {k_N k_M : Type*} [Fintype k_N] [Fintype k_M]
    (C : Matrix k_N k_M ℝ) (Δ_M : Matrix k_N k_N ℝ) (Δ_N : Matrix k_M k_M ℝ) :
    isoLoss C Δ_M Δ_N = 0 ↔ C * Δ_N = Δ_M * C := by
  rw [isoLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Unsupervised complex orthogonality loss `L_{Q-ortho}(Q) = ‖Qᴴ * Q - 1‖ ^ 2` for a complex
functional map `Q`. -/
noncomputable def qOrthoLoss {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (Q : Matrix k_N k_M ℂ) : ℝ :=
  ‖Qᴴ * Q - 1‖ ^ 2

/-- Definitional unfolding of `qOrthoLoss`. -/
theorem qOrthoLoss_def {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (Q : Matrix k_N k_M ℂ) :
    qOrthoLoss Q = ‖Qᴴ * Q - 1‖ ^ 2 := by
  rfl

/-- `qOrthoLoss` is nonnegative. -/
theorem qOrthoLoss_nonneg {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (Q : Matrix k_N k_M ℂ) :
    0 ≤ qOrthoLoss Q :=
  sq_nonneg _

/-- `qOrthoLoss Q = 0` if and only if `Qᴴ * Q = 1`. -/
@[simp]
theorem qOrthoLoss_eq_zero_iff {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (Q : Matrix k_N k_M ℂ) :
    qOrthoLoss Q = 0 ↔ Qᴴ * Q = 1 := by
  rw [qOrthoLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Unsupervised connection-Laplacian commutativity loss
`L_{Q-iso}(Q) = ‖Q * L_M - L_N * Q‖ ^ 2` for a complex functional map `Q`. -/
noncomputable def qIsoLoss {k_N k_M : Type*} [Fintype k_N] [Fintype k_M]
    (Q : Matrix k_N k_M ℂ) (L_M : Matrix k_M k_M ℂ) (L_N : Matrix k_N k_N ℂ) : ℝ :=
  ‖Q * L_M - L_N * Q‖ ^ 2

/-- Definitional unfolding of `qIsoLoss`. -/
theorem qIsoLoss_def {k_N k_M : Type*} [Fintype k_N] [Fintype k_M]
    (Q : Matrix k_N k_M ℂ) (L_M : Matrix k_M k_M ℂ) (L_N : Matrix k_N k_N ℂ) :
    qIsoLoss Q L_M L_N = ‖Q * L_M - L_N * Q‖ ^ 2 := by
  rfl

/-- `qIsoLoss` is nonnegative. -/
theorem qIsoLoss_nonneg {k_N k_M : Type*} [Fintype k_N] [Fintype k_M]
    (Q : Matrix k_N k_M ℂ) (L_M : Matrix k_M k_M ℂ) (L_N : Matrix k_N k_N ℂ) :
    0 ≤ qIsoLoss Q L_M L_N :=
  sq_nonneg _

/-- `qIsoLoss Q L_M L_N = 0` if and only if `Q * L_M = L_N * Q`. -/
@[simp]
theorem qIsoLoss_eq_zero_iff {k_N k_M : Type*} [Fintype k_N] [Fintype k_M]
    (Q : Matrix k_N k_M ℂ) (L_M : Matrix k_M k_M ℂ) (L_N : Matrix k_N k_N ℂ) :
    qIsoLoss Q L_M L_N = 0 ↔ Q * L_M = L_N * Q := by
  rw [qIsoLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Combined unsupervised training loss
`L_final(C, Q) = w_ortho * orthoLoss C + w_Qortho * qOrthoLoss Q`. -/
noncomputable def finalLoss {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (w_ortho w_Qortho : ℝ) (C : Matrix k_N k_M ℝ) (Q : Matrix k_N k_M ℂ) : ℝ :=
  w_ortho * orthoLoss C + w_Qortho * qOrthoLoss Q

/-- Definitional unfolding of `finalLoss`. -/
theorem finalLoss_def {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (w_ortho w_Qortho : ℝ) (C : Matrix k_N k_M ℝ) (Q : Matrix k_N k_M ℂ) :
    finalLoss w_ortho w_Qortho C Q = w_ortho * orthoLoss C + w_Qortho * qOrthoLoss Q := by
  rfl

/-- `finalLoss` is nonnegative when the loss weights are nonnegative. -/
theorem finalLoss_nonneg {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    {w_ortho w_Qortho : ℝ} (hw₁ : 0 ≤ w_ortho) (hw₂ : 0 ≤ w_Qortho)
    (C : Matrix k_N k_M ℝ) (Q : Matrix k_N k_M ℂ) :
    0 ≤ finalLoss w_ortho w_Qortho C Q := by
  rw [finalLoss_def]
  exact add_nonneg (mul_nonneg hw₁ (orthoLoss_nonneg C)) (mul_nonneg hw₂ (qOrthoLoss_nonneg Q))

/-- When both loss weights are strictly positive, `finalLoss w_ortho w_Qortho C Q = 0` if and
only if both `Cᵀ * C = 1` and `Qᴴ * Q = 1`. -/
theorem finalLoss_eq_zero_iff {k_N k_M : Type*} [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    {w_ortho w_Qortho : ℝ} (hw₁ : 0 < w_ortho) (hw₂ : 0 < w_Qortho)
    (C : Matrix k_N k_M ℝ) (Q : Matrix k_N k_M ℂ) :
    finalLoss w_ortho w_Qortho C Q = 0 ↔ Cᵀ * C = 1 ∧ Qᴴ * Q = 1 := by
  rw [finalLoss_def, add_eq_zero_iff_of_nonneg (mul_nonneg hw₁.le (orthoLoss_nonneg C))
    (mul_nonneg hw₂.le (qOrthoLoss_nonneg Q)), mul_eq_zero, mul_eq_zero,
    or_iff_right hw₁.ne', or_iff_right hw₂.ne', orthoLoss_eq_zero_iff, qOrthoLoss_eq_zero_iff]

/-- Regularized functional map estimation objective
`‖C * A_N - A_M‖ ^ 2 + α * isoLoss C Δ_M Δ_N`. -/
noncomputable def fmapRegObjective {k_M k_N d : Type*} [Fintype k_M] [Fintype k_N] [Fintype d]
    (α : ℝ) (A_M : Matrix k_M d ℝ) (A_N : Matrix k_N d ℝ)
    (Δ_M : Matrix k_M k_M ℝ) (Δ_N : Matrix k_N k_N ℝ) (C : Matrix k_M k_N ℝ) : ℝ :=
  ‖C * A_N - A_M‖ ^ 2 + α * isoLoss C Δ_M Δ_N

/-- Definitional unfolding of `fmapRegObjective`. -/
theorem fmapRegObjective_def {k_M k_N d : Type*} [Fintype k_M] [Fintype k_N] [Fintype d]
    (α : ℝ) (A_M : Matrix k_M d ℝ) (A_N : Matrix k_N d ℝ)
    (Δ_M : Matrix k_M k_M ℝ) (Δ_N : Matrix k_N k_N ℝ) (C : Matrix k_M k_N ℝ) :
    fmapRegObjective α A_M A_N Δ_M Δ_N C = ‖C * A_N - A_M‖ ^ 2 + α * isoLoss C Δ_M Δ_N := by
  rfl

/-- `fmapRegObjective` is nonnegative when `α ≥ 0`. -/
theorem fmapRegObjective_nonneg {k_M k_N d : Type*} [Fintype k_M] [Fintype k_N] [Fintype d]
    {α : ℝ} (hα : 0 ≤ α) (A_M : Matrix k_M d ℝ) (A_N : Matrix k_N d ℝ)
    (Δ_M : Matrix k_M k_M ℝ) (Δ_N : Matrix k_N k_N ℝ) (C : Matrix k_M k_N ℝ) :
    0 ≤ fmapRegObjective α A_M A_N Δ_M Δ_N C := by
  rw [fmapRegObjective_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hα (isoLoss_nonneg C Δ_M Δ_N))

/-- Regularized complex functional map estimation objective
`‖Q * B_M - B_N‖ ^ 2 + w_Qortho * qOrthoLoss Q + w_Qiso * qIsoLoss Q L_M L_N`. -/
noncomputable def complexFmapRegObjective {k_M k_N d : Type*}
    [Fintype k_M] [DecidableEq k_M] [Fintype k_N] [Fintype d]
    (w_Qortho w_Qiso : ℝ) (B_M : Matrix k_M d ℂ) (B_N : Matrix k_N d ℂ)
    (L_M : Matrix k_M k_M ℂ) (L_N : Matrix k_N k_N ℂ) (Q : Matrix k_N k_M ℂ) : ℝ :=
  ‖Q * B_M - B_N‖ ^ 2 + w_Qortho * qOrthoLoss Q + w_Qiso * qIsoLoss Q L_M L_N

/-- Definitional unfolding of `complexFmapRegObjective`. -/
theorem complexFmapRegObjective_def {k_M k_N d : Type*}
    [Fintype k_M] [DecidableEq k_M] [Fintype k_N] [Fintype d]
    (w_Qortho w_Qiso : ℝ) (B_M : Matrix k_M d ℂ) (B_N : Matrix k_N d ℂ)
    (L_M : Matrix k_M k_M ℂ) (L_N : Matrix k_N k_N ℂ) (Q : Matrix k_N k_M ℂ) :
    complexFmapRegObjective w_Qortho w_Qiso B_M B_N L_M L_N Q =
      ‖Q * B_M - B_N‖ ^ 2 + w_Qortho * qOrthoLoss Q + w_Qiso * qIsoLoss Q L_M L_N := by
  rfl

/-- `complexFmapRegObjective` is nonnegative when `w_Qortho ≥ 0` and `w_Qiso ≥ 0`. -/
theorem complexFmapRegObjective_nonneg {k_M k_N d : Type*}
    [Fintype k_M] [DecidableEq k_M] [Fintype k_N] [Fintype d]
    {w_Qortho w_Qiso : ℝ} (hw₁ : 0 ≤ w_Qortho) (hw₂ : 0 ≤ w_Qiso)
    (B_M : Matrix k_M d ℂ) (B_N : Matrix k_N d ℂ)
    (L_M : Matrix k_M k_M ℂ) (L_N : Matrix k_N k_N ℂ) (Q : Matrix k_N k_M ℂ) :
    0 ≤ complexFmapRegObjective w_Qortho w_Qiso B_M B_N L_M L_N Q := by
  rw [complexFmapRegObjective_def]
  exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hw₁ (qOrthoLoss_nonneg Q)))
    (mul_nonneg hw₂ (qIsoLoss_nonneg Q L_M L_N))

/-- Left orthogonal gauge invariance of `orthoLoss`: `orthoLoss (O * C) = orthoLoss C`. -/
theorem orthoLoss_orth_mul {k_N k_M : Type*}
    [Fintype k_N] [DecidableEq k_N] [Fintype k_M] [DecidableEq k_M]
    {O : Matrix k_N k_N ℝ} (hO : O ∈ Matrix.orthogonalGroup k_N ℝ) (C : Matrix k_N k_M ℝ) :
    orthoLoss (O * C) = orthoLoss C := by
  rw [orthoLoss_def, orthoLoss_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Oᵀ, orth_transpose_mul hO, Matrix.one_mul]

/-- Right orthogonal gauge invariance of `orthoLoss`: `orthoLoss (C * O) = orthoLoss C`. -/
theorem orthoLoss_mul_orth {k_N k_M : Type*}
    [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (C : Matrix k_N k_M ℝ) {O : Matrix k_M k_M ℝ} (hO : O ∈ Matrix.orthogonalGroup k_M ℝ) :
    orthoLoss (C * O) = orthoLoss C := by
  have hOO : Oᵀ * O = 1 := orth_transpose_mul hO
  have hO' : Oᵀ ∈ Matrix.orthogonalGroup k_M ℝ := Matrix.transpose_mem_unitaryGroup_iff.mpr hO
  have hEq : (C * O)ᵀ * (C * O) - 1 = Oᵀ * (Cᵀ * C - 1) * O := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hOO, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [orthoLoss_def, orthoLoss_def, hEq, frobenius_norm_sq_mul_orth _ O hO,
    frobenius_norm_sq_orth_mul Oᵀ hO']

/-- Left unitary gauge invariance of `qOrthoLoss`: `qOrthoLoss (U * Q) = qOrthoLoss Q`. -/
theorem qOrthoLoss_unitary_mul {k_N k_M : Type*}
    [Fintype k_N] [DecidableEq k_N] [Fintype k_M] [DecidableEq k_M]
    {U : Matrix k_N k_N ℂ} (hU : U ∈ Matrix.unitaryGroup k_N ℂ) (Q : Matrix k_N k_M ℂ) :
    qOrthoLoss (U * Q) = qOrthoLoss Q := by
  rw [qOrthoLoss_def, qOrthoLoss_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ, unitary_conjTranspose_mul hU, Matrix.one_mul]

/-- Right unitary gauge invariance of `qOrthoLoss`: `qOrthoLoss (Q * U) = qOrthoLoss Q`. -/
theorem qOrthoLoss_mul_unitary {k_N k_M : Type*}
    [Fintype k_N] [Fintype k_M] [DecidableEq k_M]
    (Q : Matrix k_N k_M ℂ) {U : Matrix k_M k_M ℂ} (hU : U ∈ Matrix.unitaryGroup k_M ℂ) :
    qOrthoLoss (Q * U) = qOrthoLoss Q := by
  have hUU : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  have hU' : Uᴴ ∈ Matrix.unitaryGroup k_M ℂ := unitary_conjTranspose_mem hU
  have hEq : (Q * U)ᴴ * (Q * U) - 1 = Uᴴ * (Qᴴ * Q - 1) * U := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [qOrthoLoss_def, qOrthoLoss_def, hEq, frobenius_norm_sq_mul_unitary _ U hU,
    frobenius_norm_sq_unitary_mul Uᴴ hU']

/-- Simultaneous orthogonal eigenbasis conjugation invariance of `isoLoss`. -/
theorem isoLoss_conj {k_N k_M : Type*}
    [Fintype k_N] [DecidableEq k_N] [Fintype k_M] [DecidableEq k_M]
    {O_N : Matrix k_N k_N ℝ} (hO_N : O_N ∈ Matrix.orthogonalGroup k_N ℝ)
    {O_M : Matrix k_M k_M ℝ} (hO_M : O_M ∈ Matrix.orthogonalGroup k_M ℝ)
    (C : Matrix k_N k_M ℝ) (Δ_M : Matrix k_N k_N ℝ) (Δ_N : Matrix k_M k_M ℝ) :
    isoLoss (O_N * C * O_Mᵀ) (O_N * Δ_M * O_Nᵀ) (O_M * Δ_N * O_Mᵀ) = isoLoss C Δ_M Δ_N := by
  have hN : O_Nᵀ * O_N = 1 := orth_transpose_mul hO_N
  have hM : O_Mᵀ * O_M = 1 := orth_transpose_mul hO_M
  have hO_M' : O_Mᵀ ∈ Matrix.orthogonalGroup k_M ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hO_M
  have hEq : (O_N * C * O_Mᵀ) * (O_M * Δ_N * O_Mᵀ) - (O_N * Δ_M * O_Nᵀ) * (O_N * C * O_Mᵀ) =
      O_N * (C * Δ_N - Δ_M * C) * O_Mᵀ := by
    have h1 : (O_N * C * O_Mᵀ) * (O_M * Δ_N * O_Mᵀ) = O_N * (C * Δ_N) * O_Mᵀ := by
      calc (O_N * C * O_Mᵀ) * (O_M * Δ_N * O_Mᵀ)
          = O_N * C * (O_Mᵀ * O_M) * Δ_N * O_Mᵀ := by simp only [Matrix.mul_assoc]
        _ = O_N * (C * Δ_N) * O_Mᵀ := by
            rw [hM, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    have h2 : (O_N * Δ_M * O_Nᵀ) * (O_N * C * O_Mᵀ) = O_N * (Δ_M * C) * O_Mᵀ := by
      calc (O_N * Δ_M * O_Nᵀ) * (O_N * C * O_Mᵀ)
          = O_N * Δ_M * (O_Nᵀ * O_N) * C * O_Mᵀ := by simp only [Matrix.mul_assoc]
        _ = O_N * (Δ_M * C) * O_Mᵀ := by
            rw [hN, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  rw [isoLoss_def, isoLoss_def, hEq, frobenius_norm_sq_mul_orth _ O_Mᵀ hO_M',
    frobenius_norm_sq_orth_mul O_N hO_N]

/-- Simultaneous unitary eigenbasis conjugation invariance of `qIsoLoss`. -/
theorem qIsoLoss_conj {k_N k_M : Type*}
    [Fintype k_N] [DecidableEq k_N] [Fintype k_M] [DecidableEq k_M]
    {U_N : Matrix k_N k_N ℂ} (hU_N : U_N ∈ Matrix.unitaryGroup k_N ℂ)
    {U_M : Matrix k_M k_M ℂ} (hU_M : U_M ∈ Matrix.unitaryGroup k_M ℂ)
    (Q : Matrix k_N k_M ℂ) (L_M : Matrix k_M k_M ℂ) (L_N : Matrix k_N k_N ℂ) :
    qIsoLoss (U_N * Q * U_Mᴴ) (U_M * L_M * U_Mᴴ) (U_N * L_N * U_Nᴴ) = qIsoLoss Q L_M L_N := by
  have hN : U_Nᴴ * U_N = 1 := unitary_conjTranspose_mul hU_N
  have hM : U_Mᴴ * U_M = 1 := unitary_conjTranspose_mul hU_M
  have hU_M' : U_Mᴴ ∈ Matrix.unitaryGroup k_M ℂ := unitary_conjTranspose_mem hU_M
  have hEq : (U_N * Q * U_Mᴴ) * (U_M * L_M * U_Mᴴ) - (U_N * L_N * U_Nᴴ) * (U_N * Q * U_Mᴴ) =
      U_N * (Q * L_M - L_N * Q) * U_Mᴴ := by
    have h1 : (U_N * Q * U_Mᴴ) * (U_M * L_M * U_Mᴴ) = U_N * (Q * L_M) * U_Mᴴ := by
      calc (U_N * Q * U_Mᴴ) * (U_M * L_M * U_Mᴴ)
          = U_N * Q * (U_Mᴴ * U_M) * L_M * U_Mᴴ := by simp only [Matrix.mul_assoc]
        _ = U_N * (Q * L_M) * U_Mᴴ := by
            rw [hM, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    have h2 : (U_N * L_N * U_Nᴴ) * (U_N * Q * U_Mᴴ) = U_N * (L_N * Q) * U_Mᴴ := by
      calc (U_N * L_N * U_Nᴴ) * (U_N * Q * U_Mᴴ)
          = U_N * L_N * (U_Nᴴ * U_N) * Q * U_Mᴴ := by simp only [Matrix.mul_assoc]
        _ = U_N * (L_N * Q) * U_Mᴴ := by
            rw [hN, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  rw [qIsoLoss_def, qIsoLoss_def, hEq, frobenius_norm_sq_mul_unitary _ U_Mᴴ hU_M',
    frobenius_norm_sq_unitary_mul U_N hU_N]

end LossesAndInvariance

/-! ### 3. Anti-Holomorphic Cancellation Theorem -/

section AntiHolomorphicCancellation

open scoped ComplexOrder

/-- Complex feature matrix in `Fin k × Fin 2` whose two columns represent `(u, i * u)` for a
`k`-mode complex vector field `u`. -/
def holomorphicFeaturePair {k : ℕ} (u : Fin k → ℂ) : Matrix (Fin k) (Fin 2) ℂ :=
  Matrix.of fun j c ↦ if c = 0 then u j else Complex.I * u j

/-- Entrywise evaluation of `holomorphicFeaturePair`. -/
@[simp]
theorem holomorphicFeaturePair_apply {k : ℕ} (u : Fin k → ℂ) (j : Fin k) (c : Fin 2) :
    holomorphicFeaturePair u j c = if c = 0 then u j else Complex.I * u j := by
  rfl

/-- Complex feature matrix in `Fin k × Fin 2` whose two columns represent `(w, -(i * w))` under an
orientation-reversing tangent-plane alignment. -/
def antiHolomorphicFeaturePair {k : ℕ} (w : Fin k → ℂ) : Matrix (Fin k) (Fin 2) ℂ :=
  Matrix.of fun j c ↦ if c = 0 then w j else -(Complex.I * w j)

/-- Entrywise evaluation of `antiHolomorphicFeaturePair`. -/
@[simp]
theorem antiHolomorphicFeaturePair_apply {k : ℕ} (w : Fin k → ℂ) (j : Fin k) (c : Fin 2) :
    antiHolomorphicFeaturePair w j c = if c = 0 then w j else -(Complex.I * w j) := by
  rfl

private lemma complex_mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma holomorphicFeaturePair_mul_conjTranspose {k : ℕ} (w u : Fin k → ℂ) :
    holomorphicFeaturePair w * (holomorphicFeaturePair u)ᴴ =
      Matrix.of fun j₁ j₂ ↦ (2 : ℂ) * (w j₁ * star (u j₂)) := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, holomorphicFeaturePair_apply,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h10, ↓reduceIte, RCLike.star_def, map_mul, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma antiHolomorphicFeaturePair_mul_conjTranspose {k : ℕ} (w u : Fin k → ℂ) :
    antiHolomorphicFeaturePair w * (holomorphicFeaturePair u)ᴴ = 0 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, antiHolomorphicFeaturePair_apply,
    holomorphicFeaturePair_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h10, ↓reduceIte, RCLike.star_def, map_mul, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- For a unit-norm `k`-mode holomorphic feature pair `B_M = (u, i * u)` (`∑ j, ‖u j‖ ^ 2 = 1`),
the Moore–Penrose pseudoinverse is `B_M.pinv = (2⁻¹ : ℂ) • B_Mᴴ`. -/
theorem pinv_holomorphicFeaturePair {k : ℕ} (u : Fin k → ℂ)
    (hu : ∑ j : Fin k, ‖u j‖ ^ 2 = 1) :
    (holomorphicFeaturePair u).pinv = (2⁻¹ : ℂ) • (holomorphicFeaturePair u)ᴴ := by
  set B := holomorphicFeaturePair u
  have hGram : B * (Bᴴ * B) = (2 : ℂ) • B := by
    rw [← Matrix.mul_assoc, holomorphicFeaturePair_mul_conjTranspose u u]
    ext j c
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, B,
      holomorphicFeaturePair_apply]
    have hsum : (∑ x : Fin k, 2 * (u j * star (u x)) *
        if c = 0 then u x else Complex.I * u x) =
        2 * (if c = 0 then u j else Complex.I * u j) *
          (∑ x : Fin k, ((‖u x‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← complex_mul_star_eq_norm_sq]
      split_ifs <;> ring
    rw [hsum, ← Complex.ofReal_sum, hu, Complex.ofReal_one, mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · calc B * ((2⁻¹ : ℂ) • Bᴴ) * B = (2⁻¹ : ℂ) • (B * (Bᴴ * B)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (2⁻¹ : ℂ) • ((2 : ℂ) • B) := by rw [hGram]
      _ = B := by norm_num [smul_smul]
  · have hGram' : (Bᴴ * B) * Bᴴ = (2 : ℂ) • Bᴴ := by
      calc (Bᴴ * B) * Bᴴ = (B * (Bᴴ * B))ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = ((2 : ℂ) • B)ᴴ := by rw [hGram]
        _ = (2 : ℂ) • Bᴴ := by simp [Matrix.conjTranspose_smul]
    calc ((2⁻¹ : ℂ) • Bᴴ) * B * ((2⁻¹ : ℂ) • Bᴴ)
        = ((2⁻¹ : ℂ) * (2⁻¹ : ℂ)) • ((Bᴴ * B) * Bᴴ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      _ = ((2⁻¹ : ℂ) * (2⁻¹ : ℂ)) • ((2 : ℂ) • Bᴴ) := by rw [hGram']
      _ = (2⁻¹ : ℂ) • Bᴴ := by norm_num [smul_smul]
  · rw [Matrix.IsHermitian, Matrix.mul_smul, Matrix.conjTranspose_smul,
      Matrix.isHermitian_mul_conjTranspose_self B |>.eq]
    simp
  · rw [Matrix.IsHermitian, Matrix.smul_mul, Matrix.conjTranspose_smul,
      Matrix.isHermitian_conjTranspose_mul_self B |>.eq]
    simp

/-- Under an orientation-preserving alignment `(u, i * u) ↦ (w, i * w)` in `k` modes with
`∑ j, ‖u j‖ ^ 2 = 1`, the least-squares complex functional map is the outer product
`Matrix.of fun j₁ j₂ ↦ w j₁ * star (u j₂)`. -/
theorem estimatedComplexFunctionalMap_holomorphic_modes {k : ℕ} (u w : Fin k → ℂ)
    (hu : ∑ j : Fin k, ‖u j‖ ^ 2 = 1) :
    estimatedComplexFunctionalMap (holomorphicFeaturePair u) (holomorphicFeaturePair w) =
      Matrix.of fun j₁ j₂ ↦ w j₁ * star (u j₂) := by
  rw [estimatedComplexFunctionalMap_def, pinv_holomorphicFeaturePair u hu,
    Matrix.mul_smul, holomorphicFeaturePair_mul_conjTranspose w u]
  ext j₁ j₂
  simp [smul_eq_mul, ← mul_assoc]

/-- For a unit-norm `k`-mode orientation-preserving alignment `(u, i * u) ↦ (w, i * w)`
(`∑ j, ‖u j‖ ^ 2 = 1`, `∑ j, ‖w j‖ ^ 2 = 1`), the complex orthogonality loss equals
`(k : ℝ) - 1` (which vanishes for `k = 1`). -/
theorem qOrthoLoss_estimatedComplexFunctionalMap_holomorphic_modes {k : ℕ} (u w : Fin k → ℂ)
    (hu : ∑ j : Fin k, ‖u j‖ ^ 2 = 1) (hw : ∑ j : Fin k, ‖w j‖ ^ 2 = 1) :
    qOrthoLoss
        (estimatedComplexFunctionalMap (holomorphicFeaturePair u) (holomorphicFeaturePair w)) =
      (k : ℝ) - 1 := by
  rw [estimatedComplexFunctionalMap_holomorphic_modes u w hu, qOrthoLoss_def]
  set Q : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j₁ j₂ ↦ w j₁ * star (u j₂)
  have hQQ : Qᴴ * Q = Matrix.of fun j₁ j₂ ↦ u j₁ * star (u j₂) := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
      star_star, Q]
    have hsum : (∑ x : Fin k, (u j₁ * star (w x)) * (w x * star (u j₂))) =
        (u j₁ * star (u j₂)) * ∑ x : Fin k, ((‖w x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← complex_mul_star_eq_norm_sq]
      ring
    rw [hsum, ← Complex.ofReal_sum, hw, Complex.ofReal_one, mul_one]
  apply RCLike.ofReal_injective (K := ℂ)
  rw [frobenius_norm_sq_eq_trace (Qᴴ * Q - 1), hQQ]
  set P : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j₁ j₂ ↦ u j₁ * star (u j₂)
  have hPHerm : Pᴴ = P := by
    ext j₁ j₂
    simp [P, mul_comm]
  have hPP : P * P = P := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.of_apply, P]
    have hsum : (∑ x : Fin k, (u j₁ * star (u x)) * (u x * star (u j₂))) =
        (u j₁ * star (u j₂)) * ∑ x : Fin k, ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← complex_mul_star_eq_norm_sq]
      ring
    rw [hsum, ← Complex.ofReal_sum, hu, Complex.ofReal_one, mul_one]
  have hSq : (P - 1)ᴴ * (P - 1) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPHerm, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  rw [hSq, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have hTrace : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, P, complex_mul_star_eq_norm_sq,
      ← Complex.ofReal_sum, hu, Complex.ofReal_one]
  rw [hTrace]
  simp

/-- Under an orientation-reversing alignment `(u, i * u) ↦ (w, -(i * w))` in `k` modes with
`∑ j, ‖u j‖ ^ 2 = 1`, anti-holomorphic cancellation forces the estimated complex functional map
to vanish identically: `estimatedComplexFunctionalMap B_M B_N' = 0`. -/
theorem estimatedComplexFunctionalMap_antiHolomorphic_modes {k : ℕ} (u w : Fin k → ℂ)
    (hu : ∑ j : Fin k, ‖u j‖ ^ 2 = 1) :
    estimatedComplexFunctionalMap (holomorphicFeaturePair u) (antiHolomorphicFeaturePair w) =
      0 := by
  rw [estimatedComplexFunctionalMap_def, pinv_holomorphicFeaturePair u hu,
    Matrix.mul_smul, antiHolomorphicFeaturePair_mul_conjTranspose w u, smul_zero]

/-- The complex orthogonality loss of the zero `m × m` matrix equals `Fintype.card m`. -/
theorem qOrthoLoss_zero (m : Type*) [Fintype m] [DecidableEq m] :
    qOrthoLoss (0 : Matrix m m ℂ) = (Fintype.card m : ℝ) := by
  rw [qOrthoLoss_def, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_sub]
  apply RCLike.ofReal_injective (K := ℂ)
  rw [frobenius_norm_sq_eq_trace (-(1 : Matrix m m ℂ))]
  simp

/-- Under an orientation-reversing alignment `(u, i * u) ↦ (w, -(i * w))` in `k` modes with
`∑ j, ‖u j‖ ^ 2 = 1`, anti-holomorphic cancellation yields `qOrthoLoss = k`. -/
theorem qOrthoLoss_estimatedComplexFunctionalMap_antiHolomorphic_modes {k : ℕ} (u w : Fin k → ℂ)
    (hu : ∑ j : Fin k, ‖u j‖ ^ 2 = 1) :
    qOrthoLoss
        (estimatedComplexFunctionalMap (holomorphicFeaturePair u)
          (antiHolomorphicFeaturePair w)) =
      (k : ℝ) := by
  rw [estimatedComplexFunctionalMap_antiHolomorphic_modes u w hu, qOrthoLoss_zero,
    Fintype.card_fin]

private lemma fin_one_holomorphic (z : ℂ) :
    Matrix.of ![![z, Complex.I * z]] = holomorphicFeaturePair (fun _ : Fin 1 ↦ z) := by
  ext j c
  fin_cases j
  fin_cases c <;> rfl

private lemma fin_one_antiHolomorphic (z : ℂ) :
    Matrix.of ![![z, -(Complex.I * z)]] = antiHolomorphicFeaturePair (fun _ : Fin 1 ↦ z) := by
  ext j c
  fin_cases j
  fin_cases c <;> rfl

/-- Orientation-preserving `1 × 2` complex functional map recovery: for `‖u‖ = 1`, aligning
`(u, i * u)` with `(w, i * w)` yields `estimatedComplexFunctionalMap B_M B_N = !![w * star u]`. -/
theorem estimatedComplexFunctionalMap_holomorphic_one (u w : ℂ) (hu : ‖u‖ = 1) :
    estimatedComplexFunctionalMap
        (Matrix.of ![![u, Complex.I * u]]) (Matrix.of ![![w, Complex.I * w]]) =
      Matrix.of ![![w * star u]] := by
  rw [fin_one_holomorphic u, fin_one_holomorphic w,
    estimatedComplexFunctionalMap_holomorphic_modes _ _ (by simp [hu])]
  ext j₁ j₂
  fin_cases j₁
  fin_cases j₂
  rfl

/-- Under an orientation-preserving alignment `(u, i * u) ↦ (w, i * w)` with `‖u‖ = 1` and
`‖w‖ = 1`, the complex orthogonality loss vanishes: `qOrthoLoss = 0`. -/
theorem qOrthoLoss_estimatedComplexFunctionalMap_holomorphic_one (u w : ℂ)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    qOrthoLoss
        (estimatedComplexFunctionalMap
          (Matrix.of ![![u, Complex.I * u]]) (Matrix.of ![![w, Complex.I * w]])) =
      0 := by
  rw [fin_one_holomorphic u, fin_one_holomorphic w,
    qOrthoLoss_estimatedComplexFunctionalMap_holomorphic_modes _ _ (by simp [hu]) (by simp [hw])]
  norm_num

/-- Orientation-reversing `1 × 2` anti-holomorphic cancellation: for `‖u‖ = 1`, aligning
`(u, i * u)` with `(w, -(i * w))` yields `estimatedComplexFunctionalMap B_M B_N' = 0`. -/
theorem estimatedComplexFunctionalMap_antiHolomorphic_one (u w : ℂ) (hu : ‖u‖ = 1) :
    estimatedComplexFunctionalMap
        (Matrix.of ![![u, Complex.I * u]]) (Matrix.of ![![w, -(Complex.I * w)]]) =
      0 := by
  rw [fin_one_holomorphic u, fin_one_antiHolomorphic w]
  exact estimatedComplexFunctionalMap_antiHolomorphic_modes _ _ (by simp [hu])

/-- Under an orientation-reversing alignment `(u, i * u) ↦ (w, -(i * w))` with `‖u‖ = 1`,
anti-holomorphic cancellation produces maximal complex orthogonality penalty `qOrthoLoss = 1`. -/
theorem qOrthoLoss_estimatedComplexFunctionalMap_antiHolomorphic_one (u w : ℂ) (hu : ‖u‖ = 1) :
    qOrthoLoss
        (estimatedComplexFunctionalMap
          (Matrix.of ![![u, Complex.I * u]]) (Matrix.of ![![w, -(Complex.I * w)]])) =
      1 := by
  rw [fin_one_holomorphic u, fin_one_antiHolomorphic w,
    qOrthoLoss_estimatedComplexFunctionalMap_antiHolomorphic_modes _ _ (by simp [hu])]
  norm_num

end AntiHolomorphicCancellation

end Papers.arxiv_2204_13453
