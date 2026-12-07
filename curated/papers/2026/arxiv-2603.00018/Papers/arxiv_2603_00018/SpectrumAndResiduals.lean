module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sebek, "Computing Left Eigenvalues
   of Quaternion Matrices", arXiv:2603.00018, https://arxiv.org/abs/2603.00018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.LeftEigenvalue
public import PaperLib.LinearAlgebra.Quaternion.LeftSpectrumExistence
public import PaperLib.LinearAlgebra.Quaternion.MatrixNorms
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2603_00018.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Left Eigenvalues, Singularity, Determinantal Elimination, Residuals, and Right Spectrum

This module formalizes the foundational theory of quaternionic left eigenvalues, singularity and
geometric multiplicity at zero, real determinantal polynomial elimination, eigenpair and minimal
residual certificates (including scale-aware normalization), and the contrast between left and
right quaternionic spectra for Sebek's paper on computing left eigenvalues of quaternion
matrices (`arXiv:2603.00018`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_00018.IsLeftEigenpair`, `Papers.arxiv_2603_00018.leftSpectrum`:
  quaternionic left eigenpairs and left spectrum $\sigma_\ell(A)$, with Wood's existence theorem
  (`Papers.arxiv_2603_00018.leftSpectrum_nonempty`,
  `Papers.arxiv_2603_00018.exists_isLeftEigenpair`), right-scaling gauge freedom and
  eigenvalue uniqueness (`Papers.arxiv_2603_00018.IsLeftEigenpair.op_smul`,
  `Papers.arxiv_2603_00018.IsLeftEigenpair.eq_of_vec`), compactness in $\mathbb{H}$ and
  $\mathbb{R}^4$ (`Papers.arxiv_2603_00018.isCompact_leftSpectrum`,
  `Papers.arxiv_2603_00018.isCompact_image_quatCoordEquiv_leftSpectrum`), real shift/scale and
  similarity laws, and diagonal/triangular evaluations.
* `Papers.arxiv_2603_00018.zero_left_right_singularity_tfae`,
  `Papers.arxiv_2603_00018.zero_singularity_iff`,
  `Papers.arxiv_2603_00018.zero_left_geom_multiplicity`: equivalence of
  $0 \in \sigma_\ell(A)$, $0 \in \sigma_r(A)$, $\ker(A) \neq \{0\}$, and singularity of $A$,
  together with the geometric multiplicity formulas
  $m = n - \mathrm{rank}_{\mathrm{col,right}}(A)$ and $\dim_{\mathbb{R}} \ker(\rho(A)) = 4m$.
* `Papers.arxiv_2603_00018.realEmbed_sub_diagonal_block`,
  `Papers.arxiv_2603_00018.realEmbed_sub_real_diagonal`,
  `Papers.arxiv_2603_00018.leftMulMvPoly`, `Papers.arxiv_2603_00018.detElimMatrix`,
  `Papers.arxiv_2603_00018.detElimPoly`: block shift structure
  $\rho(A - \lambda I) = \rho(A) - I_n \otimes L(\lambda)$ and four-variable real determinantal
  elimination polynomial $P(\lambda_r, \lambda_i, \lambda_j, \lambda_k)$ of total degree at most
  $4n$ (`Papers.arxiv_2603_00018.aeval_detElimPoly`,
  `Papers.arxiv_2603_00018.mem_leftSpectrum_iff_aeval_detElimPoly_eq_zero`,
  `Papers.arxiv_2603_00018.totalDegree_detElimPoly_le`).
* `Papers.arxiv_2603_00018.eigenpairResidual`, `Papers.arxiv_2603_00018.minResidual`,
  `Papers.arxiv_2603_00018.robustMatrixScale`, `Papers.arxiv_2603_00018.relMinResidual`:
  eigenpair residual $\|A v - \lambda v\|_2$, minimal residual
  $\mathrm{res}_{\min}(A, \lambda)$, singularity and smallest-singular-value characterizations
  (`Papers.arxiv_2603_00018.minResidual_eq_quatMinSingularValue`,
  `Papers.arxiv_2603_00018.mem_leftSpectrum_iff_minResidual_eq_zero`,
  `Papers.arxiv_2603_00018.minResidual_eq_realEmbed_singularValue`), and relative minimal
  residual normalized by $s(A) = \max\{1, \|A\|_2\}$.
* `Papers.arxiv_2603_00018.quatSimilarityClass`: quaternionic similarity class
  $[\mu] = \{s^{-1} \mu s : s \in \mathbb{H}^\times\}$, its $2$-sphere characterization
  `Papers.arxiv_2603_00018.quatSimilarityClass_eq_re_and_norm_im`, right-spectrum similarity
  invariance, and the $1 \times 1$ contrast
  `Papers.arxiv_2603_00018.leftSpectrum_and_quatRightSpectrum_fin_one`.

## Source correspondence

* `main.tex` (`arXiv:2603.00018`):
  - Section 3.1:
    `IsLeftEigenpair`, `leftSpectrum`, `leftSpectrum_nonempty`, `exists_isLeftEigenpair`,
    `IsLeftEigenpair.op_smul`, `IsLeftEigenpair.eq_of_vec`, `isCompact_leftSpectrum`,
    `isCompact_image_quatCoordEquiv_leftSpectrum`, `leftSpectrum_add_real_smul_one`,
    `leftSpectrum_real_smul`, `leftSpectrum_conj_real_units`,
    `exists_leftSpectrum_conj_units_ne`, `leftSpectrum_diagonal`,
    `leftSpectrum_subset_range_diag_of_upperTriangular`,
    `leftSpectrum_eq_range_diag_of_upperTriangular`,
    `leftSpectrum_subset_range_diag_of_lowerTriangular`,
    `leftSpectrum_eq_range_diag_of_lowerTriangular`.
  - Section 3.3: `zero_mem_leftSpectrum_iff_rightKer_ne_bot`,
    `zero_mem_quatRightSpectrum_iff_rightKer_ne_bot`, `zero_mem_leftSpectrum_iff_not_isUnit`,
    `zero_mem_quatRightSpectrum_iff_not_isUnit`, `rightKer_ne_bot_iff_not_isUnit`,
    `zero_singularity_iff`, `zero_left_right_singularity_tfae`,
    `zero_mem_leftSpectrum_iff_finrank_rightKer_pos`, `finrank_rightKer_sub_diagonal_zero`,
    `zero_left_geom_multiplicity`.
  - Section 3.4:
    `mem_leftSpectrum_iff_not_isUnit`, `mem_leftSpectrum_iff_not_isUnit_realEmbed`,
    `mem_leftSpectrum_iff_det_realEmbed_eq_zero`, `realEmbed_sub_diagonal_block`,
    `realEmbed_sub_real_diagonal`, `leftMulMvPoly`, `detElimMatrix`, `detElimPoly`,
    `aeval_detElimPoly`, `mem_leftSpectrum_iff_aeval_detElimPoly_eq_zero`,
    `totalDegree_detElimPoly_le`.
  - Section 3.5 & Section 6.1: `eigenpairResidual`, `minResidual`,
    `minResidual_eq_quatMinSingularValue`, `minResidual_le_eigenpairResidual`,
    `exists_unit_eigenpairResidual_eq_minResidual`, `mem_leftSpectrum_iff_minResidual_eq_zero`,
    `minResidual_eq_zero_iff_not_isUnit`, `minResidual_eq_realEmbed_singularValue`,
    `robustMatrixScale`, `relMinResidual`, `relMinResidual_nonneg`,
    `relMinResidual_le_minResidual`, `mem_leftSpectrum_iff_relMinResidual_eq_zero`.
  - Section 3.6:
    `quatSimilarityClass`, `quatSimilarityClass_eq_re_and_norm_im`,
    `quatSimilarityClass_of_im_eq_zero`, `quatSimilarityClass_eq_singleton_iff`,
    `quatRightSpectrum_conj_subset`, `quatRightSpectrum_conj_units`, `leftSpectrum_fin_one`,
    `quatRightSpectrum_fin_one`, `leftSpectrum_and_quatRightSpectrum_fin_one`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2603_00018

/-! ### Left eigenvalues: definition and basic structural properties -/

section LeftSpectrumBasic

variable {n : Type*}

/-- A quaternion $\lambda \in \mathbb{H}$ and vector $x \in \mathbb{H}^n$ form a left eigenpair
of $A \in M_n(\mathbb{H})$ if $x \neq 0$ and $A x = \lambda x$. -/
def IsLeftEigenpair [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) : Prop :=
  A.IsQuatLeftEigenpair lam x

theorem isLeftEigenpair_def [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    IsLeftEigenpair A lam x = A.IsQuatLeftEigenpair lam x := (rfl)
@[simp, grind =] theorem isLeftEigenpair_iff [Fintype n] {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]}
    {x : n → ℍ[ℝ]} : IsLeftEigenpair A lam x ↔ x ≠ 0 ∧ A *ᵥ x = lam • x :=
  Matrix.isQuatLeftEigenpair_iff

/-- Left spectrum $\sigma_\ell(A) \subseteq \mathbb{H}$ of a square quaternion matrix
$A \in M_n(\mathbb{H})$, consisting of all left eigenvalues of $A$. -/
def leftSpectrum [Fintype n] (A : Matrix n n ℍ[ℝ]) : Set ℍ[ℝ] := A.quatLeftSpectrum

theorem leftSpectrum_def [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    leftSpectrum A = A.quatLeftSpectrum := (rfl)

@[simp, grind =] theorem mem_leftSpectrum_iff [Fintype n] {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]} :
    lam ∈ leftSpectrum A ↔ ∃ x, x ≠ 0 ∧ A *ᵥ x = lam • x := by
  rw [leftSpectrum_def, Matrix.mem_quatLeftSpectrum_iff]; simp

theorem mem_leftSpectrum_iff_isLeftEigenpair [Fintype n] {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]} :
    lam ∈ leftSpectrum A ↔ ∃ x, IsLeftEigenpair A lam x := by
  rw [leftSpectrum_def, Matrix.mem_quatLeftSpectrum_iff]; simp_rw [isLeftEigenpair_def]

/-- Every square quaternion matrix on a nonempty finite index type has a nonempty left spectrum
(Wood's existence theorem). -/
theorem leftSpectrum_nonempty [Fintype n] [Nonempty n] (A : Matrix n n ℍ[ℝ]) :
    (leftSpectrum A).Nonempty := PaperLib.Matrix.nonempty_quatLeftSpectrum A

/-- Every square quaternion matrix on a nonempty finite index type admits at least one left
eigenpair. -/
theorem exists_isLeftEigenpair [Fintype n] [Nonempty n] (A : Matrix n n ℍ[ℝ]) :
    ∃ lam x, IsLeftEigenpair A lam x := PaperLib.Matrix.exists_isQuatLeftEigenpair A

/-- Right-scaling gauge freedom: if $(\lambda, x)$ is a left eigenpair of $A$ and
$q \in \mathbb{H}^\times$, then $(\lambda, x q)$ is also a left eigenpair of $A$. -/
theorem IsLeftEigenpair.op_smul [Fintype n] {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]} {x : n → ℍ[ℝ]}
    (h : IsLeftEigenpair A lam x) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    IsLeftEigenpair A lam (MulOpposite.op q • x) :=
  Matrix.IsQuatLeftEigenpair.op_smul h hq

/-- Uniqueness of the left eigenvalue for a fixed nonzero eigenvector: if $A x = \lambda x$ and
$A x = \mu x$ with $x \neq 0$, then $\lambda = \mu$. -/
theorem IsLeftEigenpair.eq_of_vec [Fintype n] {A : Matrix n n ℍ[ℝ]} {lam mu : ℍ[ℝ]}
    {x : n → ℍ[ℝ]} (hlam : IsLeftEigenpair A lam x) (hmu : IsLeftEigenpair A mu x) : lam = mu :=
  Matrix.IsQuatLeftEigenpair.eq_of_vec hlam hmu

/-- Every left eigenvalue of $A$ is bounded in norm by the spectral norm $\|A\|_2$. -/
theorem norm_le_quatSpectralNorm_of_mem_leftSpectrum [Fintype n] {A : Matrix n n ℍ[ℝ]}
    {lam : ℍ[ℝ]} (hlam : lam ∈ leftSpectrum A) : ‖lam‖ ≤ A.quatSpectralNorm :=
  Matrix.norm_le_quatSpectralNorm_of_mem_quatLeftSpectrum hlam

/-- The left spectrum $\sigma_\ell(A)$ is closed in $\mathbb{H}$. -/
theorem isClosed_leftSpectrum [Fintype n] (A : Matrix n n ℍ[ℝ]) : IsClosed (leftSpectrum A) :=
  A.isClosed_quatLeftSpectrum

/-- The left spectrum $\sigma_\ell(A)$ is compact in $\mathbb{H}$. -/
theorem isCompact_leftSpectrum [Fintype n] (A : Matrix n n ℍ[ℝ]) : IsCompact (leftSpectrum A) :=
  A.isCompact_quatLeftSpectrum

/-- Under the isometric coordinate identification $\mathbb{H} \simeq \mathbb{R}^4$, the image of
the left spectrum $\sigma_\ell(A)$ is compact in Euclidean $4$-space. -/
theorem isCompact_image_quatCoordEquiv_leftSpectrum [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    IsCompact (quatCoordEquiv '' leftSpectrum A) :=
  (isCompact_leftSpectrum A).image quatCoordEquiv.continuous

/-- Real scalar shifts translate the left spectrum:
$\sigma_\ell(A + \alpha I) = \sigma_\ell(A) + \alpha$ for $\alpha \in \mathbb{R}$. -/
theorem leftSpectrum_add_real_smul_one [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ])
    (α : ℝ) :
    leftSpectrum (A + α • (1 : Matrix n n ℍ[ℝ])) = (· + (α : ℍ[ℝ])) '' leftSpectrum A :=
  Matrix.quatLeftSpectrum_add_real_smul_one A α

/-- Nonzero real scalar multiplication scales the left spectrum:
$\sigma_\ell(\beta A) = \beta\,\sigma_\ell(A)$ for $\beta \in \mathbb{R} \setminus \{0\}$. -/
theorem leftSpectrum_real_smul [Fintype n] (A : Matrix n n ℍ[ℝ]) {β : ℝ} (hβ : β ≠ 0) :
    leftSpectrum (β • A) = (β • ·) '' leftSpectrum A :=
  Matrix.quatLeftSpectrum_real_smul A hβ

/-- Real similarity invariance: conjugating $A$ by an invertible real matrix
$S \in \mathrm{GL}_n(\mathbb{R})$ preserves $\sigma_\ell(A)$. -/
theorem leftSpectrum_conj_real_units [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ])
    (S : (Matrix n n ℝ)ˣ) :
    leftSpectrum
        (((S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe) * A * (S.1.map Quaternion.coe)) =
      leftSpectrum A :=
  Matrix.quatLeftSpectrum_conj_real_units A S

/-- Failure of general quaternionic similarity invariance: there exist a $2 \times 2$ quaternion
matrix $A$ and an invertible quaternion matrix $S$ such that
$\sigma_\ell(S^{-1} A S) \neq \sigma_\ell(A)$. -/
theorem exists_leftSpectrum_conj_units_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (S : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ),
      leftSpectrum (((S⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ).1) * A * S.1) ≠ leftSpectrum A :=
  Matrix.exists_quatLeftSpectrum_conj_units_ne

/-- The left spectrum of a diagonal quaternion matrix equals the set of its diagonal entries. -/
@[simp, grind =] theorem leftSpectrum_diagonal [Fintype n] [DecidableEq n] (d : n → ℍ[ℝ]) :
    leftSpectrum (Matrix.diagonal d) = Set.range d := Matrix.quatLeftSpectrum_diagonal d

/-- Every left eigenvalue of an upper-triangular quaternion matrix lies among its diagonal
entries. -/
theorem leftSpectrum_subset_range_diag_of_upperTriangular [Fintype n] [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.BlockTriangular id) : leftSpectrum A ⊆ Set.range A.diag :=
  Matrix.quatLeftSpectrum_subset_range_diag_of_upperTriangular hA

/-- The left spectrum of an upper-triangular quaternion matrix equals the set of its diagonal
entries. -/
theorem leftSpectrum_eq_range_diag_of_upperTriangular [Fintype n] [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.BlockTriangular id) : leftSpectrum A = Set.range A.diag :=
  Matrix.quatLeftSpectrum_eq_range_diag_of_upperTriangular hA

/-- Every left eigenvalue of a lower-triangular quaternion matrix lies among its diagonal
entries. -/
theorem leftSpectrum_subset_range_diag_of_lowerTriangular [Fintype n] [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.BlockTriangular OrderDual.toDual) :
    leftSpectrum A ⊆ Set.range A.diag :=
  Matrix.quatLeftSpectrum_subset_range_diag_of_lowerTriangular hA

/-- The left spectrum of a lower-triangular quaternion matrix equals the set of its diagonal
entries. -/
theorem leftSpectrum_eq_range_diag_of_lowerTriangular [Fintype n] [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.BlockTriangular OrderDual.toDual) :
    leftSpectrum A = Set.range A.diag :=
  Matrix.quatLeftSpectrum_eq_range_diag_of_lowerTriangular hA

end LeftSpectrumBasic

/-! ### The zero eigenvalue: singularity and geometric multiplicity -/

section ZeroEigenvalue

variable {n : Type*}

/-- Zero is a left eigenvalue of $A$ if and only if the right kernel $\ker(A)$ is nontrivial. -/
theorem zero_mem_leftSpectrum_iff_rightKer_ne_bot [Fintype n] {A : Matrix n n ℍ[ℝ]} :
    (0 : ℍ[ℝ]) ∈ leftSpectrum A ↔ rightKer A ≠ ⊥ := by
  rw [mem_leftSpectrum_iff, rightKer_ne_bot_iff]; simp

/-- Zero is a right eigenvalue of $A$ if and only if the right kernel $\ker(A)$ is
nontrivial. -/
theorem zero_mem_quatRightSpectrum_iff_rightKer_ne_bot [Fintype n] {A : Matrix n n ℍ[ℝ]} :
    (0 : ℍ[ℝ]) ∈ A.quatRightSpectrum ↔ rightKer A ≠ ⊥ := by
  rw [Matrix.mem_quatRightSpectrum_iff, rightKer_ne_bot_iff]; simp

/-- Zero is a left eigenvalue of $A$ if and only if zero is a right eigenvalue of $A$. -/
theorem zero_mem_leftSpectrum_iff_zero_mem_quatRightSpectrum [Fintype n] {A : Matrix n n ℍ[ℝ]} :
    (0 : ℍ[ℝ]) ∈ leftSpectrum A ↔ (0 : ℍ[ℝ]) ∈ A.quatRightSpectrum := by
  rw [zero_mem_leftSpectrum_iff_rightKer_ne_bot, zero_mem_quatRightSpectrum_iff_rightKer_ne_bot]

/-- Zero is a left eigenvalue of $A$ if and only if $A$ is singular over $\mathbb{H}$. -/
theorem zero_mem_leftSpectrum_iff_not_isUnit [Fintype n] [DecidableEq n] {A : Matrix n n ℍ[ℝ]} :
    (0 : ℍ[ℝ]) ∈ leftSpectrum A ↔ ¬ IsUnit A := Matrix.zero_mem_quatLeftSpectrum_iff

/-- Zero is a right eigenvalue of $A$ if and only if $A$ is singular over $\mathbb{H}$. -/
theorem zero_mem_quatRightSpectrum_iff_not_isUnit [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} : (0 : ℍ[ℝ]) ∈ A.quatRightSpectrum ↔ ¬ IsUnit A :=
  Matrix.zero_mem_quatRightSpectrum_iff

/-- The right kernel $\ker(A)$ is nontrivial if and only if $A$ is singular over
$\mathbb{H}$. -/
theorem rightKer_ne_bot_iff_not_isUnit [Fintype n] [DecidableEq n] {A : Matrix n n ℍ[ℝ]} :
    rightKer A ≠ ⊥ ↔ ¬ IsUnit A := by
  rw [← zero_mem_leftSpectrum_iff_rightKer_ne_bot, zero_mem_leftSpectrum_iff_not_isUnit]

/-- Four-way equivalence characterizing singularity at $\lambda = 0$:
$0 \in \sigma_\ell(A)$, $0 \in \sigma_r(A)$, $\ker(A) \neq \{0\}$, and non-invertibility of
$A$. -/
theorem zero_singularity_iff [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    ((0 : ℍ[ℝ]) ∈ leftSpectrum A ↔ (0 : ℍ[ℝ]) ∈ A.quatRightSpectrum) ∧
      ((0 : ℍ[ℝ]) ∈ A.quatRightSpectrum ↔ rightKer A ≠ ⊥) ∧
      (rightKer A ≠ ⊥ ↔ ¬ IsUnit A) :=
  ⟨zero_mem_leftSpectrum_iff_zero_mem_quatRightSpectrum,
    zero_mem_quatRightSpectrum_iff_rightKer_ne_bot, rightKer_ne_bot_iff_not_isUnit⟩

/-- `List.TFAE` form of the four-way equivalence at $\lambda = 0$: $0 \in \sigma_\ell(A)$,
$0 \in \sigma_r(A)$, $\ker(A) \neq \{0\}$, and $\neg\,\mathrm{IsUnit}(A)$ are equivalent. -/
theorem zero_left_right_singularity_tfae [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    List.TFAE [(0 : ℍ[ℝ]) ∈ leftSpectrum A, (0 : ℍ[ℝ]) ∈ A.quatRightSpectrum,
      rightKer A ≠ ⊥, ¬ IsUnit A] := by
  tfae_have 1 ↔ 3 := zero_mem_leftSpectrum_iff_rightKer_ne_bot
  tfae_have 2 ↔ 3 := zero_mem_quatRightSpectrum_iff_rightKer_ne_bot
  tfae_have 3 ↔ 4 := rightKer_ne_bot_iff_not_isUnit
  tfae_finish

private def opPiEquivLocal (n : Type*) : (n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ]ᵐᵒᵖ) where
  toFun x k := MulOpposite.op (x k)
  map_add' x y := by funext k; simp
  map_smul' r x := by
    funext k
    rw [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul, MulOpposite.op_unop,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
  invFun y k := MulOpposite.unop (y k)
  left_inv x := by funext k; simp
  right_inv y := by funext k; simp

/-- Zero lies in $\sigma_\ell(A)$ if and only if the right nullity
$m = \dim_{\mathbb{H}^{\mathrm{op}}} \ker(A)$ is strictly positive. -/
theorem zero_mem_leftSpectrum_iff_finrank_rightKer_pos [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    (0 : ℍ[ℝ]) ∈ leftSpectrum A ↔ 0 < Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer A) := by
  have hfin_pi : Module.Finite ℍ[ℝ]ᵐᵒᵖ (n → ℍ[ℝ]) :=
    Module.Finite.equiv (opPiEquivLocal n).symm
  rw [zero_mem_leftSpectrum_iff_rightKer_ne_bot, Module.finrank_pos_iff,
    Submodule.nontrivial_iff_ne_bot]

/-- At $\lambda = 0$, the geometric eigenspace $\ker(A - 0 \cdot I)$ coincides in right
quaternionic dimension with $\ker(A)$. -/
theorem finrank_rightKer_sub_diagonal_zero [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer (A - Matrix.diagonal fun _ ↦ (0 : ℍ[ℝ]))) =
      Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer A) := by
  rw [Matrix.diagonal_zero, sub_zero]

/-- Geometric multiplicity of the zero left eigenvalue: for
$m = \dim_{\mathbb{H}^{\mathrm{op}}} \ker(A)$, one has
$m = |n| - \mathrm{rank}_{\mathrm{col,right}}(A)$, $0 \in \sigma_\ell(A) \iff m > 0$,
$\dim_{\mathbb{H}^{\mathrm{op}}} \ker(A - 0 \cdot I) = m$, and
$\dim_{\mathbb{R}} \ker(\rho(A)) = 4 m$. -/
theorem zero_left_geom_multiplicity [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    let m := Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer A)
    m = Fintype.card n - colRightRank A ∧
      ((0 : ℍ[ℝ]) ∈ leftSpectrum A ↔ 0 < m) ∧
      Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer (A - Matrix.diagonal fun _ ↦ (0 : ℍ[ℝ]))) = m ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (realEmbed A))) = 4 * m :=
  ⟨finrank_rightKer_eq_card_sub_colRightRank A,
    zero_mem_leftSpectrum_iff_finrank_rightKer_pos A,
    finrank_rightKer_sub_diagonal_zero A, finrank_ker_realEmbed A⟩

end ZeroEigenvalue

/-! ### Algebraic reductions and four-variable determinantal polynomial elimination -/

section DeterminantalElimination

variable {n : Type*}

/-- Non-invertibility characterization of $\sigma_\ell(A)$: $\lambda \in \sigma_\ell(A)$ if and
only if $A - \lambda I$ is singular over $\mathbb{H}$. -/
theorem mem_leftSpectrum_iff_not_isUnit [Fintype n] [DecidableEq n] {A : Matrix n n ℍ[ℝ]}
    {lam : ℍ[ℝ]} : lam ∈ leftSpectrum A ↔ ¬ IsUnit (A - Matrix.diagonal fun _ ↦ lam) :=
  Matrix.mem_quatLeftSpectrum_iff_not_isUnit

/-- Real-embedding non-invertibility characterization of $\sigma_\ell(A)$:
$\lambda \in \sigma_\ell(A)$ if and only if $\rho(A - \lambda I)$ is singular over
$\mathbb{R}$. -/
theorem mem_leftSpectrum_iff_not_isUnit_realEmbed [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]} :
    lam ∈ leftSpectrum A ↔ ¬ IsUnit (realEmbed (A - Matrix.diagonal fun _ ↦ lam)) := by
  rw [mem_leftSpectrum_iff_not_isUnit, isUnit_realEmbed_iff]

/-- Real determinantal characterization of $\sigma_\ell(A)$: $\lambda \in \sigma_\ell(A)$ if and
only if $\det(\rho(A - \lambda I)) = 0$. -/
theorem mem_leftSpectrum_iff_det_realEmbed_eq_zero [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]} :
    lam ∈ leftSpectrum A ↔ (realEmbed (A - Matrix.diagonal fun _ ↦ lam)).det = 0 := by
  rw [leftSpectrum_def, realEmbed_def, Matrix.mem_quatLeftSpectrum_iff_det_quatToReal_eq_zero]

/-- Block-entry formula for $\rho(A - \lambda I) = \rho(A) - I_n \otimes L(\lambda)$:
off-diagonal blocks equal $L(A_{r,s})$, while diagonal blocks equal
$L(A_{r,r}) - L(\lambda)$. -/
theorem realEmbed_sub_diagonal_block [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ])
    (a : Fin 4) (r : n) (b : Fin 4) (s : n) :
    realEmbed (A - Matrix.diagonal fun _ ↦ lam) (a, r) (b, s) =
      leftMulReal (A r s) a b - if r = s then leftMulReal lam a b else 0 := by
  rw [realEmbed_sub, Matrix.sub_apply, realEmbed_block, realEmbed_block]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs]

/-- When the spectral shift $\alpha \in \mathbb{R}$ is real, $L(\alpha) = \alpha I_4$ and
$\rho(A - \alpha I) = \rho(A) - \alpha I_{4n}$ reduces to an ordinary scalar shift. -/
theorem realEmbed_sub_real_diagonal [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (α : ℝ) :
    realEmbed (A - Matrix.diagonal fun _ ↦ (α : ℍ[ℝ])) = realEmbed A - α • 1 := by
  have hdiag : (Matrix.diagonal fun _ : n ↦ (α : ℍ[ℝ])) = α • (1 : Matrix n n ℍ[ℝ]) :=
    Matrix.ext fun r s ↦ by
      by_cases hrs : r = s
      · subst hrs; simp [Matrix.one_apply_eq, Algebra.smul_def]
      · simp [hrs, Matrix.one_apply_ne hrs]
  rw [realEmbed_sub, hdiag, realEmbed_smul_one]

/-- Symbolic $4 \times 4$ left-multiplication matrix $L(X_0 + X_1 \mathbf{i} + X_2 \mathbf{j} +
X_3 \mathbf{k})$ over $\mathbb{R}[X_0, X_1, X_2, X_3]$. -/
noncomputable def leftMulMvPoly : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ) :=
  !![MvPolynomial.X 0, -MvPolynomial.X 1, -MvPolynomial.X 2, -MvPolynomial.X 3;
     MvPolynomial.X 1,  MvPolynomial.X 0, -MvPolynomial.X 3,  MvPolynomial.X 2;
     MvPolynomial.X 2,  MvPolynomial.X 3,  MvPolynomial.X 0, -MvPolynomial.X 1;
     MvPolynomial.X 3, -MvPolynomial.X 2,  MvPolynomial.X 1,  MvPolynomial.X 0]

theorem leftMulMvPoly_def :
    leftMulMvPoly =
      !![MvPolynomial.X 0, -MvPolynomial.X 1, -MvPolynomial.X 2, -MvPolynomial.X 3;
         MvPolynomial.X 1,  MvPolynomial.X 0, -MvPolynomial.X 3,  MvPolynomial.X 2;
         MvPolynomial.X 2,  MvPolynomial.X 3,  MvPolynomial.X 0, -MvPolynomial.X 1;
         MvPolynomial.X 3, -MvPolynomial.X 2,  MvPolynomial.X 1,  MvPolynomial.X 0] := (rfl)

private theorem aeval_leftMulMvPoly (lam : ℍ[ℝ]) (a b : Fin 4) :
    MvPolynomial.aeval (quatToVec4 lam) (leftMulMvPoly a b) = leftMulReal lam a b := by
  rw [leftMulReal_eq_matrix]; fin_cases a <;> fin_cases b <;> simp [leftMulMvPoly]

private theorem totalDegree_leftMulMvPoly_le (a b : Fin 4) :
    (leftMulMvPoly a b).totalDegree ≤ 1 := by
  fin_cases a <;> fin_cases b <;>
    simp [leftMulMvPoly, MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]

/-- Symbolic $(4n) \times (4n)$ matrix $\rho(A) - I_n \otimes L(X)$ with entries in
$\mathbb{R}[X_0, X_1, X_2, X_3]$ depending affinely on the four real coordinates of
$\lambda$. -/
noncomputable def detElimMatrix [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    Matrix (Fin 4 × n) (Fin 4 × n) (MvPolynomial (Fin 4) ℝ) :=
  Matrix.of fun p q ↦
    MvPolynomial.C (leftMulReal (A p.2 q.2) p.1 q.1) -
      if p.2 = q.2 then leftMulMvPoly p.1 q.1 else 0

theorem detElimMatrix_def [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    detElimMatrix A =
      Matrix.of fun p q ↦
        MvPolynomial.C (leftMulReal (A p.2 q.2) p.1 q.1) -
          if p.2 = q.2 then leftMulMvPoly p.1 q.1 else 0 := (rfl)

@[simp, grind =] theorem detElimMatrix_apply [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (a : Fin 4)
    (r : n) (b : Fin 4) (s : n) :
    detElimMatrix A (a, r) (b, s) =
      MvPolynomial.C (leftMulReal (A r s) a b) -
        if r = s then leftMulMvPoly a b else 0 := (rfl)

private theorem totalDegree_detElimMatrix_apply_le [DecidableEq n] (A : Matrix n n ℍ[ℝ])
    (p q : Fin 4 × n) : (detElimMatrix A p q).totalDegree ≤ 1 := by
  rcases p with ⟨a, r⟩; rcases q with ⟨b, s⟩
  rw [detElimMatrix_apply, sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  rw [MvPolynomial.totalDegree_neg]
  split_ifs
  · exact totalDegree_leftMulMvPoly_le a b
  · simp

/-- Four-variable real determinantal elimination polynomial
$P(\lambda_r, \lambda_i, \lambda_j, \lambda_k) = \det(\rho(A) - I_n \otimes L(\lambda))$ in
$\mathbb{R}[X_0, X_1, X_2, X_3]$. -/
noncomputable def detElimPoly [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    MvPolynomial (Fin 4) ℝ := (detElimMatrix A).det

theorem detElimPoly_def [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    detElimPoly A = (detElimMatrix A).det := (rfl)

/-- Evaluating `detElimPoly A` at the four real coordinates of $\lambda \in \mathbb{H}$ recovers
$\det(\rho(A - \lambda I))$. -/
@[simp, grind =] theorem aeval_detElimPoly [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ])
    (lam : ℍ[ℝ]) :
    MvPolynomial.aeval (quatToVec4 lam) (detElimPoly A) =
      (realEmbed (A - Matrix.diagonal fun _ ↦ lam)).det := by
  let φ : MvPolynomial (Fin 4) ℝ →+* ℝ := (MvPolynomial.aeval (quatToVec4 lam)).toRingHom
  change φ (detElimMatrix A).det = _
  rw [RingHom.map_det]; congr 1; ext ⟨a, r⟩ ⟨b, s⟩
  have hC : φ (MvPolynomial.C (leftMulReal (A r s) a b)) = leftMulReal (A r s) a b :=
    MvPolynomial.aeval_C _ _
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, detElimMatrix_apply, map_sub, hC,
    realEmbed_sub_diagonal_block]
  congr 1; split_ifs
  · exact aeval_leftMulMvPoly lam a b
  · simp

/-- Algebraic elimination characterization of $\sigma_\ell(A)$: $\lambda \in \sigma_\ell(A)$ if
and only if $P(\lambda_r, \lambda_i, \lambda_j, \lambda_k) = 0$. -/
theorem mem_leftSpectrum_iff_aeval_detElimPoly_eq_zero [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]} :
    lam ∈ leftSpectrum A ↔ MvPolynomial.aeval (quatToVec4 lam) (detElimPoly A) = 0 := by
  rw [aeval_detElimPoly, mem_leftSpectrum_iff_det_realEmbed_eq_zero]

/-- Because every entry of $\rho(A) - I_n \otimes L(\lambda)$ is affine linear in
$(\lambda_r, \lambda_i, \lambda_j, \lambda_k)$, the determinantal elimination polynomial
`detElimPoly A` has total degree at most $4 |n|$. -/
theorem totalDegree_detElimPoly_le [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    (detElimPoly A).totalDegree ≤ 4 * Fintype.card n := by
  rw [detElimPoly_def, Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hsign :
      (Equiv.Perm.sign σ • ∏ p : Fin 4 × n, detElimMatrix A (σ p) p).totalDegree ≤
        (∏ p : Fin 4 × n, detElimMatrix A (σ p) p).totalDegree := by
    rw [Units.smul_def]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      simp [hσ, MvPolynomial.totalDegree_neg]
  refine hsign.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc ∑ p : Fin 4 × n, (detElimMatrix A (σ p) p).totalDegree
      ≤ ∑ _p : Fin 4 × n, 1 :=
        Finset.sum_le_sum fun p _ ↦ totalDegree_detElimMatrix_apply_le A (σ p) p
    _ = Fintype.card (Fin 4 × n) := by simp
    _ = 4 * Fintype.card n := by rw [Fintype.card_prod, Fintype.card_fin]

end DeterminantalElimination

/-! ### Residual certificates and scale-aware normalization -/

section ResidualCertificates

variable {n : Type*}

/-- Eigenpair residual $\mathrm{res}(A, \lambda, v) = \|A v - \lambda v\|_2$ measuring the
Euclidean norm of the eigenpair defect $A v - \lambda v \in \mathbb{H}^n$. -/
noncomputable def eigenpairResidual [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ])
    (v : n → ℍ[ℝ]) : ℝ := quatVecNorm (A *ᵥ v - lam • v)

theorem eigenpairResidual_def [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) (v : n → ℍ[ℝ]) :
    eigenpairResidual A lam v = quatVecNorm (A *ᵥ v - lam • v) := (rfl)
theorem eigenpairResidual_nonneg [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ])
    (v : n → ℍ[ℝ]) : 0 ≤ eigenpairResidual A lam v := quatVecNorm_nonneg _
@[simp, grind =] theorem eigenpairResidual_zero_vec [Fintype n] (A : Matrix n n ℍ[ℝ])
    (lam : ℍ[ℝ]) : eigenpairResidual A lam 0 = 0 := by simp [eigenpairResidual_def]

@[simp, grind =] theorem eigenpairResidual_eq_zero_iff [Fintype n] {A : Matrix n n ℍ[ℝ]}
    {lam : ℍ[ℝ]} {v : n → ℍ[ℝ]} : eigenpairResidual A lam v = 0 ↔ A *ᵥ v = lam • v := by
  rw [eigenpairResidual_def, quatVecNorm_eq_zero_iff, sub_eq_zero]

@[simp, grind =] theorem eigenpairResidual_op_smul [Fintype n] (A : Matrix n n ℍ[ℝ])
    (lam q : ℍ[ℝ]) (v : n → ℍ[ℝ]) :
    eigenpairResidual A lam (MulOpposite.op q • v) = eigenpairResidual A lam v * ‖q‖ := by
  have hcomm : lam • (MulOpposite.op q • v) = MulOpposite.op q • (lam • v) :=
    funext fun i ↦ by simp [MulOpposite.smul_eq_mul_unop, mul_assoc]
  rw [eigenpairResidual_def, mulVec_op_smul, hcomm, ← smul_sub, quatVecNorm_op_smul,
    ← eigenpairResidual_def]

theorem eigenpairResidual_eq_sub_diagonal_mulVec [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) (v : n → ℍ[ℝ]) :
    eigenpairResidual A lam v = quatVecNorm ((A - Matrix.diagonal fun _ ↦ lam) *ᵥ v) := by
  have hdiag : (Matrix.diagonal fun _ : n ↦ lam) *ᵥ v = lam • v :=
    funext fun i ↦ by simp [Matrix.mulVec_diagonal]
  rw [eigenpairResidual_def, Matrix.sub_mulVec, hdiag]

theorem isLeftEigenpair_iff_eigenpairResidual_eq_zero [Fintype n] {A : Matrix n n ℍ[ℝ]}
    {lam : ℍ[ℝ]} {v : n → ℍ[ℝ]} :
    IsLeftEigenpair A lam v ↔ v ≠ 0 ∧ eigenpairResidual A lam v = 0 := by
  rw [isLeftEigenpair_iff, eigenpairResidual_eq_zero_iff]

/-- Minimal (eigenvalue-only) residual
$\mathrm{res}_{\min}(A, \lambda) = \inf_{\|x\|_2 = 1} \|A x - \lambda x\|_2$. -/
noncomputable def minResidual [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) : ℝ :=
  sInf ((fun x ↦ eigenpairResidual A lam x) '' {x : n → ℍ[ℝ] | quatVecNorm x = 1})

theorem minResidual_def [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) :
    minResidual A lam =
      sInf ((fun x ↦ eigenpairResidual A lam x) '' {x : n → ℍ[ℝ] | quatVecNorm x = 1}) := (rfl)

theorem minResidual_nonneg [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) :
    0 ≤ minResidual A lam := by
  rw [minResidual_def]
  refine Real.sInf_nonneg ?_; rintro _ ⟨x, -, rfl⟩; exact eigenpairResidual_nonneg A lam x

/-- For every unit vector $v \in \mathbb{H}^n$ ($\|v\|_2 = 1$), the minimal residual bounds the
eigenpair residual from below:
$\mathrm{res}_{\min}(A, \lambda) \le \mathrm{res}(A, \lambda, v)$. -/
theorem minResidual_le_eigenpairResidual [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ])
    {v : n → ℍ[ℝ]} (hv : quatVecNorm v = 1) :
    minResidual A lam ≤ eigenpairResidual A lam v := by
  rw [minResidual_def]
  refine csInf_le ⟨0, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨x, -, rfl⟩; exact eigenpairResidual_nonneg A lam x

/-- On a nonempty finite index type, the minimal residual $\mathrm{res}_{\min}(A, \lambda)$
coincides with the quaternionic smallest singular value $\sigma_{\min}(A - \lambda I)$. -/
theorem minResidual_eq_quatMinSingularValue [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) :
    minResidual A lam = (A - Matrix.diagonal fun _ ↦ lam).quatMinSingularValue := by
  rw [minResidual_def, Matrix.quatMinSingularValue_eq_sInf]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, quatVecNorm_def,
    eigenpairResidual_eq_sub_diagonal_mulVec]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, hr.symm⟩, fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, hr.symm⟩⟩

/-- Attainment of the minimal residual on the unit sphere: on a nonempty finite index type,
there exists $v \in \mathbb{H}^n$ with $\|v\|_2 = 1$ and
$\mathrm{res}(A, \lambda, v) = \mathrm{res}_{\min}(A, \lambda)$. -/
theorem exists_unit_eigenpairResidual_eq_minResidual [Fintype n] [Nonempty n]
    (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) :
    ∃ v : n → ℍ[ℝ], quatVecNorm v = 1 ∧ eigenpairResidual A lam v = minResidual A lam := by
  classical
  obtain ⟨v, hv, hAv⟩ :=
    Matrix.exists_norm_mulVec_eq_quatMinSingularValue (A - Matrix.diagonal fun _ ↦ lam)
  refine ⟨v, by rwa [quatVecNorm_def], ?_⟩
  rw [eigenpairResidual_eq_sub_diagonal_mulVec, quatVecNorm_def, hAv,
    minResidual_eq_quatMinSingularValue]

/-- Minimal-residual test for left eigenvalues: on a nonempty finite index type,
$\lambda \in \sigma_\ell(A)$ if and only if $\mathrm{res}_{\min}(A, \lambda) = 0$. -/
theorem mem_leftSpectrum_iff_minResidual_eq_zero [Fintype n] [Nonempty n]
    {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]} :
    lam ∈ leftSpectrum A ↔ minResidual A lam = 0 := by
  classical
  rw [mem_leftSpectrum_iff_not_isUnit, minResidual_eq_quatMinSingularValue,
    Matrix.quatMinSingularValue_eq_zero_iff_not_isUnit]

/-- Minimal-residual singularity test: on a nonempty finite index type,
$\mathrm{res}_{\min}(A, \lambda) = 0$ if and only if $A - \lambda I$ is singular over
$\mathbb{H}$. -/
theorem minResidual_eq_zero_iff_not_isUnit [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]} :
    minResidual A lam = 0 ↔ ¬ IsUnit (A - Matrix.diagonal fun _ ↦ lam) := by
  rw [minResidual_eq_quatMinSingularValue, Matrix.quatMinSingularValue_eq_zero_iff_not_isUnit]

/-- Real-embedding singular-value representation of the minimal residual: on a nonempty finite
index type, $\mathrm{res}_{\min}(A, \lambda)$ equals the smallest singular value
$\sigma_{4|n| - 1}(\rho(A - \lambda I))$ of the $(4|n|) \times (4|n|)$ real block matrix
$\rho(A - \lambda I)$. -/
theorem minResidual_eq_realEmbed_singularValue [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) :
    minResidual A lam =
      (realEmbed (A - Matrix.diagonal fun _ ↦ lam)).toEuclideanLin.singularValues
        (4 * Fintype.card n - 1) := by
  set B : Matrix n n ℍ[ℝ] := A - Matrix.diagonal fun _ ↦ lam
  let T := (realEmbed B).toEuclideanLin
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4 × n)) = 4 * Fintype.card n := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]
  have hcard : 0 < Fintype.card n := Fintype.card_pos
  refine le_antisymm ?_ ?_
  · let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4 × n))) :=
      ⟨4 * Fintype.card n - 1, by omega⟩
    let w : EuclideanSpace ℝ (Fin 4 × n) := T.rightSingularBasis idx
    let v : n → ℍ[ℝ] := (rvecEquiv n).symm w.ofLp
    have hv : quatVecNorm v = 1 := by
      rw [← norm_toLp_rvec, LinearEquiv.apply_symm_apply]
      exact T.rightSingularBasis.norm_eq_one idx
    have hTw : T w = WithLp.toLp 2 (rvecEquiv n (B *ᵥ v)) := by
      rw [rvec_mulVec, LinearEquiv.apply_symm_apply]; rfl
    calc minResidual A lam
        ≤ eigenpairResidual A lam v := minResidual_le_eigenpairResidual A lam hv
      _ = ‖WithLp.toLp 2 (rvecEquiv n (B *ᵥ v))‖ := by
        rw [eigenpairResidual_eq_sub_diagonal_mulVec, norm_toLp_rvec]
      _ = ‖T w‖ := by rw [hTw]
      _ = T.singularValues (4 * Fintype.card n - 1) := T.norm_apply_rightSingularBasis idx
  · obtain ⟨v₀, hv₀, hres₀⟩ := exists_unit_eigenpairResidual_eq_minResidual A lam
    let z : EuclideanSpace ℝ (Fin 4 × n) := WithLp.toLp 2 (rvecEquiv n v₀)
    have hmem : z ∈ T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ 4 * Fintype.card n - 1} :=
      (OrthonormalBasis.mem_spanIndices_iff _).mpr fun i hi ↦
        (hi (show (i : ℕ) ≤ 4 * Fintype.card n - 1 by
          have hiLt : (i : ℕ) < 4 * Fintype.card n := hfin ▸ i.isLt; omega)).elim
    have hle := T.singularValues_mul_norm_le_norm_apply hmem
    have hz : ‖z‖ = 1 := by rw [norm_toLp_rvec, hv₀]
    have hTz : T z = WithLp.toLp 2 (rvecEquiv n (B *ᵥ v₀)) := by rw [rvec_mulVec]; rfl
    rwa [hz, mul_one, hTz, norm_toLp_rvec, ← eigenpairResidual_eq_sub_diagonal_mulVec, hres₀]
      at hle

/-- Robust matrix scale $s(A) = \max\{1, \|A\|_2\}$ used for scale-aware residual
normalization. -/
noncomputable def robustMatrixScale [Fintype n] (A : Matrix n n ℍ[ℝ]) : ℝ :=
  max 1 A.quatSpectralNorm

theorem robustMatrixScale_def [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    robustMatrixScale A = max 1 A.quatSpectralNorm := (rfl)
theorem one_le_robustMatrixScale [Fintype n] (A : Matrix n n ℍ[ℝ]) : 1 ≤ robustMatrixScale A :=
  le_max_left 1 A.quatSpectralNorm
theorem quatSpectralNorm_le_robustMatrixScale [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    A.quatSpectralNorm ≤ robustMatrixScale A := le_max_right 1 A.quatSpectralNorm
theorem robustMatrixScale_pos [Fintype n] (A : Matrix n n ℍ[ℝ]) : 0 < robustMatrixScale A :=
  lt_of_lt_of_le zero_lt_one (one_le_robustMatrixScale A)
theorem robustMatrixScale_ne_zero [Fintype n] (A : Matrix n n ℍ[ℝ]) : robustMatrixScale A ≠ 0 :=
  (robustMatrixScale_pos A).ne'

/-- Scale-normalized minimal residual
$\mathrm{res}_{\min}^{\mathrm{rel}}(A, \lambda) = \mathrm{res}_{\min}(A, \lambda) / s(A)$. -/
noncomputable def relMinResidual [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) : ℝ :=
  minResidual A lam / robustMatrixScale A

theorem relMinResidual_def [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) :
    relMinResidual A lam = minResidual A lam / robustMatrixScale A := (rfl)
theorem relMinResidual_nonneg [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) :
    0 ≤ relMinResidual A lam :=
  div_nonneg (minResidual_nonneg A lam) (robustMatrixScale_pos A).le

/-- Because $s(A) \ge 1$, the relative minimal residual never exceeds the unnormalized minimal
residual. -/
theorem relMinResidual_le_minResidual [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) :
    relMinResidual A lam ≤ minResidual A lam :=
  div_le_self (minResidual_nonneg A lam) (one_le_robustMatrixScale A)

/-- On a nonempty finite index type, $\lambda \in \sigma_\ell(A)$ if and only if the relative
minimal residual $\mathrm{res}_{\min}^{\mathrm{rel}}(A, \lambda)$ vanishes. -/
theorem mem_leftSpectrum_iff_relMinResidual_eq_zero [Fintype n] [Nonempty n]
    {A : Matrix n n ℍ[ℝ]} {lam : ℍ[ℝ]} :
    lam ∈ leftSpectrum A ↔ relMinResidual A lam = 0 := by
  rw [relMinResidual_def, div_eq_zero_iff, or_iff_left (robustMatrixScale_ne_zero A),
    mem_leftSpectrum_iff_minResidual_eq_zero]

end ResidualCertificates

/-! ### Contrast with right eigenvalues and quaternionic similarity classes -/

section RightSpectrumContrast

/-- Quaternionic similarity (conjugacy) class
$[\mu] = \{s^{-1} \mu s : s \in \mathbb{H}^\times\}$ of a quaternion $\mu \in \mathbb{H}$. -/
def quatSimilarityClass (μ : ℍ[ℝ]) : Set ℍ[ℝ] := {ν | ∃ s : ℍ[ℝ], s ≠ 0 ∧ ν = s⁻¹ * μ * s}

theorem quatSimilarityClass_def (μ : ℍ[ℝ]) :
    quatSimilarityClass μ = {ν | ∃ s : ℍ[ℝ], s ≠ 0 ∧ ν = s⁻¹ * μ * s} := (rfl)
@[simp, grind =] theorem mem_quatSimilarityClass_iff {μ ν : ℍ[ℝ]} :
    ν ∈ quatSimilarityClass μ ↔ ∃ s : ℍ[ℝ], s ≠ 0 ∧ ν = s⁻¹ * μ * s := Iff.rfl
theorem mem_quatSimilarityClass_self (μ : ℍ[ℝ]) : μ ∈ quatSimilarityClass μ :=
  ⟨1, one_ne_zero, by simp⟩

private theorem re_mul_comm_quat (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by simp; ring

private theorem quat_conj_re {s : ℍ[ℝ]} (hs : s ≠ 0) (μ : ℍ[ℝ]) : (s⁻¹ * μ * s).re = μ.re := by
  calc (s⁻¹ * μ * s).re = (s * (s⁻¹ * μ)).re := re_mul_comm_quat (s⁻¹ * μ) s
    _ = ((s * s⁻¹) * μ).re := by rw [mul_assoc]
    _ = μ.re := by rw [mul_inv_cancel₀ hs, one_mul]

private theorem quat_conj_coe {s : ℍ[ℝ]} (hs : s ≠ 0) (r : ℝ) :
    s⁻¹ * (r : ℍ[ℝ]) * s = (r : ℍ[ℝ]) := by
  have hcomm : (r : ℍ[ℝ]) * s = s * (r : ℍ[ℝ]) := by
    rw [← Quaternion.algebraMap_def, Algebra.commutes]
  calc s⁻¹ * (r : ℍ[ℝ]) * s = s⁻¹ * ((r : ℍ[ℝ]) * s) := mul_assoc _ _ _
    _ = s⁻¹ * (s * (r : ℍ[ℝ])) := by rw [hcomm]
    _ = (s⁻¹ * s) * (r : ℍ[ℝ]) := (mul_assoc _ _ _).symm
    _ = (r : ℍ[ℝ]) := by rw [inv_mul_cancel₀ hs, one_mul]

private theorem quat_conj_im {s : ℍ[ℝ]} (hs : s ≠ 0) (μ : ℍ[ℝ]) :
    (s⁻¹ * μ * s).im = s⁻¹ * μ.im * s := by
  have hdecomp : s⁻¹ * μ * s = (μ.re : ℍ[ℝ]) + s⁻¹ * μ.im * s := by
    conv_lhs => rw [← Quaternion.re_add_im μ]
    rw [mul_add, add_mul, quat_conj_coe hs]
  rw [← Quaternion.sub_re_self (s⁻¹ * μ * s), quat_conj_re hs μ, hdecomp, add_sub_cancel_left]

private theorem pure_im_mul_self {u : ℍ[ℝ]} (hu : u.re = 0) :
    u * u = -((‖u‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  have hnsq : ‖u‖ ^ 2 = u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 := by
    have h1 : Quaternion.normSq u = ‖u‖ * ‖u‖ := Quaternion.normSq_eq_norm_mul_self u
    rw [Quaternion.normSq_def', hu] at h1
    linarith [sq (‖u‖), sq u.imI, sq u.imJ, sq u.imK]
  rw [hnsq]; ext <;> simp [hu, sq] <;> ring

private theorem exists_conj_of_pure_im_eq_norm {u v : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0)
    (hnorm : ‖v‖ = ‖u‖) : ∃ s : ℍ[ℝ], s ≠ 0 ∧ v = s⁻¹ * u * s := by
  have hsq : u * u = v * v := by rw [pure_im_mul_self hu, pure_im_mul_self hv, hnorm]
  by_cases hsum : u + v ≠ 0
  · refine ⟨u + v, hsum, ?_⟩
    have hcomm : u * (u + v) = (u + v) * v := by rw [mul_add, hsq, add_mul, add_comm]
    calc v = (u + v)⁻¹ * ((u + v) * v) := by rw [← mul_assoc, inv_mul_cancel₀ hsum, one_mul]
      _ = (u + v)⁻¹ * (u * (u + v)) := by rw [hcomm]
      _ = (u + v)⁻¹ * u * (u + v) := (mul_assoc _ _ _).symm
  · push Not at hsum
    have hv_neg : v = -u := eq_neg_of_add_eq_zero_right hsum
    subst hv_neg
    by_cases hij : u.imI ≠ 0 ∨ u.imJ ≠ 0
    · let s : ℍ[ℝ] := ⟨0, u.imJ, -u.imI, 0⟩
      have hs : s ≠ 0 := fun h0 ↦ hij.elim
        (fun hi ↦ hi (neg_eq_zero.mp (congr_arg QuaternionAlgebra.imJ h0)))
        (fun hj ↦ hj (congr_arg QuaternionAlgebra.imI h0))
      have hanti : u * s = s * (-u) := by ext <;> simp [s, hu] <;> ring
      refine ⟨s, hs, ?_⟩
      calc -u = s⁻¹ * (s * (-u)) := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
        _ = s⁻¹ * (u * s) := by rw [hanti]
        _ = s⁻¹ * u * s := (mul_assoc _ _ _).symm
    · push Not at hij
      rcases hij with ⟨hi, hj⟩
      let s : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
      have hs : s ≠ 0 := fun h0 ↦ one_ne_zero (congr_arg QuaternionAlgebra.imI h0)
      have hanti : u * s = s * (-u) := by ext <;> simp [s, hu, hi, hj]
      refine ⟨s, hs, ?_⟩
      calc -u = s⁻¹ * (s * (-u)) := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
        _ = s⁻¹ * (u * s) := by rw [hanti]
        _ = s⁻¹ * u * s := (mul_assoc _ _ _).symm

/-- Two-sphere characterization of quaternionic similarity classes: $\nu \in [\mu]$ if and only
if $\mathrm{Re}(\nu) = \mathrm{Re}(\mu)$ and $\|\mathrm{Im}(\nu)\| = \|\mathrm{Im}(\mu)\|$. -/
theorem quatSimilarityClass_eq_re_and_norm_im (μ : ℍ[ℝ]) :
    quatSimilarityClass μ = {ν : ℍ[ℝ] | ν.re = μ.re ∧ ‖ν.im‖ = ‖μ.im‖} := by
  ext ν; simp only [mem_quatSimilarityClass_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨quat_conj_re hs μ, ?_⟩
    have hs_norm : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    rw [quat_conj_im hs μ, norm_mul, norm_mul, norm_inv]
    calc ‖s‖⁻¹ * ‖μ.im‖ * ‖s‖ = (‖s‖⁻¹ * ‖s‖) * ‖μ.im‖ := by ring
      _ = ‖μ.im‖ := by rw [inv_mul_cancel₀ hs_norm, one_mul]
  · rintro ⟨hre, hnorm⟩
    obtain ⟨s, hs, him⟩ :=
      exists_conj_of_pure_im_eq_norm (Quaternion.re_im μ) (Quaternion.re_im ν) hnorm
    refine ⟨s, hs, ?_⟩
    calc ν = (ν.re : ℍ[ℝ]) + ν.im := (Quaternion.re_add_im ν).symm
      _ = s⁻¹ * (μ.re : ℍ[ℝ]) * s + s⁻¹ * μ.im * s := by rw [hre, quat_conj_coe hs, him]
      _ = s⁻¹ * ((μ.re : ℍ[ℝ]) + μ.im) * s := by rw [mul_add, add_mul]
      _ = s⁻¹ * μ * s := by rw [Quaternion.re_add_im]

/-- A real quaternion ($\mathrm{Im}(\mu) = 0$) has singleton similarity class
$[\mu] = \{\mu\}$. -/
theorem quatSimilarityClass_of_im_eq_zero {μ : ℍ[ℝ]} (hμ : μ.im = 0) :
    quatSimilarityClass μ = {μ} := by
  ext ν; rw [quatSimilarityClass_eq_re_and_norm_im]
  simp only [Set.mem_ofPred_eq, hμ, norm_zero, norm_eq_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨hre, him⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, hμ⟩⟩
  calc ν = (ν.re : ℍ[ℝ]) + ν.im := (Quaternion.re_add_im ν).symm
    _ = (μ.re : ℍ[ℝ]) + μ.im := by rw [hre, him, hμ]
    _ = μ := Quaternion.re_add_im μ

/-- The similarity class $[\mu]$ reduces to the singleton $\{\mu\}$ if and only if
$\mathrm{Im}(\mu) = 0$. -/
theorem quatSimilarityClass_eq_singleton_iff {μ : ℍ[ℝ]} :
    quatSimilarityClass μ = {μ} ↔ μ.im = 0 := by
  refine ⟨fun h ↦ ?_, quatSimilarityClass_of_im_eq_zero⟩
  let ν : ℍ[ℝ] := (μ.re : ℍ[ℝ]) - μ.im
  have hν_im : ν.im = -μ.im := by ext <;> simp [ν]
  have hν_mem : ν ∈ quatSimilarityClass μ := by
    rw [quatSimilarityClass_eq_re_and_norm_im]; exact ⟨by simp [ν], by rw [hν_im, norm_neg]⟩
  rw [h, Set.mem_singleton_iff] at hν_mem
  have him_eq : -μ.im = μ.im := hν_im ▸ congr_arg Quaternion.im hν_mem
  have htwo : (2 : ℝ) • μ.im = 0 := by rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr him_eq
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Right spectra are closed under quaternion conjugacy: if $\mu \in \sigma_r(A)$, then
$[\mu] \subseteq \sigma_r(A)$. -/
theorem quatRightSpectrum_conj_subset {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ]} {μ : ℍ[ℝ]}
    (hμ : μ ∈ A.quatRightSpectrum) : quatSimilarityClass μ ⊆ A.quatRightSpectrum := by
  obtain ⟨y, hy⟩ := Matrix.mem_quatRightSpectrum_iff.mp hμ
  rintro _ ⟨s, hs, rfl⟩
  exact Matrix.mem_quatRightSpectrum_iff.mpr
    ⟨MulOpposite.op s • y, Matrix.IsQuatRightEigenpair.op_smul_conj hy hs⟩

/-- Unlike $\sigma_\ell(A)$, the right spectrum $\sigma_r(A)$ is invariant under arbitrary
quaternionic matrix similarity $A \mapsto S^{-1} A S$ for $S \in (M_n(\mathbb{H}))^\times$. -/
theorem quatRightSpectrum_conj_units {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (S : (Matrix n n ℍ[ℝ])ˣ) :
    (((S⁻¹ : (Matrix n n ℍ[ℝ])ˣ).1) * A * S.1).quatRightSpectrum = A.quatRightSpectrum := by
  ext μ; simp only [Matrix.mem_quatRightSpectrum_iff, Matrix.isQuatRightEigenpair_iff]
  refine ⟨fun ⟨y, hy0, hy⟩ ↦ ⟨S.1 *ᵥ y, ?_, ?_⟩,
    fun ⟨x, hx0, hx⟩ ↦ ⟨(S⁻¹ : (Matrix n n ℍ[ℝ])ˣ).1 *ᵥ x, ?_, ?_⟩⟩
  · exact fun h0 ↦ hy0 (by
      rw [← Matrix.one_mulVec y, ← Units.inv_mul S, ← Matrix.mulVec_mulVec, h0,
        Matrix.mulVec_zero])
  · calc A *ᵥ (S.1 *ᵥ y)
        = (S.1 * (S⁻¹ : (Matrix n n ℍ[ℝ])ˣ).1) *ᵥ (A *ᵥ (S.1 *ᵥ y)) := by
            rw [Units.mul_inv, Matrix.one_mulVec]
      _ = S.1 *ᵥ ((((S⁻¹ : (Matrix n n ℍ[ℝ])ˣ).1) * A * S.1) *ᵥ y) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = MulOpposite.op μ • (S.1 *ᵥ y) := by rw [hy, mulVec_op_smul]
  · exact fun h0 ↦ hx0 (by
      rw [← Matrix.one_mulVec x, ← Units.mul_inv S, ← Matrix.mulVec_mulVec, h0,
        Matrix.mulVec_zero])
  · set Q : Matrix n n ℍ[ℝ] := (S⁻¹ : (Matrix n n ℍ[ℝ])ˣ).1
    calc (Q * A * S.1) *ᵥ (Q *ᵥ x)
        = Q *ᵥ (A *ᵥ ((S.1 * Q) *ᵥ x)) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = MulOpposite.op μ • (Q *ᵥ x) := by
            rw [Units.mul_inv, Matrix.one_mulVec, hx, mulVec_op_smul]

/-- For a $1 \times 1$ quaternion matrix $A = [q]$, the left spectrum is the singleton
$\{q\}$. -/
theorem leftSpectrum_fin_one (q : ℍ[ℝ]) :
    leftSpectrum (Matrix.of fun _ _ : Fin 1 ↦ q) = {q} := by
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ q) = Matrix.diagonal fun _ : Fin 1 ↦ q :=
    Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
  rw [hdiag, leftSpectrum_diagonal]; ext μ; simp

/-- For a $1 \times 1$ quaternion matrix $A = [q]$, the right spectrum is the full similarity
class $[q]$. -/
theorem quatRightSpectrum_fin_one (q : ℍ[ℝ]) :
    (Matrix.of fun _ _ : Fin 1 ↦ q).quatRightSpectrum = quatSimilarityClass q := by
  refine Set.Subset.antisymm ?_ ?_
  · intro μ hμ
    obtain ⟨y, hy⟩ := Matrix.mem_quatRightSpectrum_iff.mp hμ
    rcases Matrix.isQuatRightEigenpair_iff.mp hy with ⟨hy0, hy⟩
    have hy0' : y 0 ≠ 0 := fun h0 ↦ hy0 (funext fun i ↦ by fin_cases i; exact h0)
    have h0 := congr_fun hy 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at h0
    refine ⟨y 0, hy0', ?_⟩
    calc μ = (y 0)⁻¹ * (y 0 * μ) := by rw [← mul_assoc, inv_mul_cancel₀ hy0', one_mul]
      _ = (y 0)⁻¹ * (q * y 0) := by rw [← h0]
      _ = (y 0)⁻¹ * q * y 0 := (mul_assoc _ _ _).symm
  · refine quatRightSpectrum_conj_subset (Matrix.mem_quatRightSpectrum_iff.mpr
      ⟨fun _ ↦ 1, Matrix.isQuatRightEigenpair_iff.mpr ⟨fun h0 ↦ one_ne_zero (congr_fun h0 0),
        funext fun i ↦ by fin_cases i; simp [Matrix.mulVec, dotProduct,
          MulOpposite.smul_eq_mul_unop]⟩⟩)

/-- Minimal $1 \times 1$ contrast between left and right quaternionic spectra: for
$A = [q] \in M_1(\mathbb{H})$, $\sigma_\ell(A) = \{q\}$ whereas $\sigma_r(A) = [q]$. -/
theorem leftSpectrum_and_quatRightSpectrum_fin_one (q : ℍ[ℝ]) :
    leftSpectrum (Matrix.of fun _ _ : Fin 1 ↦ q) = {q} ∧
      (Matrix.of fun _ _ : Fin 1 ↦ q).quatRightSpectrum = quatSimilarityClass q :=
  ⟨leftSpectrum_fin_one q, quatRightSpectrum_fin_one q⟩

end RightSpectrumContrast

end Papers.arxiv_2603_00018
