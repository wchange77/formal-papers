module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Baran, Ronny Bergmann, "A geometric perspective of state estimation using Kalman filters",
arXiv:2506.01086 (v1), https://arxiv.org/abs/2506.01086v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.LDL
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2506_01086.ManifoldFoundations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parallel Transport of Covariance Matrices (`arXiv:2506.01086v1`)

Formalization of Appendix B ("Parallel transport of covariance matrices", lines 887–954) of
Mateusz Baran and Ronny Bergmann, *A geometric perspective of state estimation using Kalman filters*
(`arXiv:2506.01086v1`, `content.tex`), verified in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Christoffel contraction, Section II.A bridge, and rank-2 tensor transport ODE (Eqs. (2),
  (34)–(35))**:
  - `Papers.arxiv_2506_01086.christoffelContract`,
    `Papers.arxiv_2506_01086.christoffelMapOfSymbols`,
    `Papers.arxiv_2506_01086.tensorTransportRHS`,
    `Papers.arxiv_2506_01086.IsGeodesicCoord`,
    `Papers.arxiv_2506_01086.IsVectorParallelTransport`,
    `Papers.arxiv_2506_01086.IsTensorParallelTransport`,
    `isParallelTransportODE_iff_isGeodesicCoord_and_isVectorParallelTransport`.
- **Gronwall uniqueness and symmetry preservation along parallel transport (Appendix B, line 916)**:
  - `Papers.arxiv_2506_01086.tensorTransportRHS_transpose`,
    `Papers.arxiv_2506_01086.isSymm_tensorTransportRHS`,
    `Papers.arxiv_2506_01086.eq_of_isTensorParallelTransport`,
    `Papers.arxiv_2506_01086.isSymm_of_isTensorParallelTransport`.
- **Real spectral decomposition, derivative identity, and transport characterization (Eqs.
  (36)–(40))**:
  - `Papers.arxiv_2506_01086.eigenTensorSum`,
    `Papers.arxiv_2506_01086.isSymm_eigenTensorSum`,
    `Papers.arxiv_2506_01086.posSemidef_eigenTensorSum`,
    `Papers.arxiv_2506_01086.posDef_eigenTensorSum`,
    `Papers.arxiv_2506_01086.exists_eigenTensorSum_eq_of_isSymm`,
    `Papers.arxiv_2506_01086.hasDerivWithinAt_eigenTensorSum`,
    `Papers.arxiv_2506_01086.isTensorParallelTransport_eigenTensorSum_of_deriv_eq_zero`,
    `Papers.arxiv_2506_01086.isTensorParallelTransport_eigenTensorSum_of_const`,
    `Papers.arxiv_2506_01086.eq_eigenTensorSum_of_isTensorParallelTransport`,
    `Papers.arxiv_2506_01086.eigenTensorSum_eq_zero_iff`,
    `Papers.arxiv_2506_01086.isTensorParallelTransport_eigenTensorSum_iff`,
    `Papers.arxiv_2506_01086.isTensorParallelTransport_eigenTensorSum_Icc_iff`.
- **Non-diagonal `2 × 2` intended-domain witness**:
  - `Papers.arxiv_2506_01086.witnessGamma2`,
    `Papers.arxiv_2506_01086.witnessPos2`,
    `Papers.arxiv_2506_01086.witnessVel2`,
    `Papers.arxiv_2506_01086.witnessEigenval2`,
    `Papers.arxiv_2506_01086.witnessEigenvec2`,
    `Papers.arxiv_2506_01086.witnessCov2`,
    `Papers.arxiv_2506_01086.witness_isParallelTransportODE`,
    `Papers.arxiv_2506_01086.witness_isTensorParallelTransport`,
    `Papers.arxiv_2506_01086.witness_eq_eigenTensorSum`,
    `Papers.arxiv_2506_01086.witness_isSymm`.

## Source correspondence

`content.tex`:
- Appendix B, Eq. (34) (lines 895–912): `christoffelContract`, `tensorTransportRHS`,
  `IsGeodesicCoord`, `IsTensorParallelTransport`.
- Appendix B, real eigendecomposition & symmetry preservation (lines 914–917):
  `exists_eigenTensorSum_eq_of_isSymm`, `tensorTransportRHS_transpose`,
  `eq_of_isTensorParallelTransport`, `isSymm_of_isTensorParallelTransport`.
- Appendix B, Eqs. (35)–(40) and Section II.A Eq. (2) bridge (lines 918–954): `eigenTensorSum`,
  `christoffelMapOfSymbols`, `IsVectorParallelTransport`,
  `isParallelTransportODE_iff_isGeodesicCoord_and_isVectorParallelTransport`,
  `hasDerivWithinAt_eigenTensorSum`, `isTensorParallelTransport_eigenTensorSum_of_deriv_eq_zero`,
  `eq_eigenTensorSum_of_isTensorParallelTransport`, `isTensorParallelTransport_eigenTensorSum_iff`.
-/

public section

namespace Papers.arxiv_2506_01086

open scoped Matrix

section Definitions

/-- Coordinate Christoffel bilinear contraction `Γ(p, X, Y)^i = ∑_{k,l} Γ^i_{kl}(p) X^k Y^l` in a
local chart of a `d`-dimensional manifold with affine connection. -/
def christoffelContract {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X Y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ∑ k : Fin d, ∑ l : Fin d, Γ p i k l * X k * Y l

/-- Definitional expansion of `christoffelContract`. -/
theorem christoffelContract_def {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X Y : Fin d → ℝ) :
    christoffelContract Γ p X Y = fun i ↦ ∑ k : Fin d, ∑ l : Fin d, Γ p i k l * X k * Y l := by
  delta christoffelContract
  rfl

/-- Coordinate entry formula for `christoffelContract`. -/
@[simp]
theorem christoffelContract_apply {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X Y : Fin d → ℝ) (i : Fin d) :
    christoffelContract Γ p X Y i = ∑ k : Fin d, ∑ l : Fin d, Γ p i k l * X k * Y l := by
  delta christoffelContract
  rfl

/-- Bilinear `ChristoffelMap d` induced by coordinate Christoffel symbols `Γ^i_{kl}(p)`. -/
def christoffelMapOfSymbols {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) :
    ChristoffelMap d :=
  fun p ↦
    LinearMap.mk₂ ℝ (christoffelContract Γ p)
      (fun X₁ X₂ Y ↦ by
        ext i
        simp only [christoffelContract_apply, Pi.add_apply, add_mul, mul_add,
          Finset.sum_add_distrib])
      (fun c X Y ↦ by
        ext i
        simp only [christoffelContract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring)
      (fun X Y₁ Y₂ ↦ by
        ext i
        simp only [christoffelContract_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c X Y ↦ by
        ext i
        simp only [christoffelContract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring)

/-- Evaluation of `christoffelMapOfSymbols Γ p X Y` agrees with `christoffelContract Γ p X Y`. -/
@[simp]
theorem christoffelMapOfSymbols_apply {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X Y : Fin d → ℝ) :
    christoffelMapOfSymbols Γ p X Y = christoffelContract Γ p X Y := by
  rw [christoffelMapOfSymbols, LinearMap.mk₂_apply]

/-- Right-hand side `-∑_{k,l} Γ^i_{kl}(p) X^k A^{lj} - ∑_{k,l} Γ^j_{kl}(p) X^k A^{il}` of the
parallel transport ODE for a rank-2 contravariant tensor `A` along `X` at `p`. -/
def tensorTransportRHS {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    -∑ k : Fin d, ∑ l : Fin d, Γ p i k l * X k * A l j -
      ∑ k : Fin d, ∑ l : Fin d, Γ p j k l * X k * A i l

/-- Definitional expansion of `tensorTransportRHS`. -/
theorem tensorTransportRHS_def {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    tensorTransportRHS Γ p X A =
      Matrix.of fun i j ↦
        -∑ k : Fin d, ∑ l : Fin d, Γ p i k l * X k * A l j -
          ∑ k : Fin d, ∑ l : Fin d, Γ p j k l * X k * A i l := by
  rw [tensorTransportRHS]

/-- Entry `(i, j)` of `tensorTransportRHS Γ p X A`. -/
@[simp]
theorem tensorTransportRHS_apply {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    tensorTransportRHS Γ p X A i j =
      -∑ k : Fin d, ∑ l : Fin d, Γ p i k l * X k * A l j -
        ∑ k : Fin d, ∑ l : Fin d, Γ p j k l * X k * A i l := by
  rw [tensorTransportRHS, Matrix.of_apply]

/-- Coordinate geodesic equations `dp/dt = X` and `dX^i/dt = -∑_{k,l} Γ^i_{kl}(p) X^k X^l` along
a subset `I ⊆ ℝ`. -/
def IsGeodesicCoord {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : ℝ → Fin d → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivWithinAt p (X t) I t ∧
      HasDerivWithinAt X (fun i ↦ -∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * X t l) I t

/-- Definitional expansion of `IsGeodesicCoord`. -/
theorem isGeodesicCoord_def {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : ℝ → Fin d → ℝ) (I : Set ℝ) :
    IsGeodesicCoord Γ p X I =
      (∀ t ∈ I,
        HasDerivWithinAt p (X t) I t ∧
          HasDerivWithinAt X
            (fun i ↦ -∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * X t l) I t) := by
  rw [IsGeodesicCoord]

/-- Characterization of `IsGeodesicCoord`. -/
@[simp]
theorem isGeodesicCoord_iff {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : ℝ → Fin d → ℝ) (I : Set ℝ) :
    IsGeodesicCoord Γ p X I ↔
      ∀ t ∈ I,
        HasDerivWithinAt p (X t) I t ∧
          HasDerivWithinAt X
            (fun i ↦ -∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * X t l) I t := by
  rw [IsGeodesicCoord]

/-- Parallel transport ODE `dY^i/dt = -∑_{k,l} Γ^i_{kl}(p(t)) X^k(t) Y^l(t)` for a tangent
vector field `Y` along `(p, X)` on `I`. -/
def IsVectorParallelTransport {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X Y : ℝ → Fin d → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivWithinAt Y (fun i ↦ -∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * Y t l) I t

/-- Definitional expansion of `IsVectorParallelTransport`. -/
theorem isVectorParallelTransport_def {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X Y : ℝ → Fin d → ℝ) (I : Set ℝ) :
    IsVectorParallelTransport Γ p X Y I =
      (∀ t ∈ I,
        HasDerivWithinAt Y
          (fun i ↦ -∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * Y t l) I t) := by
  rw [IsVectorParallelTransport]

/-- Characterization of `IsVectorParallelTransport`. -/
@[simp]
theorem isVectorParallelTransport_iff {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X Y : ℝ → Fin d → ℝ) (I : Set ℝ) :
    IsVectorParallelTransport Γ p X Y I ↔
      ∀ t ∈ I,
        HasDerivWithinAt Y
          (fun i ↦ -∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * Y t l) I t := by
  rw [IsVectorParallelTransport]

/-- Bridge between Section II.A Eq. (2) (`IsParallelTransportODE`) and Appendix B Eqs. (34)
and (37): `Y` solves the coordinate parallel transport ODE along `(p, X)` under
`christoffelMapOfSymbols Γ` if and only if `(p, X)` solves the coordinate geodesic equations and
`Y` satisfies `IsVectorParallelTransport`. -/
theorem isParallelTransportODE_iff_isGeodesicCoord_and_isVectorParallelTransport {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) (p X Y : ℝ → Fin d → ℝ) (I : Set ℝ) :
    IsParallelTransportODE (christoffelMapOfSymbols Γ) p X Y I ↔
      IsGeodesicCoord Γ p X I ∧ IsVectorParallelTransport Γ p X Y I := by
  rw [isParallelTransportODE_def, isGeodesicCoord_iff, isVectorParallelTransport_iff]
  have hneg : ∀ (t : ℝ) (Z : ℝ → Fin d → ℝ),
      -christoffelMapOfSymbols Γ (p t) (X t) (Z t) =
        fun i ↦ -∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * Z t l := by
    intro t Z
    ext i
    simp only [Pi.neg_apply, christoffelMapOfSymbols_apply, christoffelContract_apply]
  simp only [hneg]
  exact ⟨fun h ↦ ⟨fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1⟩, fun t ht ↦ (h t ht).2.2⟩,
    fun ⟨hg, hv⟩ t ht ↦ ⟨(hg t ht).1, (hg t ht).2, hv t ht⟩⟩

/-- Parallel transport ODE `dA/dt = tensorTransportRHS Γ (p t) (X t) (A t)` for a rank-2
contravariant tensor `A` along `(p, X)` on `I`. -/
def IsTensorParallelTransport {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : ℝ → Fin d → ℝ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt A (tensorTransportRHS Γ (p t) (X t) (A t)) I t

/-- Definitional expansion of `IsTensorParallelTransport`. -/
theorem isTensorParallelTransport_def {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : ℝ → Fin d → ℝ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (I : Set ℝ) :
    IsTensorParallelTransport Γ p X A I =
      (∀ t ∈ I, HasDerivWithinAt A (tensorTransportRHS Γ (p t) (X t) (A t)) I t) := by
  rw [IsTensorParallelTransport]

/-- Characterization of `IsTensorParallelTransport`. -/
@[simp]
theorem isTensorParallelTransport_iff {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : ℝ → Fin d → ℝ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (I : Set ℝ) :
    IsTensorParallelTransport Γ p X A I ↔
      ∀ t ∈ I, HasDerivWithinAt A (tensorTransportRHS Γ (p t) (X t) (A t)) I t := by
  rw [IsTensorParallelTransport]

end Definitions

section SymmetryPreservation

/-- Additivity of `tensorTransportRHS` in the matrix argument. -/
theorem tensorTransportRHS_add {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    tensorTransportRHS Γ p X (A + B) =
      tensorTransportRHS Γ p X A + tensorTransportRHS Γ p X B := by
  ext i j
  simp only [tensorTransportRHS_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Subtraction compatibility of `tensorTransportRHS` in the matrix argument. -/
theorem tensorTransportRHS_sub {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    tensorTransportRHS Γ p X (A - B) =
      tensorTransportRHS Γ p X A - tensorTransportRHS Γ p X B := by
  ext i j
  simp only [tensorTransportRHS_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- `tensorTransportRHS` commutes with matrix transposition. -/
theorem tensorTransportRHS_transpose {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (tensorTransportRHS Γ p X A)ᵀ = tensorTransportRHS Γ p X Aᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, tensorTransportRHS_apply]
  ring

/-- `tensorTransportRHS` preserves symmetry of matrices. -/
theorem isSymm_tensorTransportRHS {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (tensorTransportRHS Γ p X A).IsSymm := by
  rw [Matrix.IsSymm, tensorTransportRHS_transpose, hA.eq]

private lemma hasDerivWithinAt_matrix_iff {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' : Matrix (Fin d) (Fin d) ℝ} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt A A' I t ↔
      ∀ i j : Fin d, HasDerivWithinAt (fun s ↦ A s i j) (A' i j) I t :=
  (hasDerivWithinAt_pi (φ := fun s (i : Fin d) (j : Fin d) ↦ A s i j)
    (φ' := fun (i : Fin d) (j : Fin d) ↦ A' i j)).trans
    (forall_congr' fun _ ↦ hasDerivWithinAt_pi)

private lemma hasDerivWithinAt_transpose {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' : Matrix (Fin d) (Fin d) ℝ} {I : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' I t) :
    HasDerivWithinAt (fun s ↦ (A s)ᵀ) A'ᵀ I t := by
  rw [hasDerivWithinAt_matrix_iff] at hA ⊢
  exact fun i j ↦ hA j i

private lemma hasDerivWithinAt_sub_matrix {d : ℕ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' B' : Matrix (Fin d) (Fin d) ℝ} {I : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' I t) (hB : HasDerivWithinAt B B' I t) :
    HasDerivWithinAt (fun s ↦ A s - B s) (A' - B') I t := by
  rw [hasDerivWithinAt_matrix_iff] at hA hB ⊢
  exact fun i j ↦ (hA i j).fun_sub (hB i j)

private lemma hasDerivWithinAt_frobeniusSq {d : ℕ} {D : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {D' : Matrix (Fin d) (Fin d) ℝ} {I : Set ℝ} {t : ℝ}
    (hD : HasDerivWithinAt D D' I t) :
    HasDerivWithinAt (fun s ↦ ∑ i : Fin d, ∑ j : Fin d, (D s i j) ^ 2)
      (∑ i : Fin d, ∑ j : Fin d, 2 * D t i j * D' i j) I t := by
  refine HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ ?_
  have hij : HasDerivWithinAt (fun s ↦ D s i j) (D' i j) I t :=
    hasDerivWithinAt_matrix_iff.mp hD i j
  have hsq : HasDerivWithinAt (fun s ↦ D s i j * D s i j)
      (D' i j * D t i j + D t i j * D' i j) I t := hij.fun_mul hij
  have heq_fn : (fun s ↦ (D s i j) ^ 2) = (fun s ↦ D s i j * D s i j) := by
    ext s
    exact sq (D s i j)
  have heq_val : 2 * D t i j * D' i j = D' i j * D t i j + D t i j * D' i j := by ring
  rw [heq_fn, heq_val]
  exact hsq

private lemma two_mul_neg_double_sum {d : ℕ} (c : ℝ) (f g : Fin d → Fin d → ℝ) :
    2 * c * (-∑ k : Fin d, ∑ l : Fin d, f k l - ∑ k : Fin d, ∑ l : Fin d, g k l) =
      ∑ k : Fin d, ∑ l : Fin d, (-(2 * c * f k l) + -(2 * c * g k l)) := by
  simp only [sub_eq_add_neg, mul_add, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]

private lemma two_mul_abs_mul_le_sq_add_sq (a b c B : ℝ) (hB : 0 ≤ B) (hc : |c| ≤ B) :
    2 * |a| * |c| * |b| ≤ B * (a ^ 2 + b ^ 2) := by
  have hab : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by
    have hsq : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs a, sq_abs b]
  have h1 : 2 * |a| * |c| * |b| ≤ 2 * |a| * B * |b| := by
    have hnn : 0 ≤ 2 * |a| * |b| := by positivity
    calc
      2 * |a| * |c| * |b| = (2 * |a| * |b|) * |c| := by ring
      _ ≤ (2 * |a| * |b|) * B := mul_le_mul_of_nonneg_left hc hnn
      _ = 2 * |a| * B * |b| := by ring
  calc
    2 * |a| * |c| * |b| ≤ 2 * |a| * B * |b| := h1
    _ = B * (2 * |a| * |b|) := by ring
    _ ≤ B * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left hab hB

private lemma frobenius_rhs_bound {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (p X : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hΓX : ∀ i k l : Fin d, |Γ p i k l * X k| ≤ B) :
    ∑ i : Fin d, ∑ j : Fin d, 2 * D i j * tensorTransportRHS Γ p X D i j ≤
      4 * (d : ℝ) ^ 2 * B * ∑ i : Fin d, ∑ j : Fin d, (D i j) ^ 2 := by
  have hterm : ∀ i j : Fin d,
      2 * D i j * tensorTransportRHS Γ p X D i j ≤
        B * ∑ k : Fin d, ∑ l : Fin d, (2 * (D i j) ^ 2 + (D l j) ^ 2 + (D i l) ^ 2) := by
    intro i j
    rw [tensorTransportRHS_apply, two_mul_neg_double_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hb1 : -(2 * D i j * (Γ p i k l * X k) * D l j) ≤ B * ((D i j) ^ 2 + (D l j) ^ 2) := by
      calc
        -(2 * D i j * (Γ p i k l * X k) * D l j) ≤
            |2 * D i j * (Γ p i k l * X k) * D l j| := neg_le_abs _
        _ = 2 * |D i j| * |Γ p i k l * X k| * |D l j| := by
            simp only [abs_mul, Nat.abs_ofNat]
        _ ≤ B * ((D i j) ^ 2 + (D l j) ^ 2) :=
            two_mul_abs_mul_le_sq_add_sq _ _ _ B hB (hΓX i k l)
    have hb2 : -(2 * D i j * (Γ p j k l * X k) * D i l) ≤ B * ((D i j) ^ 2 + (D i l) ^ 2) := by
      calc
        -(2 * D i j * (Γ p j k l * X k) * D i l) ≤
            |2 * D i j * (Γ p j k l * X k) * D i l| := neg_le_abs _
        _ = 2 * |D i j| * |Γ p j k l * X k| * |D i l| := by
            simp only [abs_mul, Nat.abs_ofNat]
        _ ≤ B * ((D i j) ^ 2 + (D i l) ^ 2) :=
            two_mul_abs_mul_le_sq_add_sq _ _ _ B hB (hΓX j k l)
    linarith
  have hsum_eq :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (2 * (D i j) ^ 2 + (D l j) ^ 2 + (D i l) ^ 2)) =
        4 * (d : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (D i j) ^ 2 := by
    have hs1 :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (D i j) ^ 2) =
          (d : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (D i j) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    have hs2 :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (D l j) ^ 2) =
          (d : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (D i j) ^ 2 := by
      calc
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (D l j) ^ 2) =
            ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d, (D l j) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d, (D l j) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (D l j) ^ 2 :=
          Finset.sum_comm
        _ = (d : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (D i j) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
    have hs3 :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (D i l) ^ 2) =
          (d : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (D i j) ^ 2 := by
      calc
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (D i l) ^ 2) =
            ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d, (D i l) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d, (D i l) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = (d : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (D i j) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  calc
    ∑ i : Fin d, ∑ j : Fin d, 2 * D i j * tensorTransportRHS Γ p X D i j ≤
        ∑ i : Fin d, ∑ j : Fin d,
          B * ∑ k : Fin d, ∑ l : Fin d, (2 * (D i j) ^ 2 + (D l j) ^ 2 + (D i l) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = B * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (2 * (D i j) ^ 2 + (D l j) ^ 2 + (D i l) ^ 2) := by
      simp only [Finset.mul_sum]
    _ = 4 * (d : ℝ) ^ 2 * B * ∑ i : Fin d, ∑ j : Fin d, (D i j) ^ 2 := by
      rw [hsum_eq]
      ring

/-- Gronwall uniqueness for the rank-2 parallel transport ODE on `[0, 1]`: two solutions `A` and
`B` along the same trajectory `(p, X)` with continuous Christoffel coefficients and velocity
that agree at `t = 0` coincide on all of `[0, 1]`. -/
theorem eq_of_isTensorParallelTransport {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {p X : ℝ → Fin d → ℝ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hΓ : ContinuousOn (fun t ↦ Γ (p t)) (Set.Icc 0 1))
    (hX : ContinuousOn X (Set.Icc 0 1))
    (hA : IsTensorParallelTransport Γ p X A (Set.Icc 0 1))
    (hB : IsTensorParallelTransport Γ p X B (Set.Icc 0 1))
    (h0 : A 0 = B 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, A t = B t := by
  let coeff : ℝ → Fin d × Fin d × Fin d → ℝ :=
    fun t q ↦ Γ (p t) q.1 q.2.1 q.2.2 * X t q.2.1
  have hcoeff_cont : ContinuousOn coeff (Set.Icc 0 1) := by
    rw [continuousOn_pi]
    intro q
    have hΓ1 : ContinuousOn (fun t ↦ Γ (p t) q.1) (Set.Icc 0 1) :=
      (continuous_apply q.1).comp_continuousOn hΓ
    have hΓ2 : ContinuousOn (fun t ↦ Γ (p t) q.1 q.2.1) (Set.Icc 0 1) :=
      (continuous_apply q.2.1).comp_continuousOn hΓ1
    have hΓq : ContinuousOn (fun t ↦ Γ (p t) q.1 q.2.1 q.2.2) (Set.Icc 0 1) :=
      (continuous_apply q.2.2).comp_continuousOn hΓ2
    have hXq : ContinuousOn (fun t ↦ X t q.2.1) (Set.Icc 0 1) :=
      (continuous_apply q.2.1).comp_continuousOn hX
    exact hΓq.mul hXq
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoeff_cont
  let Bnd : ℝ := max M 0
  have hBnd : 0 ≤ Bnd := le_max_right M 0
  have hΓX : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i k l : Fin d, |Γ (p t) i k l * X t k| ≤ Bnd := by
    intro t ht i k l
    have hnorm : ‖coeff t (i, k, l)‖ ≤ ‖coeff t‖ := norm_le_pi_norm (coeff t) (i, k, l)
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans ((hM t ht).trans (le_max_left M 0))
  let D : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ A t - B t
  have hD_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt D (tensorTransportRHS Γ (p t) (X t) (D t)) (Set.Icc 0 1) t := by
    intro t ht
    simpa [D, tensorTransportRHS_sub] using hasDerivWithinAt_sub_matrix (hA t ht) (hB t ht)
  let E : ℝ → ℝ := fun t ↦ ∑ i : Fin d, ∑ j : Fin d, (D t i j) ^ 2
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt E
        (∑ i : Fin d, ∑ j : Fin d, 2 * D t i j * tensorTransportRHS Γ (p t) (X t) (D t) i j)
        (Set.Icc 0 1) t :=
    fun t ht ↦ hasDerivWithinAt_frobeniusSq (hD_deriv t ht)
  let C : ℝ := 4 * (d : ℝ) ^ 2 * Bnd
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * E t
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ
        (Real.exp (-C * t) * (-C) * E t +
          Real.exp (-C * t) *
            (∑ i : Fin d, ∑ j : Fin d,
              2 * D t i j * tensorTransportRHS Γ (p t) (X t) (D t) i j))
        (Set.Icc 0 1) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-C * s))
        (Real.exp (-C * t) * (-C)) (Set.Icc 0 1) t := by
      have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Set.Icc 0 1) t :=
        hasDerivWithinAt_id t (Set.Icc 0 1)
      have hlin : HasDerivWithinAt (fun s ↦ -C * s) (-C) (Set.Icc 0 1) t := by
        simpa using hid.const_mul (-C)
      exact hlin.exp
    exact hexp.fun_mul (hE_deriv t ht)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  have hφ_anti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ Real.exp (-C * t) * (-C) * E t +
        Real.exp (-C * t) *
          (∑ i : Fin d, ∑ j : Fin d,
            2 * D t i j * tensorTransportRHS Γ (p t) (X t) (D t) i j))
      (convex_Icc 0 1) hφ_cont ?_ ?_
    · intro t ht
      exact (hφ_deriv t (interior_subset ht)).mono interior_subset
    · intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have hbound := frobenius_rhs_bound Γ (p t) (X t) (D t) Bnd hBnd (hΓX t htIcc)
      have hexp_pos : 0 ≤ Real.exp (-C * t) := (Real.exp_pos _).le
      have hfac :
          Real.exp (-C * t) * (-C) * E t +
              Real.exp (-C * t) *
                (∑ i : Fin d, ∑ j : Fin d,
                  2 * D t i j * tensorTransportRHS Γ (p t) (X t) (D t) i j) =
            Real.exp (-C * t) *
              ((∑ i : Fin d, ∑ j : Fin d,
                  2 * D t i j * tensorTransportRHS Γ (p t) (X t) (D t) i j) - C * E t) := by
        ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos (sub_nonpos.mpr hbound)
  have hE0 : E 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp [D, h0]
  intro t ht
  have hφt_le : φ t ≤ φ 0 := hφ_anti ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hφ0 : φ 0 = 0 := by simp [φ, hE0]
  have hEt_nonneg : 0 ≤ E t :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hφt_nonneg : 0 ≤ φ t := mul_nonneg (Real.exp_pos _).le hEt_nonneg
  have hφt_zero : φ t = 0 := le_antisymm (hφt_le.trans_eq hφ0) hφt_nonneg
  have hEt_zero : E t = 0 := (mul_eq_zero.mp hφt_zero).resolve_left (Real.exp_ne_zero _)
  ext i j
  have hi : (∑ j' : Fin d, (D t i j') ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ sq_nonneg _).mp hEt_zero i (Finset.mem_univ i)
  have hij : (D t i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
  have hDij : D t i j = 0 := sq_eq_zero_iff.mp hij
  exact sub_eq_zero.mp hDij

/-- If the initial covariance matrix `A 0` is symmetric and `A` satisfies the rank-2 parallel
transport ODE on `[0, 1]` with continuous Christoffel coefficients and velocity, then `A t` is
symmetric for every `t ∈ [0, 1]`. -/
theorem isSymm_of_isTensorParallelTransport {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {p X : ℝ → Fin d → ℝ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hΓ : ContinuousOn (fun t ↦ Γ (p t)) (Set.Icc 0 1))
    (hX : ContinuousOn X (Set.Icc 0 1))
    (hA : IsTensorParallelTransport Γ p X A (Set.Icc 0 1))
    (hA0 : (A 0).IsSymm) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).IsSymm := by
  have hAT : IsTensorParallelTransport Γ p X (fun t ↦ (A t)ᵀ) (Set.Icc 0 1) := by
    intro t ht
    rw [← tensorTransportRHS_transpose]
    exact hasDerivWithinAt_transpose (hA t ht)
  intro t ht
  exact (eq_of_isTensorParallelTransport hΓ hX hA hAT hA0.eq.symm t ht).symm

end SymmetryPreservation

section SpectralTransport

/-- Spectral reconstruction `∑_{u=1}^d λ^u Y_u Y_uᵀ` of a symmetric rank-2 tensor from eigenvalues
`lam` and eigenvectors `Y` (Eq. (36)). -/
def eigenTensorSum {d : ℕ} (lam : Fin d → ℝ) (Y : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ u : Fin d, lam u • Matrix.vecMulVec (Y u) (Y u)

/-- Definitional expansion of `eigenTensorSum`. -/
theorem eigenTensorSum_def {d : ℕ} (lam : Fin d → ℝ) (Y : Fin d → Fin d → ℝ) :
    eigenTensorSum lam Y = ∑ u : Fin d, lam u • Matrix.vecMulVec (Y u) (Y u) := by
  rw [eigenTensorSum]

/-- Entry `(i, j)` of `eigenTensorSum lam Y`. -/
@[simp]
theorem eigenTensorSum_apply {d : ℕ} (lam : Fin d → ℝ) (Y : Fin d → Fin d → ℝ) (i j : Fin d) :
    eigenTensorSum lam Y i j = ∑ u : Fin d, lam u * Y u i * Y u j := by
  simp [eigenTensorSum, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Any spectral tensor sum `∑_u λ^u Y_u Y_uᵀ` is symmetric. -/
theorem isSymm_eigenTensorSum {d : ℕ} (lam : Fin d → ℝ) (Y : Fin d → Fin d → ℝ) :
    (eigenTensorSum lam Y).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp only [Matrix.transpose_apply, eigenTensorSum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private lemma isHermitian_eigenTensorSum {d : ℕ} (lam : Fin d → ℝ) (Y : Fin d → Fin d → ℝ) :
    (eigenTensorSum lam Y).IsHermitian := by
  ext i j
  simpa using congr_fun (congr_fun (isSymm_eigenTensorSum lam Y).eq i) j

private lemma eigenTensorSum_quadForm {d : ℕ} (lam : Fin d → ℝ) (Y : Fin d → Fin d → ℝ)
    (x : Fin d →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * eigenTensorSum lam Y i j * xj) =
      ∑ u : Fin d, lam u * (∑ i : Fin d, x i * Y u i) ^ 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hinner :
      (∑ i : Fin d, x.sum fun j xj ↦ star (x i) * eigenTensorSum lam Y i j * xj) =
        ∑ i : Fin d, ∑ j : Fin d, x i * (∑ u : Fin d, lam u * Y u i * Y u j) * x j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial, eigenTensorSum_apply]
  rw [hinner]
  calc
    (∑ i : Fin d, ∑ j : Fin d, x i * (∑ u : Fin d, lam u * Y u i * Y u j) * x j) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, lam u * (x i * Y u i) * (x j * Y u j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    _ = ∑ i : Fin d, ∑ u : Fin d, ∑ j : Fin d, lam u * (x i * Y u i) * (x j * Y u j) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ u : Fin d, ∑ i : Fin d, ∑ j : Fin d, lam u * (x i * Y u i) * (x j * Y u j) :=
      Finset.sum_comm
    _ = ∑ u : Fin d, lam u * (∑ i : Fin d, x i * Y u i) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [sq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- A spectral tensor sum with nonnegative weights `lam u ≥ 0` is positive semidefinite. -/
theorem posSemidef_eigenTensorSum {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ u : Fin d, 0 ≤ lam u)
    (Y : Fin d → Fin d → ℝ) :
    (eigenTensorSum lam Y).PosSemidef := by
  refine ⟨isHermitian_eigenTensorSum lam Y, fun x ↦ ?_⟩
  rw [eigenTensorSum_quadForm]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hlam u) (sq_nonneg _)

/-- A spectral tensor sum with strictly positive weights `lam u > 0` and linearly independent
vectors `Y` is positive definite. -/
theorem posDef_eigenTensorSum {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ u : Fin d, 0 < lam u)
    {Y : Fin d → Fin d → ℝ} (hli : LinearIndependent ℝ Y) :
    (eigenTensorSum lam Y).PosDef := by
  refine ⟨isHermitian_eigenTensorSum lam Y, fun x hx ↦ ?_⟩
  rw [eigenTensorSum_quadForm]
  refine Finset.sum_pos' (fun u _ ↦ mul_nonneg (hlam u).le (sq_nonneg _)) ?_
  by_contra! hall
  have horth : ∀ u : Fin d, ∑ i : Fin d, x i * Y u i = 0 := by
    intro u
    have hu := hall u (Finset.mem_univ u)
    have hsq : (∑ i : Fin d, x i * Y u i) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hu (hlam u)
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' Y hli (by simp)
  have hx0 : x = 0 := by
    ext i
    have hxi : Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) ∈
        Submodule.span ℝ (Set.range Y) := by
      have hspan : Submodule.span ℝ (Set.range Y) = ⊤ := by
        have hY : (b : Fin d → Fin d → ℝ) = Y :=
          coe_basisOfLinearIndependentOfCardEqFinrank' Y hli (by simp)
        rw [← hY]
        exact b.span_eq
      rw [hspan]
      exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxi
    obtain ⟨c, hc⟩ := hxi
    have hdot : (∑ j : Fin d, x j * Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) j) =
        ∑ u ∈ c.support, c u * ∑ j : Fin d, x j * Y u j := by
      rw [← hc]
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hzero : (∑ j : Fin d, x j * Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) j) = 0 := by
      simpa [horth] using hdot
    simpa [Pi.single_apply] using hzero
  exact hx hx0

/-- Real spectral decomposition (Appendix B, line 914): every symmetric real `d × d` matrix `A₀`
admits eigenvalues `lam : Fin d → ℝ` and an orthonormal (hence linearly independent) family of
eigenvectors `Y₀ : Fin d → Fin d → ℝ` such that `A₀ = ∑_u lam u • Y₀ u Y₀ uᵀ`. -/
theorem exists_eigenTensorSum_eq_of_isSymm {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℝ}
    (hA₀ : A₀.IsSymm) :
    ∃ (lam : Fin d → ℝ) (Y₀ : Fin d → Fin d → ℝ),
      LinearIndependent ℝ Y₀ ∧
      (∀ u v : Fin d, Y₀ u ⬝ᵥ Y₀ v = if u = v then 1 else 0) ∧
      A₀ = eigenTensorSum lam Y₀ := by
  have hH : A₀.IsHermitian := by
    ext i j
    simpa using congr_fun (congr_fun hA₀.eq i) j
  let b := hH.eigenvectorBasis
  refine ⟨hH.eigenvalues, fun u ↦ (b u).ofLp, ?_, ?_, ?_⟩
  · have hli_euclid : LinearIndependent ℝ (fun u ↦ b u) := b.orthonormal.linearIndependent
    let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
    exact hli_euclid.map' e (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin d →
      ℝ)).injective)
  · intro u v
    by_cases huv : u = v
    · subst huv
      have h1 : inner ℝ (b u) (b u) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 u, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      simpa using h1
    · have h0 : inner ℝ (b v) (b u) = 0 := b.orthonormal.2 (Ne.symm huv)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h0
      simpa [huv] using h0
  · ext i j
    have hspec := congr_fun (congr_fun hH.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply] at hspec
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hspec
    rw [hspec, eigenTensorSum_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring

/-- Derivative identity (Eqs. (37)–(40)) for the spectral sum `∑_u λ^u(t) Y_u(t) Y_u(t)ᵀ` when
each vector `Y_u` satisfies the vector parallel transport ODE along `(p, X)`. -/
theorem hasDerivWithinAt_eigenTensorSum {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {p X : ℝ → Fin d → ℝ} {lam dlam : ℝ → Fin d → ℝ}
    {Y : ℝ → Fin d → Fin d → ℝ} {I : Set ℝ} {t : ℝ}
    (hlam : ∀ u : Fin d, HasDerivWithinAt (fun s ↦ lam s u) (dlam t u) I t)
    (hY : ∀ u : Fin d, HasDerivWithinAt (fun s ↦ Y s u)
      (fun i ↦ -∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * Y t u l) I t) :
    HasDerivWithinAt (fun s ↦ eigenTensorSum (lam s) (Y s))
      (eigenTensorSum (dlam t) (Y t) +
        tensorTransportRHS Γ (p t) (X t) (eigenTensorSum (lam t) (Y t))) I t := by
  rw [hasDerivWithinAt_matrix_iff]
  intro i j
  simp only [eigenTensorSum_apply]
  have hsum :
      HasDerivWithinAt (fun s ↦ ∑ u : Fin d, lam s u * Y s u i * Y s u j)
        (∑ u : Fin d,
          ((dlam t u * Y t u i +
              lam t u * (-∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * Y t u l)) *
              Y t u j +
            lam t u * Y t u i *
              (-∑ k : Fin d, ∑ l : Fin d, Γ (p t) j k l * X t k * Y t u l))) I t := by
    refine HasDerivWithinAt.fun_sum fun u _ ↦ ?_
    have hYi : HasDerivWithinAt (fun s ↦ Y s u i)
        (-∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * Y t u l) I t :=
      hasDerivWithinAt_pi.mp (hY u) i
    have hYj : HasDerivWithinAt (fun s ↦ Y s u j)
        (-∑ k : Fin d, ∑ l : Fin d, Γ (p t) j k l * X t k * Y t u l) I t :=
      hasDerivWithinAt_pi.mp (hY u) j
    exact ((hlam u).fun_mul hYi).fun_mul hYj
  convert hsum using 1
  simp only [Matrix.add_apply, eigenTensorSum_apply, tensorTransportRHS_apply]
  have h1 :
      (∑ k : Fin d, ∑ l : Fin d, Γ (p t) i k l * X t k * ∑ u : Fin d, lam t u * Y t u l * Y t u j) =
        ∑ u : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          lam t u * (Γ (p t) i k l * X t k * Y t u l) * Y t u j := by
    calc
      (∑ k : Fin d, ∑ l : Fin d,
          Γ (p t) i k l * X t k * ∑ u : Fin d, lam t u * Y t u l * Y t u j) =
          ∑ k : Fin d, ∑ l : Fin d, ∑ u : Fin d,
            lam t u * (Γ (p t) i k l * X t k * Y t u l) * Y t u j := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun u _ ↦ ?_
        ring
      _ = ∑ k : Fin d, ∑ u : Fin d, ∑ l : Fin d,
            lam t u * (Γ (p t) i k l * X t k * Y t u l) * Y t u j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            lam t u * (Γ (p t) i k l * X t k * Y t u l) * Y t u j :=
        Finset.sum_comm
  have h2 :
      (∑ k : Fin d, ∑ l : Fin d, Γ (p t) j k l * X t k * ∑ u : Fin d, lam t u * Y t u i * Y t u l) =
        ∑ u : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          lam t u * Y t u i * (Γ (p t) j k l * X t k * Y t u l) := by
    calc
      (∑ k : Fin d, ∑ l : Fin d,
          Γ (p t) j k l * X t k * ∑ u : Fin d, lam t u * Y t u i * Y t u l) =
          ∑ k : Fin d, ∑ l : Fin d, ∑ u : Fin d,
            lam t u * Y t u i * (Γ (p t) j k l * X t k * Y t u l) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun u _ ↦ ?_
        ring
      _ = ∑ k : Fin d, ∑ u : Fin d, ∑ l : Fin d,
            lam t u * Y t u i * (Γ (p t) j k l * X t k * Y t u l) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            lam t u * Y t u i * (Γ (p t) j k l * X t k * Y t u l) :=
        Finset.sum_comm
  rw [h1, h2, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [sub_eq_add_neg, add_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  rw [add_assoc]

/-- If the eigenvalues have zero derivative (`dlam t u = 0`) and every eigenvector `Y · u` is
parallel transported along `(p, X)` on `I`, then `eigenTensorSum (lam t) (Y t)` is parallel
transported as a rank-2 contravariant tensor on `I`. -/
theorem isTensorParallelTransport_eigenTensorSum_of_deriv_eq_zero {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {p X : ℝ → Fin d → ℝ} {lam dlam : ℝ → Fin d → ℝ}
    {Y : ℝ → Fin d → Fin d → ℝ} {I : Set ℝ}
    (hlam : ∀ t ∈ I, ∀ u : Fin d, HasDerivWithinAt (fun s ↦ lam s u) (dlam t u) I t)
    (hdlam : ∀ t ∈ I, ∀ u : Fin d, dlam t u = 0)
    (hY : ∀ u : Fin d, IsVectorParallelTransport Γ p X (fun t ↦ Y t u) I) :
    IsTensorParallelTransport Γ p X (fun t ↦ eigenTensorSum (lam t) (Y t)) I := by
  intro t ht
  have hderiv := hasDerivWithinAt_eigenTensorSum (hlam t ht) (fun u ↦ hY u t ht)
  have hdzero : eigenTensorSum (dlam t) (Y t) = 0 := by
    ext i j
    simp [eigenTensorSum_apply, hdlam t ht]
  simpa [hdzero] using hderiv

/-- A spectral sum with constant eigenvalues `lam : Fin d → ℝ` and parallel-transported
eigenvectors `Y` is parallel transported as a rank-2 contravariant tensor on `I`. -/
theorem isTensorParallelTransport_eigenTensorSum_of_const {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {p X : ℝ → Fin d → ℝ} (lam : Fin d → ℝ)
    {Y : ℝ → Fin d → Fin d → ℝ} {I : Set ℝ}
    (hY : ∀ u : Fin d, IsVectorParallelTransport Γ p X (fun t ↦ Y t u) I) :
    IsTensorParallelTransport Γ p X (fun t ↦ eigenTensorSum lam (Y t)) I :=
  isTensorParallelTransport_eigenTensorSum_of_deriv_eq_zero
    (fun t _ _ ↦ hasDerivWithinAt_const t I _) (fun _ _ _ ↦ rfl) hY

/-- Full Appendix B parallel transport characterization (Eqs. (34)–(40), line 953): if
`A(0) = ∑_u λ^u Y_u(0) Y_u(0)ᵀ` and each eigenvector `Y_u` is parallel transported along
`(p, X)` on `[0, 1]`, then `A(t) = ∑_u λ^u Y_u(t) Y_u(t)ᵀ` for all `t ∈ [0, 1]`. -/
theorem eq_eigenTensorSum_of_isTensorParallelTransport {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {p X : ℝ → Fin d → ℝ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {Y : ℝ → Fin d → Fin d → ℝ}
    (hΓ : ContinuousOn (fun t ↦ Γ (p t)) (Set.Icc 0 1))
    (hX : ContinuousOn X (Set.Icc 0 1))
    (hA : IsTensorParallelTransport Γ p X A (Set.Icc 0 1))
    (hY : ∀ u : Fin d, IsVectorParallelTransport Γ p X (fun t ↦ Y t u) (Set.Icc 0 1))
    (hA0 : A 0 = eigenTensorSum lam (Y 0)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, A t = eigenTensorSum lam (Y t) :=
  eq_of_isTensorParallelTransport hΓ hX hA
    (isTensorParallelTransport_eigenTensorSum_of_const lam hY) hA0

/-- Linear independence of `Y : Fin d → Fin d → ℝ` implies that `eigenTensorSum c Y = 0` holds
if and only if every coefficient `c u` vanishes. -/
theorem eigenTensorSum_eq_zero_iff {d : ℕ} {c : Fin d → ℝ} {Y : Fin d → Fin d → ℝ}
    (hli : LinearIndependent ℝ Y) :
    eigenTensorSum c Y = 0 ↔ ∀ u : Fin d, c u = 0 := by
  constructor
  · intro hsum v
    let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank' Y hli (by simp)
    let w : Fin d → ℝ := fun i ↦ b.coord v (Pi.single i 1)
    have hdual : ∀ u : Fin d, (∑ i : Fin d, w i * Y u i) = if u = v then 1 else 0 := by
      intro u
      have hvec : (∑ i : Fin d, Y u i • Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ)) = Y u := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hcoord : b.coord v (Y u) = ∑ i : Fin d, w i * Y u i := by
        conv_lhs => rw [← hvec]
        simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
      rw [← hcoord]
      have hbu : Y u = b u :=
        (coe_basisOfLinearIndependentOfCardEqFinrank' Y hli (by simp)).symm ▸ rfl
      rw [hbu, b.coord_apply]
      simp [Finsupp.single_apply, eq_comm]
    have hquad :
        (∑ i : Fin d, ∑ j : Fin d, w i * w j * eigenTensorSum c Y i j) = 0 := by
      rw [hsum]
      simp
    have hquad_eval :
        (∑ i : Fin d, ∑ j : Fin d, w i * w j * eigenTensorSum c Y i j) = c v := by
      simp only [eigenTensorSum_apply, Finset.mul_sum]
      have hswap :
          (∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, w i * w j * (c u * Y u i * Y u j)) =
            ∑ u : Fin d, c u * (∑ i : Fin d, w i * Y u i) * (∑ j : Fin d, w j * Y u j) := by
        calc
          (∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, w i * w j * (c u * Y u i * Y u j)) =
              ∑ i : Fin d, ∑ u : Fin d, ∑ j : Fin d, w i * w j * (c u * Y u i * Y u j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u : Fin d, ∑ i : Fin d, ∑ j : Fin d, w i * w j * (c u * Y u i * Y u j) :=
            Finset.sum_comm
          _ = ∑ u : Fin d, c u * (∑ i : Fin d, w i * Y u i) * (∑ j : Fin d, w j * Y u j) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      rw [hswap]
      simp [hdual]
    exact hquad_eval.symm.trans hquad
  · intro hc
    ext i j
    simp [eigenTensorSum_apply, hc]

/-- Equivalence (Appendix B, line 953): when `Y t` is linearly independent for each `t ∈ I`
(on a domain `I` with unique derivatives) and each eigenvector `Y · u` is parallel transported
along `(p, X)`, the spectral tensor `∑_u λ^u(t) Y_u(t) Y_u(t)ᵀ` satisfies the rank-2 parallel
transport ODE if and only if `dλ^u/dt = 0` for all `t ∈ I` and all `u`. -/
theorem isTensorParallelTransport_eigenTensorSum_iff {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {p X : ℝ → Fin d → ℝ} {lam dlam : ℝ → Fin d → ℝ}
    {Y : ℝ → Fin d → Fin d → ℝ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hlam : ∀ t ∈ I, ∀ u : Fin d, HasDerivWithinAt (fun s ↦ lam s u) (dlam t u) I t)
    (hY : ∀ u : Fin d, IsVectorParallelTransport Γ p X (fun t ↦ Y t u) I)
    (hlin : ∀ t ∈ I, LinearIndependent ℝ (Y t)) :
    IsTensorParallelTransport Γ p X (fun t ↦ eigenTensorSum (lam t) (Y t)) I ↔
      ∀ t ∈ I, ∀ u : Fin d, dlam t u = 0 := by
  refine ⟨fun hpt t ht ↦ ?_, fun hdlam ↦
    isTensorParallelTransport_eigenTensorSum_of_deriv_eq_zero hlam hdlam hY⟩
  have h1 := hasDerivWithinAt_matrix_iff.mp (hpt t ht)
  have h2 := hasDerivWithinAt_matrix_iff.mp
    (hasDerivWithinAt_eigenTensorSum (hlam t ht) (fun u ↦ hY u t ht))
  have hdzero : eigenTensorSum (dlam t) (Y t) = 0 := by
    ext i j
    have heq := ((h2 i j).derivWithin (hI t ht)).symm.trans ((h1 i j).derivWithin (hI t ht))
    simpa [Matrix.add_apply] using heq
  exact (eigenTensorSum_eq_zero_iff (hlin t ht)).mp hdzero

/-- Specialization of `isTensorParallelTransport_eigenTensorSum_iff` to the unit interval `[0, 1]`
used in Eq. (34). -/
theorem isTensorParallelTransport_eigenTensorSum_Icc_iff {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {p X : ℝ → Fin d → ℝ} {lam dlam : ℝ → Fin d → ℝ}
    {Y : ℝ → Fin d → Fin d → ℝ}
    (hlam : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin d,
      HasDerivWithinAt (fun s ↦ lam s u) (dlam t u) (Set.Icc 0 1) t)
    (hY : ∀ u : Fin d, IsVectorParallelTransport Γ p X (fun t ↦ Y t u) (Set.Icc 0 1))
    (hlin : ∀ t ∈ Set.Icc (0 : ℝ) 1, LinearIndependent ℝ (Y t)) :
    IsTensorParallelTransport Γ p X (fun t ↦ eigenTensorSum (lam t) (Y t)) (Set.Icc 0 1) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin d, dlam t u = 0 :=
  isTensorParallelTransport_eigenTensorSum_iff uniqueDiffOn_Icc_zero_one hlam hY hlin

end SpectralTransport

section Witness2x2

/-- Non-trivial `2`-dimensional Christoffel symbols with `Γ^0_{01} = 1` and all other components
vanishing. -/
def witnessGamma2 : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun _ i k l ↦ if i = 0 ∧ k = 0 ∧ l = 1 then 1 else 0

/-- Geodesic position trajectory `p(t) = (t, 0)` on `[0, 1]`. -/
def witnessPos2 (t : ℝ) : Fin 2 → ℝ := ![t, 0]

/-- Geodesic velocity trajectory `X(t) = (1, 0)` on `[0, 1]`. -/
def witnessVel2 (_ : ℝ) : Fin 2 → ℝ := ![1, 0]

/-- Constant positive eigenvalues `(2, 1)` for the `2 × 2` parallel-transport witness. -/
def witnessEigenval2 : Fin 2 → ℝ := ![2, 1]

/-- Parallel-transported eigenvectors `Y_0(t) = (1 - t, 1)` and `Y_1(t) = (-1 - t, 1)` along
`witnessPos2` with Christoffel symbols `witnessGamma2`. -/
def witnessEigenvec2 (t : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![ ![1 - t, 1], ![-1 - t, 1] ]

/-- Parallel-transported `2 × 2` covariance matrix `A(t) = ∑_u λ^u Y_u(t) Y_u(t)ᵀ`. -/
def witnessCov2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  eigenTensorSum witnessEigenval2 (witnessEigenvec2 t)

/-- The witness Christoffel symbol `Γ^0_{01}` is nonzero. -/
theorem witnessGamma2_ne_zero : witnessGamma2 ![0, 0] 0 0 1 ≠ 0 := by
  simp [witnessGamma2]

/-- At `t = 0`, the witness covariance matrix equals `!![3, 1; 1, 3]`. -/
theorem witnessCov2_zero_eq : witnessCov2 0 = !![3, 1; 1, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessCov2, witnessEigenval2, witnessEigenvec2, Fin.sum_univ_two] <;> norm_num

/-- At `t = 0`, the witness covariance matrix is non-diagonal (`A(0)_{0,1} = 1 ≠ 0`). -/
theorem witnessCov2_zero_offDiag_ne_zero : witnessCov2 0 0 1 ≠ 0 := by
  rw [witnessCov2_zero_eq]
  norm_num

/-- The transported eigenvectors `Y_0(t) = (1 - t, 1)` and `Y_1(t) = (-1 - t, 1)` are linearly
independent for every `t : ℝ`. -/
theorem witness_linearIndependent (t : ℝ) : LinearIndependent ℝ (witnessEigenvec2 t) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 * (1 - t) + g 1 * (-1 - t) = 0 := by
    simpa [witnessEigenvec2, Fin.sum_univ_two] using congr_fun hg 0
  have h1 : g 0 + g 1 = 0 := by
    simpa [witnessEigenvec2, Fin.sum_univ_two] using congr_fun hg 1
  have hdiff : 2 * g 0 = 0 := by linear_combination h0 + (1 + t) * h1
  intro u
  fin_cases u <;> simp <;> linarith

/-- The witness covariance matrix `witnessCov2 t` is positive definite for every `t : ℝ`. -/
theorem witnessCov2_posDef (t : ℝ) : (witnessCov2 t).PosDef := by
  refine posDef_eigenTensorSum (fun u ↦ ?_) (witness_linearIndependent t)
  fin_cases u <;> simp [witnessEigenval2]

/-- `(witnessPos2, witnessVel2)` solves the coordinate geodesic ODEs for `witnessGamma2`. -/
theorem witness_isGeodesicCoord :
    IsGeodesicCoord witnessGamma2 witnessPos2 witnessVel2 (Set.Icc 0 1) := by
  intro t _
  have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Set.Icc 0 1) t :=
    hasDerivWithinAt_id t (Set.Icc 0 1)
  refine ⟨?_, ?_⟩
  · rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    · simpa [witnessPos2, witnessVel2] using hid
    · simpa [witnessPos2, witnessVel2] using hasDerivWithinAt_const t (Set.Icc 0 1) (0 : ℝ)
  · rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    · simpa [witnessVel2, witnessGamma2, Fin.sum_univ_two] using
        hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℝ)
    · simpa [witnessVel2, witnessGamma2, Fin.sum_univ_two] using
        hasDerivWithinAt_const t (Set.Icc 0 1) (0 : ℝ)

/-- Each eigenvector `u ∈ {0, 1}` of `witnessCov2 0` is parallel transported along
`(witnessPos2, witnessVel2)` on `[0, 1]`. -/
theorem witness_isVectorParallelTransport (u : Fin 2) :
    IsVectorParallelTransport witnessGamma2 witnessPos2 witnessVel2
      (fun t ↦ witnessEigenvec2 t u) (Set.Icc 0 1) := by
  intro t _
  have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Set.Icc 0 1) t :=
    hasDerivWithinAt_id t (Set.Icc 0 1)
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases u <;> fin_cases i
  · have hd : HasDerivWithinAt (fun s : ℝ ↦ 1 - s) (-1) (Set.Icc 0 1) t := by
      simpa using (hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℝ)).fun_sub hid
    simpa [witnessEigenvec2, witnessVel2, witnessGamma2, Fin.sum_univ_two] using hd
  · simpa [witnessEigenvec2, witnessVel2, witnessGamma2, Fin.sum_univ_two] using
      hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℝ)
  · have hd : HasDerivWithinAt (fun s : ℝ ↦ -1 - s) (-1) (Set.Icc 0 1) t := by
      simpa using (hasDerivWithinAt_const t (Set.Icc 0 1) (-1 : ℝ)).fun_sub hid
    simpa [witnessEigenvec2, witnessVel2, witnessGamma2, Fin.sum_univ_two] using hd
  · simpa [witnessEigenvec2, witnessVel2, witnessGamma2, Fin.sum_univ_two] using
      hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℝ)

/-- Each witness eigenvector solves the Section II.A parallel transport ODE under
`christoffelMapOfSymbols witnessGamma2`. -/
theorem witness_isParallelTransportODE (u : Fin 2) :
    IsParallelTransportODE (christoffelMapOfSymbols witnessGamma2)
      witnessPos2 witnessVel2 (fun t ↦ witnessEigenvec2 t u) (Set.Icc 0 1) :=
  (isParallelTransportODE_iff_isGeodesicCoord_and_isVectorParallelTransport
    witnessGamma2 witnessPos2 witnessVel2 (fun t ↦ witnessEigenvec2 t u) (Set.Icc 0 1)).mpr
    ⟨witness_isGeodesicCoord, witness_isVectorParallelTransport u⟩

/-- The `2 × 2` covariance matrix `witnessCov2` satisfies the rank-2 parallel transport ODE on
`[0, 1]`. -/
theorem witness_isTensorParallelTransport :
    IsTensorParallelTransport witnessGamma2 witnessPos2 witnessVel2 witnessCov2 (Set.Icc 0 1) :=
  isTensorParallelTransport_eigenTensorSum_of_const witnessEigenval2
    witness_isVectorParallelTransport

/-- Uniqueness reconstruction `witnessCov2 t = eigenTensorSum witnessEigenval2 (witnessEigenvec2 t)`
for all `t ∈ [0, 1]` via `eq_eigenTensorSum_of_isTensorParallelTransport`. -/
theorem witness_eq_eigenTensorSum :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      witnessCov2 t = eigenTensorSum witnessEigenval2 (witnessEigenvec2 t) := by
  have hΓ : ContinuousOn (fun t ↦ witnessGamma2 (witnessPos2 t)) (Set.Icc 0 1) :=
    continuousOn_const
  have hX : ContinuousOn witnessVel2 (Set.Icc 0 1) := continuousOn_const
  have hA0 : witnessCov2 0 = eigenTensorSum witnessEigenval2 (witnessEigenvec2 0) := by
    rw [witnessCov2]
  exact @eq_eigenTensorSum_of_isTensorParallelTransport 2 witnessGamma2 witnessPos2 witnessVel2
    witnessCov2 witnessEigenval2 witnessEigenvec2 hΓ hX
    witness_isTensorParallelTransport witness_isVectorParallelTransport hA0

/-- The transported `2 × 2` covariance matrix `witnessCov2 t` remains symmetric for all
`t ∈ [0, 1]`. -/
theorem witness_isSymm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (witnessCov2 t).IsSymm := by
  have hΓ : ContinuousOn (fun t ↦ witnessGamma2 (witnessPos2 t)) (Set.Icc 0 1) :=
    continuousOn_const
  have hX : ContinuousOn witnessVel2 (Set.Icc 0 1) := continuousOn_const
  have h0 : (witnessCov2 0).IsSymm :=
    isSymm_eigenTensorSum witnessEigenval2 (witnessEigenvec2 0)
  exact isSymm_of_isTensorParallelTransport hΓ hX witness_isTensorParallelTransport h0

end Witness2x2

end Papers.arxiv_2506_01086
