module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Li, "A new symmetric linearly implicit
   exponential integrator preserving polynomial invariants or Lyapunov functions for
   conservative or dissipative systems", arXiv:2104.12118v1, https://arxiv.org/abs/2104.12118v1,
   DOI: https://doi.org/10.1016/j.jcp.2021.110800. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AffineBalance
public import PaperLib.NumericalAnalysis.TimeIntegration.PolarizedDiscreteGradient

import Mathlib.Data.Matrix.Block

/-!
# Core Schemes and Polarized Energies for Linearly Implicit Exponential Integrators

Core definitions and equivalence lemmas for the semilinear stiff differential equations,
structured Hamiltonian and dissipative gradient systems, polynomial polarizations, and two-step and
$p$-step linearly implicit energy-preserving exponential (LIEEP) schemes of Lu Li
(`arXiv:2104.12118v1`, Sections 1 and 2). See `README.md` (`## Formalization Notes`) for
compiled-source statement notes in Section 2.

## Main declarations

- `Papers.arxiv_2104_12118.IsExpEulerStep`,
  `Papers.arxiv_2104_12118.IsImplicitExpEulerStep`,
  `Papers.arxiv_2104_12118.canonicalSkewMatrix`, `Papers.arxiv_2104_12118.totalEnergy`,
  `Papers.arxiv_2104_12118.IsStructuredODESolution`: explicit and implicit exponential Euler
  steps, structured-ODE bridges to `expPhiAffineFlow`, canonical skew-symmetric structure matrix,
  quadratic-plus-potential energy/Lyapunov functional, and structured ODE trajectory predicate.
- `Papers.arxiv_2104_12118.quadPolarization`, `Papers.arxiv_2104_12118.cubicPolarization`,
  `Papers.arxiv_2104_12118.quarticPolarization`, `Papers.arxiv_2104_12118.quinticPolarization`,
  `Papers.arxiv_2104_12118.sexticPolarization`: scalar quadratic polarizations for monomials
  $x^2, x^3, x^4, x^5, x^6$.
- `Papers.arxiv_2104_12118.IsLIEEPStep`, `Papers.arxiv_2104_12118.IsHigherLIEEPStep`,
  `Papers.arxiv_2104_12118.isHigherLIEEPStep_two_iff_isLIEEPStep`,
  `Papers.arxiv_2104_12118.polarizedEnergyTwo`, `Papers.arxiv_2104_12118.polarizedEnergy`,
  `Papers.arxiv_2104_12118.polarizedEnergy_two_eq`: two-step and $p$-step LIEEP schemes, their
  $p = 2$ specialization equivalence, and two-step and $p$-step polarized energies.

## Source correspondence

- `LIEEP_Lu_arxiv.tex` (`arXiv:2104.12118v1`):
  - Section 1, unnumbered exponential Euler and implicit exponential Euler schemes:
    `IsExpEulerStep`, `IsImplicitExpEulerStep`,
    `isExpEulerStep_structured_iff_expPhiAffineFlow`,
    `isImplicitExpEulerStep_structured_iff_expPhiAffineFlow`.
  - Section 1, Eq. (3) and Section 3, Eq. (17): `canonicalSkewMatrix`,
    `canonicalSkewMatrix_transpose`, `totalEnergy`, `IsStructuredODESolution`.
  - Section 2, scalar polynomial polarization examples: `quadPolarization`,
    `cubicPolarization`, `quarticPolarization`, `quinticPolarization`, `sexticPolarization`.
  - Section 2, Eq. (6), Remark 2 / Eq. (8), and Remark 3: `IsLIEEPStep`, `IsHigherLIEEPStep`,
    `isHigherLIEEPStep_two_iff_isLIEEPStep`, `isHigherLIEEPStep_two_vec_iff`.
  - Section 2, Eq. (9) and Eq. (14): `polarizedEnergyTwo`, `polarizedEnergy`,
    `polarizedEnergy_two_eq`.
-/

public section

open NumericalAnalysis
open scoped Matrix

namespace Papers.arxiv_2104_12118

/-! ### 1. Semilinear Stiff ODEs and Structured Systems -/

section StructuredODE

variable {n : Type*} [Fintype n]

/-- Quadratic-plus-potential energy (or Lyapunov) functional
$H(y) = \frac{1}{2} y^{\mathsf{T}} M y + U(y)$. -/
noncomputable def totalEnergy (M : Matrix n n ℝ) (U : (n → ℝ) → ℝ) (y : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct y (M *ᵥ y) + U y

/-- Definitional formula for `totalEnergy`. -/
theorem totalEnergy_def (M : Matrix n n ℝ) (U : (n → ℝ) → ℝ) (y : n → ℝ) :
    totalEnergy M U y = (1 / 2 : ℝ) * dotProduct y (M *ᵥ y) + U y := by rfl

/-- Classical solution predicate for the structured conservative or dissipative semilinear ODE
$\dot{y}(t) = J(M y(t) + \nabla U(y(t)))$. -/
def IsStructuredODESolution (J M : Matrix n n ℝ) (gradU : (n → ℝ) → (n → ℝ))
    (y : ℝ → n → ℝ) : Prop :=
  IsSemilinearMatrixODESolution (J * M) (fun _ u ↦ J *ᵥ gradU u) y

/-- Definitional unfolding of `IsStructuredODESolution`. -/
theorem isStructuredODESolution_def (J M : Matrix n n ℝ) (gradU : (n → ℝ) → (n → ℝ))
    (y : ℝ → n → ℝ) :
    IsStructuredODESolution J M gradU y =
      IsSemilinearMatrixODESolution (J * M) (fun _ u ↦ J *ᵥ gradU u) y := by rfl

@[simp, grind =]
theorem isStructuredODESolution_iff {J M : Matrix n n ℝ} {gradU : (n → ℝ) → (n → ℝ)}
    {y : ℝ → n → ℝ} :
    IsStructuredODESolution J M gradU y ↔
      ∀ t : ℝ, HasDerivAt y ((J * M) *ᵥ y t + J *ᵥ gradU (y t)) t := by
  rw [isStructuredODESolution_def, isSemilinearMatrixODESolution_iff]

variable [DecidableEq n]

/-- One-step explicit exponential Euler relation $y_1 = \exp(h A) y_0 + h \varphi_1(h A) f(y_0)$. -/
def IsExpEulerStep (A : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) (h : ℝ) (y₀ y₁ : n → ℝ) : Prop :=
  y₁ = NormedSpace.exp (h • A) *ᵥ y₀ + h • (phiSeries 1 (h • A) *ᵥ f y₀)

/-- Definitional unfolding of `IsExpEulerStep`. -/
theorem isExpEulerStep_def (A : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) (h : ℝ) (y₀ y₁ : n → ℝ) :
    IsExpEulerStep A f h y₀ y₁ =
      (y₁ = NormedSpace.exp (h • A) *ᵥ y₀ + h • (phiSeries 1 (h • A) *ᵥ f y₀)) := by rfl

@[simp, grind =]
theorem isExpEulerStep_iff {A : Matrix n n ℝ} {f : (n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ : n → ℝ} :
    IsExpEulerStep A f h y₀ y₁ ↔
      y₁ = NormedSpace.exp (h • A) *ᵥ y₀ + h • (phiSeries 1 (h • A) *ᵥ f y₀) := Iff.rfl

/-- Bridge from structured explicit exponential Euler to `expPhiAffineFlow`. -/
theorem isExpEulerStep_structured_iff_expPhiAffineFlow {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ : n → ℝ} :
    IsExpEulerStep (J * M) (fun u ↦ J *ᵥ gradU u) h y₀ y₁ ↔
      y₁ = expPhiAffineFlow J M y₀ (gradU y₀) h := by
  rw [isExpEulerStep_iff, expPhiAffineFlow_def]

/-- One-step implicit exponential Euler relation $y_1 = \exp(h A) y_0 + h \varphi_1(h A) f(y_1)$. -/
def IsImplicitExpEulerStep (A : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) (h : ℝ)
    (y₀ y₁ : n → ℝ) : Prop :=
  y₁ = NormedSpace.exp (h • A) *ᵥ y₀ + h • (phiSeries 1 (h • A) *ᵥ f y₁)

/-- Definitional unfolding of `IsImplicitExpEulerStep`. -/
theorem isImplicitExpEulerStep_def (A : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) (h : ℝ)
    (y₀ y₁ : n → ℝ) :
    IsImplicitExpEulerStep A f h y₀ y₁ =
      (y₁ = NormedSpace.exp (h • A) *ᵥ y₀ + h • (phiSeries 1 (h • A) *ᵥ f y₁)) := by rfl

@[simp, grind =]
theorem isImplicitExpEulerStep_iff {A : Matrix n n ℝ} {f : (n → ℝ) → (n → ℝ)} {h : ℝ}
    {y₀ y₁ : n → ℝ} :
    IsImplicitExpEulerStep A f h y₀ y₁ ↔
      y₁ = NormedSpace.exp (h • A) *ᵥ y₀ + h • (phiSeries 1 (h • A) *ᵥ f y₁) := Iff.rfl

/-- Bridge from structured implicit exponential Euler to `expPhiAffineFlow`. -/
theorem isImplicitExpEulerStep_structured_iff_expPhiAffineFlow {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ : n → ℝ} :
    IsImplicitExpEulerStep (J * M) (fun u ↦ J *ᵥ gradU u) h y₀ y₁ ↔
      y₁ = expPhiAffineFlow J M y₀ (gradU y₁) h := by
  rw [isImplicitExpEulerStep_iff, expPhiAffineFlow_def]

end StructuredODE

section CanonicalSkew

/-- Canonical $2m \times 2m$ skew-symmetric structure matrix
$\begin{bmatrix} 0 & I_m \\ -I_m & 0 \end{bmatrix}$ on `m ⊕ m`. -/
def canonicalSkewMatrix (m : Type*) [DecidableEq m] : Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Definitional unfolding of `canonicalSkewMatrix`. -/
theorem canonicalSkewMatrix_def (m : Type*) [DecidableEq m] :
    canonicalSkewMatrix m = Matrix.fromBlocks 0 1 (-1) 0 := by rfl

/-- The canonical symplectic structure matrix is skew-symmetric. -/
theorem canonicalSkewMatrix_transpose (m : Type*) [DecidableEq m] :
    (canonicalSkewMatrix m)ᵀ = -canonicalSkewMatrix m := by
  rw [canonicalSkewMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

end CanonicalSkew

/-! ### 2. Scalar Monomial Polarizations -/

section MonomialPolarizations

/-- Family of two-argument quadratic polarizations
$\overline{U}_\theta(x, y) = \theta \frac{x^2 + y^2}{2} + (1 - \theta) x y$ of $U(x) = x^2$. -/
noncomputable def quadPolarization (θ x y : ℝ) : ℝ :=
  θ * ((x ^ 2 + y ^ 2) / 2) + (1 - θ) * (x * y)

/-- Definitional formula for `quadPolarization`. -/
theorem quadPolarization_def (θ x y : ℝ) :
    quadPolarization θ x y = θ * ((x ^ 2 + y ^ 2) / 2) + (1 - θ) * (x * y) := by rfl

/-- Two-argument quadratic polarization $\overline{U}(x, y) = x \frac{x + y}{2} y$ of
$U(x) = x^3$. -/
noncomputable def cubicPolarization (x y : ℝ) : ℝ :=
  x * ((x + y) / 2) * y

/-- Definitional formula for `cubicPolarization`. -/
theorem cubicPolarization_def (x y : ℝ) :
    cubicPolarization x y = x * ((x + y) / 2) * y := by rfl

/-- Two-argument quadratic polarization $\overline{U}(x, y) = x^2 y^2$ of $U(x) = x^4$. -/
def quarticPolarization (x y : ℝ) : ℝ :=
  x ^ 2 * y ^ 2

/-- Definitional formula for `quarticPolarization`. -/
theorem quarticPolarization_def (x y : ℝ) :
    quarticPolarization x y = x ^ 2 * y ^ 2 := by rfl

/-- Four-argument quadratic polarization
$\overline{U}(x, y, z, w) = x y z w \frac{x + y + z + w}{4}$ of $U(x) = x^5$. -/
noncomputable def quinticPolarization (ys : Fin 4 → ℝ) : ℝ :=
  ys 0 * ys 1 * ys 2 * ys 3 * ((ys 0 + ys 1 + ys 2 + ys 3) / 4)

/-- Definitional formula for `quinticPolarization`. -/
theorem quinticPolarization_def (ys : Fin 4 → ℝ) :
    quinticPolarization ys = ys 0 * ys 1 * ys 2 * ys 3 * ((ys 0 + ys 1 + ys 2 + ys 3) / 4) := by rfl

/-- Three-argument quadratic polarization $\overline{U}(x, y, z) = x^2 y^2 z^2$ of $U(x) = x^6$. -/
def sexticPolarization (ys : Fin 3 → ℝ) : ℝ :=
  (ys 0) ^ 2 * (ys 1) ^ 2 * (ys 2) ^ 2

/-- Definitional formula for `sexticPolarization`. -/
theorem sexticPolarization_def (ys : Fin 3 → ℝ) :
    sexticPolarization ys = (ys 0) ^ 2 * (ys 1) ^ 2 * (ys 2) ^ 2 := by rfl

end MonomialPolarizations

/-! ### 3. Two-Step and $p$-Step LIEEP Schemes and Polarized Energies -/

section LIEEPScheme

variable {n : Type*} [Fintype n]

/-- Two-step polarized energy
$\overline{H}(y_0, y_1) = \frac{1}{4}(y_0^{\mathsf{T}} M y_0 + y_1^{\mathsf{T}} M y_1) +
\overline{U}(y_0, y_1)$. -/
noncomputable def polarizedEnergyTwo (M : Matrix n n ℝ) (Ubar : (Fin 2 → n → ℝ) → ℝ)
    (y₀ y₁ : n → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (dotProduct y₀ (M *ᵥ y₀) + dotProduct y₁ (M *ᵥ y₁)) + Ubar ![y₀, y₁]

/-- Definitional formula for `polarizedEnergyTwo`. -/
theorem polarizedEnergyTwo_def (M : Matrix n n ℝ) (Ubar : (Fin 2 → n → ℝ) → ℝ) (y₀ y₁ : n → ℝ) :
    polarizedEnergyTwo M Ubar y₀ y₁ =
      (1 / 4 : ℝ) * (dotProduct y₀ (M *ᵥ y₀) + dotProduct y₁ (M *ᵥ y₁)) + Ubar ![y₀, y₁] := by rfl

/-- General $p$-step polarized energy
$\overline{H}(y_0, \dots, y_{p-1}) = \frac{1}{2 p} \sum_{i=0}^{p-1} y_i^{\mathsf{T}} M y_i +
\overline{U}(y_0, \dots, y_{p-1})$. -/
noncomputable def polarizedEnergy (p : ℕ) (M : Matrix n n ℝ) (Ubar : (Fin p → n → ℝ) → ℝ)
    (ys : Fin p → n → ℝ) : ℝ :=
  (1 / (2 * (p : ℝ))) * (∑ i : Fin p, dotProduct (ys i) (M *ᵥ ys i)) + Ubar ys

/-- Definitional formula for `polarizedEnergy`. -/
theorem polarizedEnergy_def (p : ℕ) (M : Matrix n n ℝ) (Ubar : (Fin p → n → ℝ) → ℝ)
    (ys : Fin p → n → ℝ) :
    polarizedEnergy p M Ubar ys =
      (1 / (2 * (p : ℝ))) * (∑ i : Fin p, dotProduct (ys i) (M *ᵥ ys i)) + Ubar ys := by rfl

/-- At $p = 2$, `polarizedEnergy 2 M Ubar ![y₀, y₁]` agrees identically with
`polarizedEnergyTwo M Ubar y₀ y₁`. -/
theorem polarizedEnergy_two_eq (M : Matrix n n ℝ) (Ubar : (Fin 2 → n → ℝ) → ℝ) (y₀ y₁ : n → ℝ) :
    polarizedEnergy 2 M Ubar ![y₀, y₁] = polarizedEnergyTwo M Ubar y₀ y₁ := by
  rw [polarizedEnergy_def, polarizedEnergyTwo_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  ring

variable [DecidableEq n]

/-- Two-step linearly implicit energy-preserving exponential (LIEEP) step relation:
$y_2 = \exp(2 h J M) y_0 + 2 h \, \varphi_1(2 h J M)
  J \overline{\nabla}\overline{U}(y_0, y_1, y_2)$. -/
def IsLIEEPStep (J M : Matrix n n ℝ) (dg : (Fin 3 → n → ℝ) → (n → ℝ)) (h : ℝ)
    (y₀ y₁ y₂ : n → ℝ) : Prop :=
  y₂ = NormedSpace.exp ((2 * h) • (J * M)) *ᵥ y₀ +
    (2 * h) • (phiSeries 1 ((2 * h) • (J * M)) *ᵥ (J *ᵥ dg ![y₀, y₁, y₂]))

/-- Definitional unfolding of `IsLIEEPStep`. -/
theorem isLIEEPStep_def (J M : Matrix n n ℝ) (dg : (Fin 3 → n → ℝ) → (n → ℝ)) (h : ℝ)
    (y₀ y₁ y₂ : n → ℝ) :
    IsLIEEPStep J M dg h y₀ y₁ y₂ =
      (y₂ = NormedSpace.exp ((2 * h) • (J * M)) *ᵥ y₀ +
        (2 * h) • (phiSeries 1 ((2 * h) • (J * M)) *ᵥ (J *ᵥ dg ![y₀, y₁, y₂]))) := by rfl

@[simp, grind =]
theorem isLIEEPStep_iff {J M : Matrix n n ℝ} {dg : (Fin 3 → n → ℝ) → (n → ℝ)} {h : ℝ}
    {y₀ y₁ y₂ : n → ℝ} :
    IsLIEEPStep J M dg h y₀ y₁ y₂ ↔
      y₂ = NormedSpace.exp ((2 * h) • (J * M)) *ᵥ y₀ +
        (2 * h) • (phiSeries 1 ((2 * h) • (J * M)) *ᵥ (J *ᵥ dg ![y₀, y₁, y₂])) := Iff.rfl

/-- Bridge from `IsLIEEPStep` to `expPhiAffineFlow` at step `2 * h`. -/
theorem isLIEEPStep_iff_expPhiAffineFlow {J M : Matrix n n ℝ} {dg : (Fin 3 → n → ℝ) → (n → ℝ)}
    {h : ℝ} {y₀ y₁ y₂ : n → ℝ} :
    IsLIEEPStep J M dg h y₀ y₁ y₂ ↔
      y₂ = expPhiAffineFlow J M y₀ (dg ![y₀, y₁, y₂]) (2 * h) := by
  rw [isLIEEPStep_iff, expPhiAffineFlow_def]

/-- General $p$-step linearly implicit energy-preserving exponential (LIEEP) step relation:
$y_p = \exp(p h J M) y_0 + p h \, \varphi_1(p h J M)
  J \overline{\nabla}\overline{U}(y_0, \dots, y_p)$. -/
def IsHigherLIEEPStep (p : ℕ) (J M : Matrix n n ℝ) (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)) (h : ℝ)
    (ys : Fin (p + 1) → n → ℝ) : Prop :=
  ys (Fin.last p) = NormedSpace.exp (((p : ℝ) * h) • (J * M)) *ᵥ ys 0 +
    ((p : ℝ) * h) • (phiSeries 1 (((p : ℝ) * h) • (J * M)) *ᵥ (J *ᵥ dg ys))

/-- Definitional unfolding of `IsHigherLIEEPStep`. -/
theorem isHigherLIEEPStep_def (p : ℕ) (J M : Matrix n n ℝ) (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ))
    (h : ℝ) (ys : Fin (p + 1) → n → ℝ) :
    IsHigherLIEEPStep p J M dg h ys =
      (ys (Fin.last p) = NormedSpace.exp (((p : ℝ) * h) • (J * M)) *ᵥ ys 0 +
        ((p : ℝ) * h) • (phiSeries 1 (((p : ℝ) * h) • (J * M)) *ᵥ (J *ᵥ dg ys))) := by rfl

@[simp, grind =]
theorem isHigherLIEEPStep_iff {p : ℕ} {J M : Matrix n n ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {h : ℝ} {ys : Fin (p + 1) → n → ℝ} :
    IsHigherLIEEPStep p J M dg h ys ↔
      ys (Fin.last p) = NormedSpace.exp (((p : ℝ) * h) • (J * M)) *ᵥ ys 0 +
        ((p : ℝ) * h) • (phiSeries 1 (((p : ℝ) * h) • (J * M)) *ᵥ (J *ᵥ dg ys)) := Iff.rfl

/-- Bridge from `IsHigherLIEEPStep` to `expPhiAffineFlow` at step `(p : ℝ) * h`. -/
theorem isHigherLIEEPStep_iff_expPhiAffineFlow {p : ℕ} {J M : Matrix n n ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {h : ℝ} {ys : Fin (p + 1) → n → ℝ} :
    IsHigherLIEEPStep p J M dg h ys ↔
      ys (Fin.last p) = expPhiAffineFlow J M (ys 0) (dg ys) ((p : ℝ) * h) := by
  rw [isHigherLIEEPStep_iff, expPhiAffineFlow_def]

/-- Specialization equivalence: the two-step LIEEP scheme `IsLIEEPStep` is the $p = 2$ case of
`IsHigherLIEEPStep` on every 3-tuple `ys : Fin 3 → n → ℝ`. -/
theorem isHigherLIEEPStep_two_iff_isLIEEPStep (J M : Matrix n n ℝ)
    (dg : (Fin 3 → n → ℝ) → (n → ℝ)) (h : ℝ) (ys : Fin 3 → n → ℝ) :
    IsHigherLIEEPStep 2 J M dg h ys ↔ IsLIEEPStep J M dg h (ys 0) (ys 1) (ys 2) := by
  have hys : ![ys 0, ys 1, ys 2] = ys := by ext k; fin_cases k <;> rfl
  have hlast : ys (Fin.last 2) = ys 2 := rfl
  rw [isHigherLIEEPStep_iff, isLIEEPStep_iff, hys, hlast, Nat.cast_ofNat]

/-- Explicit 3-argument specialization of `IsHigherLIEEPStep` at $p = 2$. -/
theorem isHigherLIEEPStep_two_vec_iff (J M : Matrix n n ℝ) (dg : (Fin 3 → n → ℝ) → (n → ℝ))
    (h : ℝ) (y₀ y₁ y₂ : n → ℝ) :
    IsHigherLIEEPStep 2 J M dg h ![y₀, y₁, y₂] ↔ IsLIEEPStep J M dg h y₀ y₁ y₂ :=
  isHigherLIEEPStep_two_iff_isLIEEPStep J M dg h ![y₀, y₁, y₂]

end LIEEPScheme

end Papers.arxiv_2104_12118
