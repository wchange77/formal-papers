module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Gopalakrishnan, Michael Neunteufel,
   "Guided modes of helical waveguides", arXiv:2506.03276 (v1),
   https://arxiv.org/abs/2506.03276v1, DOI: https://doi.org/10.1016/j.wavemoti.2025.103621.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03276.UnbendingMap
public import Papers.arxiv_2506_03276.WaveguideOperators

/-!
# Straightened, Transverse-Mode, and Cross-Sectional Eigenproblem Definitions

This module defines the canonical operators, geometric fields, sesquilinear forms, and boundary
value / variational eigenproblems for Sections 3.2, 4.1, and 4.2 of Jay Gopalakrishnan and Michael
Neunteufel, *"Guided modes of helical waveguides"*, `arXiv:2506.03276v1`, under standard Lean
axioms:

1. **Straightened configuration forms and weak eigenproblem** (Section 3.2): pulled-back refractive
   index $\hat n = n \circ \Phi$ (`straightenedIndex`), straightened sesquilinear forms $\hat a$,
   $\hat b$, $\hat c$ (`straightenedSesqA`, `straightenedSesqB`, `straightenedSesqC`), and the 3D
   straightened weak quadratic eigenproblem (`SolvesStraightenedWeakEigenproblem`).
2. **Helical transverse vector field and longitudinal invariance** (Section 4.1): vector field $Z$
   on $\Omega$ (`helicalTransverseField`), propagating helical transverse modes
   (`IsPropagatingHelicalTransverseMode`), and longitudinal $\hat z$-independence on the straight
   cylinder (`IsZIndependentOnCylinder`).
3. **Two-dimensional cross-section operators and eigenproblems** (Section 4.2): Euclidean $2$-space
   carrier `Vec2`, cross-section disk $\hat D$ (`crossSectionDiskSet`, `crossSectionDisk`), 2D
   coefficients $J$, $r$, $\mathcal{A}$ (`jacobianFactor2D`, `torsionDrift2D`,
   `reducedMetricMatrix2D`), strong 2D eigenproblem (`Solves2DStrongEigenproblem`), complex
   $H^1(\hat D)$ gradient (`w12ComplexGrad`), 2D sesquilinear forms (`sesqA2D`, `sesqB2D`,
   `sesqC2D`), weak 2D quadratic eigenproblem (`Solves2DWeakEigenproblem`), and mode lifts to
   $\hat\Omega$ and $\Omega$ (`lift2DToCylinder`, `lift2DToHelix`).

## Main declarations

- `Papers.arxiv_2506_03276.straightenedIndex`,
  `Papers.arxiv_2506_03276.straightenedSesqA`,
  `Papers.arxiv_2506_03276.straightenedSesqB`,
  `Papers.arxiv_2506_03276.straightenedSesqC`,
  `Papers.arxiv_2506_03276.SolvesStraightenedWeakEigenproblem`.
- `Papers.arxiv_2506_03276.helicalTransverseField`,
  `Papers.arxiv_2506_03276.IsPropagatingHelicalTransverseMode`,
  `Papers.arxiv_2506_03276.IsZIndependentOnCylinder`.
- `Papers.arxiv_2506_03276.Vec2`, `Papers.arxiv_2506_03276.vec2`,
  `Papers.arxiv_2506_03276.crossSectionDiskSet`, `Papers.arxiv_2506_03276.crossSectionDisk`,
  `Papers.arxiv_2506_03276.jacobianFactor2D`, `Papers.arxiv_2506_03276.torsionDrift2D`,
  `Papers.arxiv_2506_03276.reducedMetricMatrix2D`.
- `Papers.arxiv_2506_03276.Solves2DStrongEigenproblem`,
  `Papers.arxiv_2506_03276.w12ComplexGrad`,
  `Papers.arxiv_2506_03276.sesqA2D`, `Papers.arxiv_2506_03276.sesqB2D`,
  `Papers.arxiv_2506_03276.sesqC2D`,
  `Papers.arxiv_2506_03276.Solves2DWeakEigenproblem`,
  `Papers.arxiv_2506_03276.lift2DToCylinder`, `Papers.arxiv_2506_03276.lift2DToHelix`.

## Source correspondence

- `the_text.tex` (`arXiv:2506.03276v1`):
  - Straightened sesquilinear forms and `\label{eq:11}` (lines 690–718): `straightenedIndex`,
    `straightenedSesqA`, `straightenedSesqB`, `straightenedSesqC`,
    `SolvesStraightenedWeakEigenproblem`.
  - `\label{eq:Z-defn}`,
    `\label{eq:ansatz'}` (lines 793–849): `helicalTransverseField`,
    `IsPropagatingHelicalTransverseMode`, `IsZIndependentOnCylinder`.
  - `\label{eq:r-and-A}`, `\label{eq:12}`
    (lines 875–957): `crossSectionDiskSet`, `crossSectionDisk`, `jacobianFactor2D`,
    `torsionDrift2D`, `reducedMetricMatrix2D`, `Solves2DStrongEigenproblem`, `sesqA2D`, `sesqB2D`,
    `sesqC2D`, `Solves2DWeakEigenproblem`, `lift2DToCylinder`, `lift2DToHelix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03276

open MeasureTheory Set TopologicalSpace WithLp
open scoped Distributions ENNReal Matrix

/-! ### 1. Straightened Configuration Forms and Weak Eigenproblem (Section 3.2) -/

/-- Pulled-back material refractive index $\hat n = n \circ \Phi$ on the straight cylinder. -/
noncomputable def straightenedIndex (aH bH : ℝ) (n : Vec3 → ℝ) (q : Vec3) : ℝ :=
  n (unbendingMap aH bH q)

theorem straightenedIndex_def (aH bH : ℝ) (n : Vec3 → ℝ) :
    straightenedIndex aH bH n = n ∘ unbendingMap aH bH := by rfl

@[simp]
theorem straightenedIndex_apply (aH bH : ℝ) (n : Vec3 → ℝ) (q : Vec3) :
    straightenedIndex aH bH n q = n (unbendingMap aH bH q) := by rfl

/-- Straightened stiffness-minus-mass sesquilinear form
$\hat a(\hat U, \hat V) = (J \mathcal{C}^{-1} \hat\nabla \hat U, \hat\nabla \hat V)_{\hat\Omega}
- (J k^2 \hat n^2 \hat U, \hat V)_{\hat\Omega}$. -/
noncomputable def straightenedSesqA (aH bH R k : ℝ) (nhat : Vec3 → ℝ)
    (Uhat : Vec3 → ℂ) (Vhat : 𝓓(straightCylinder R, ℂ)) : ℂ :=
  l2Inner (straightCylinderSet R)
    (fun q ↦ (jacobianFactor aH bH q : ℂ) •
      realMatMulCVec (metricMatrix aH bH q)⁻¹ (cweakGrad (straightCylinder R) Uhat q))
    (cgrad Vhat) -
    l2Inner (straightCylinderSet R)
      (fun q ↦ ((jacobianFactor aH bH q * k ^ 2 * nhat q ^ 2 : ℝ) : ℂ) * Uhat q)
      Vhat

theorem straightenedSesqA_def (aH bH R k : ℝ) (nhat : Vec3 → ℝ)
    (Uhat : Vec3 → ℂ) (Vhat : 𝓓(straightCylinder R, ℂ)) :
    straightenedSesqA aH bH R k nhat Uhat Vhat =
      l2Inner (straightCylinderSet R)
        (fun q ↦ (jacobianFactor aH bH q : ℂ) •
          realMatMulCVec (metricMatrix aH bH q)⁻¹ (cweakGrad (straightCylinder R) Uhat q))
        (cgrad Vhat) -
        l2Inner (straightCylinderSet R)
          (fun q ↦ ((jacobianFactor aH bH q * k ^ 2 * nhat q ^ 2 : ℝ) : ℂ) * Uhat q)
          Vhat := by rfl

/-- Straightened gyroscopic sesquilinear form
$\hat b(\hat U, \hat V) = \mathrm{i} (J \hat U, d \cdot \hat\nabla \hat V)_{\hat\Omega}
- \mathrm{i} (J d \cdot \hat\nabla \hat U, \hat V)_{\hat\Omega}$. -/
noncomputable def straightenedSesqB (aH bH R : ℝ)
    (Uhat : Vec3 → ℂ) (Vhat : 𝓓(straightCylinder R, ℂ)) : ℂ :=
  Complex.I * l2Inner (straightCylinderSet R)
    (fun q ↦ (jacobianFactor aH bH q : ℂ) * Uhat q)
    (fun q ↦ realDotCVec (metricInvEz aH bH q) (cgrad Vhat q)) -
    Complex.I * l2Inner (straightCylinderSet R)
      (fun q ↦ (jacobianFactor aH bH q : ℂ) *
        realDotCVec (metricInvEz aH bH q) (cweakGrad (straightCylinder R) Uhat q))
      Vhat

theorem straightenedSesqB_def (aH bH R : ℝ)
    (Uhat : Vec3 → ℂ) (Vhat : 𝓓(straightCylinder R, ℂ)) :
    straightenedSesqB aH bH R Uhat Vhat =
      Complex.I * l2Inner (straightCylinderSet R)
        (fun q ↦ (jacobianFactor aH bH q : ℂ) * Uhat q)
        (fun q ↦ realDotCVec (metricInvEz aH bH q) (cgrad Vhat q)) -
        Complex.I * l2Inner (straightCylinderSet R)
          (fun q ↦ (jacobianFactor aH bH q : ℂ) *
            realDotCVec (metricInvEz aH bH q) (cweakGrad (straightCylinder R) Uhat q))
          Vhat := by rfl

/-- Straightened quadratic mass sesquilinear form
$\hat c(\hat U, \hat V) = (J^{-1} \hat U, \hat V)_{\hat\Omega}$. -/
noncomputable def straightenedSesqC (aH bH R : ℝ)
    (Uhat : Vec3 → ℂ) (Vhat : 𝓓(straightCylinder R, ℂ)) : ℂ :=
  l2Inner (straightCylinderSet R)
    (fun q ↦ ((jacobianFactor aH bH q)⁻¹ : ℂ) * Uhat q)
    Vhat

theorem straightenedSesqC_def (aH bH R : ℝ)
    (Uhat : Vec3 → ℂ) (Vhat : 𝓓(straightCylinder R, ℂ)) :
    straightenedSesqC aH bH R Uhat Vhat =
      l2Inner (straightCylinderSet R)
        (fun q ↦ ((jacobianFactor aH bH q)⁻¹ : ℂ) * Uhat q)
        Vhat := by rfl

/-- Weak quadratic eigenproblem on the straightened cylinder $\hat\Omega$:
$\hat U \in H^1_{0,\mathrm{loc}}(\hat\Omega)$ and
$\hat a(\hat U, \hat V) + \beta\,\hat b(\hat U, \hat V) + \beta^2\,\hat c(\hat U, \hat V) = 0$
for all $\hat V \in \mathcal{D}(\hat\Omega)$. -/
def SolvesStraightenedWeakEigenproblem (aH bH R k : ℝ) (nhat : Vec3 → ℝ) (β : ℝ)
    (Uhat : Vec3 → ℂ) : Prop :=
  MemW12ZeroLoc volume (straightCylinder R) Uhat ∧
    ∀ Vhat : 𝓓(straightCylinder R, ℂ),
      straightenedSesqA aH bH R k nhat Uhat Vhat +
        (β : ℂ) * straightenedSesqB aH bH R Uhat Vhat +
        (β : ℂ) ^ 2 * straightenedSesqC aH bH R Uhat Vhat = 0

theorem solvesStraightenedWeakEigenproblem_def (aH bH R k : ℝ) (nhat : Vec3 → ℝ) (β : ℝ)
    (Uhat : Vec3 → ℂ) :
    SolvesStraightenedWeakEigenproblem aH bH R k nhat β Uhat =
      (MemW12ZeroLoc volume (straightCylinder R) Uhat ∧
        ∀ Vhat : 𝓓(straightCylinder R, ℂ),
          straightenedSesqA aH bH R k nhat Uhat Vhat +
            (β : ℂ) * straightenedSesqB aH bH R Uhat Vhat +
            (β : ℂ) ^ 2 * straightenedSesqC aH bH R Uhat Vhat = 0) := by rfl

@[simp]
theorem solvesStraightenedWeakEigenproblem_iff {aH bH R k : ℝ} {nhat : Vec3 → ℝ} {β : ℝ}
    {Uhat : Vec3 → ℂ} :
    SolvesStraightenedWeakEigenproblem aH bH R k nhat β Uhat ↔
      MemW12ZeroLoc volume (straightCylinder R) Uhat ∧
        ∀ Vhat : 𝓓(straightCylinder R, ℂ),
          straightenedSesqA aH bH R k nhat Uhat Vhat +
            (β : ℂ) * straightenedSesqB aH bH R Uhat Vhat +
            (β : ℂ) ^ 2 * straightenedSesqC aH bH R Uhat Vhat = 0 := by rfl

/-! ### 2. Helical Transverse Vector Field and Longitudinal Invariance (Section 4.1) -/

/-- Helical transverse propagation vector field
$Z = (T(\hat z) - \hat x \kappa T(\hat z) + \hat x \tau B(\hat z) - \hat y \tau N(\hat z))
\circ \Phi^{-1}$ on $\Omega$. -/
noncomputable def helicalTransverseField (aH bH R : ℝ) (p : Vec3) : Vec3 :=
  let q := unbendingInv aH bH R p
  helixTangent aH bH (q 2) -
    (q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
    (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2) -
    (q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2)

theorem helicalTransverseField_def (aH bH R : ℝ) :
    helicalTransverseField aH bH R = fun p ↦
      let q := unbendingInv aH bH R p
      helixTangent aH bH (q 2) -
        (q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
        (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2) -
        (q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2) := by rfl

theorem helicalTransverseField_apply (aH bH R : ℝ) (p : Vec3) :
    helicalTransverseField aH bH R p =
      helixTangent aH bH (unbendingInv aH bH R p 2) -
        (unbendingInv aH bH R p 0 * helixCurvature aH bH) •
          helixTangent aH bH (unbendingInv aH bH R p 2) +
        (unbendingInv aH bH R p 0 * helixTorsion aH bH) •
          helixBinormal aH bH (unbendingInv aH bH R p 2) -
        (unbendingInv aH bH R p 1 * helixTorsion aH bH) •
          helixNormal aH bH (unbendingInv aH bH R p 2) := by rfl

/-- Propagating helical transverse mode: $u = e^{\mathrm{i} \beta S} U$ solves the strong
Helmholtz boundary value problem on $\Omega$ and $Z \cdot \nabla U = 0$ throughout $\Omega$. -/
def IsPropagatingHelicalTransverseMode (aH bH R k : ℝ) (n : Vec3 → ℝ) (β : ℝ)
    (U : Vec3 → ℂ) : Prop :=
  SolvesHelmholtzBVP (helicalWaveguideSet aH bH R) k n
    (phaseAnsatz (β : ℂ) (arclengthPhase aH bH R) U) ∧
    ∀ p ∈ helicalWaveguideSet aH bH R,
      realDotCVec (helicalTransverseField aH bH R p) (cgrad U p) = 0

theorem isPropagatingHelicalTransverseMode_def (aH bH R k : ℝ) (n : Vec3 → ℝ) (β : ℝ)
    (U : Vec3 → ℂ) :
    IsPropagatingHelicalTransverseMode aH bH R k n β U =
      (SolvesHelmholtzBVP (helicalWaveguideSet aH bH R) k n
        (phaseAnsatz (β : ℂ) (arclengthPhase aH bH R) U) ∧
        ∀ p ∈ helicalWaveguideSet aH bH R,
          realDotCVec (helicalTransverseField aH bH R p) (cgrad U p) = 0) := by rfl

@[simp]
theorem isPropagatingHelicalTransverseMode_iff {aH bH R k : ℝ} {n : Vec3 → ℝ} {β : ℝ}
    {U : Vec3 → ℂ} :
    IsPropagatingHelicalTransverseMode aH bH R k n β U ↔
      SolvesHelmholtzBVP (helicalWaveguideSet aH bH R) k n
        (phaseAnsatz (β : ℂ) (arclengthPhase aH bH R) U) ∧
        ∀ p ∈ helicalWaveguideSet aH bH R,
          realDotCVec (helicalTransverseField aH bH R p) (cgrad U p) = 0 := by rfl

/-- Longitudinal $\hat z$-independence of a function $f$ on the straight cylinder $\hat\Omega$:
$f(\hat x, \hat y, \hat z_1) = f(\hat x, \hat y, \hat z_2)$ whenever both points lie in
`straightCylinderSet R`. -/
def IsZIndependentOnCylinder {α : Type*} (R : ℝ) (f : Vec3 → α) : Prop :=
  ∀ ⦃q₁ q₂ : Vec3⦄, q₁ ∈ straightCylinderSet R → q₂ ∈ straightCylinderSet R →
    q₁ 0 = q₂ 0 → q₁ 1 = q₂ 1 → f q₁ = f q₂

theorem isZIndependentOnCylinder_def {α : Type*} (R : ℝ) (f : Vec3 → α) :
    IsZIndependentOnCylinder R f =
      ∀ ⦃q₁ q₂ : Vec3⦄, q₁ ∈ straightCylinderSet R → q₂ ∈ straightCylinderSet R →
        q₁ 0 = q₂ 0 → q₁ 1 = q₂ 1 → f q₁ = f q₂ := by rfl

@[simp]
theorem isZIndependentOnCylinder_iff {α : Type*} {R : ℝ} {f : Vec3 → α} :
    IsZIndependentOnCylinder R f ↔
      ∀ ⦃q₁ q₂ : Vec3⦄, q₁ ∈ straightCylinderSet R → q₂ ∈ straightCylinderSet R →
        q₁ 0 = q₂ 0 → q₁ 1 = q₂ 1 → f q₁ = f q₂ := by rfl

/-! ### 3. Two-Dimensional Cross-Section Model and Eigenproblems (Section 4.2) -/

/-- Transverse Euclidean $2$-space $\mathbb{R}^2$ equipped with the standard $L^2$ inner
product. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Explicit coordinate constructor $(\hat x, \hat y) \in \mathbb{R}^2$ in `Vec2`. -/
noncomputable def vec2 (x y : ℝ) : Vec2 := toLp 2 ![x, y]

theorem vec2_def (x y : ℝ) : vec2 x y = toLp 2 ![x, y] := by rfl

@[simp] theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl
@[simp] theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- Transverse projection $(\hat x, \hat y, \hat z) \mapsto (\hat x, \hat y)$ from `Vec3` to
`Vec2`. -/
noncomputable def crossSectionProj (q : Vec3) : Vec2 := vec2 (q 0) (q 1)

theorem crossSectionProj_def (q : Vec3) : crossSectionProj q = vec2 (q 0) (q 1) := by rfl

@[simp] theorem crossSectionProj_zero (q : Vec3) : crossSectionProj q 0 = q 0 := by rfl
@[simp] theorem crossSectionProj_one (q : Vec3) : crossSectionProj q 1 = q 1 := by rfl

/-- Embedding $((\hat x, \hat y), \hat z) \mapsto (\hat x, \hat y, \hat z)$ of `Vec2 × ℝ` into
`Vec3`. -/
noncomputable def crossSectionEmbed (x : Vec2) (z : ℝ) : Vec3 := vec3 (x 0) (x 1) z

theorem crossSectionEmbed_def (x : Vec2) (z : ℝ) :
    crossSectionEmbed x z = vec3 (x 0) (x 1) z := by rfl

@[simp] theorem crossSectionEmbed_zero (x : Vec2) (z : ℝ) : crossSectionEmbed x z 0 = x 0 := by
  simp [crossSectionEmbed_def]

@[simp] theorem crossSectionEmbed_one (x : Vec2) (z : ℝ) : crossSectionEmbed x z 1 = x 1 := by
  simp [crossSectionEmbed_def]

@[simp] theorem crossSectionEmbed_two (x : Vec2) (z : ℝ) : crossSectionEmbed x z 2 = z := by
  simp [crossSectionEmbed_def]

@[simp]
theorem crossSectionProj_embed (x : Vec2) (z : ℝ) :
    crossSectionProj (crossSectionEmbed x z) = x := by
  ext i; fin_cases i <;> simp

/-- Uniform 2D cross-section open disk
$\hat D = \{(\hat x, \hat y) \in \mathbb{R}^2 : \hat x^2 + \hat y^2 < R^2\}$. -/
def crossSectionDiskSet (R : ℝ) : Set Vec2 := {x : Vec2 | x 0 ^ 2 + x 1 ^ 2 < R ^ 2}

theorem crossSectionDiskSet_def (R : ℝ) :
    crossSectionDiskSet R = {x : Vec2 | x 0 ^ 2 + x 1 ^ 2 < R ^ 2} := by rfl

@[simp]
theorem mem_crossSectionDiskSet_iff {R : ℝ} {x : Vec2} :
    x ∈ crossSectionDiskSet R ↔ x 0 ^ 2 + x 1 ^ 2 < R ^ 2 := by rfl

/-- `crossSectionDiskSet R` is an open subset of `Vec2`. -/
theorem isOpen_crossSectionDiskSet (R : ℝ) : IsOpen (crossSectionDiskSet R) :=
  isOpen_lt (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2))
    continuous_const

/-- Uniform 2D cross-section open disk $\hat D$ packaged as `Opens Vec2`. -/
def crossSectionDisk (R : ℝ) : Opens Vec2 := ⟨crossSectionDiskSet R, isOpen_crossSectionDiskSet R⟩

theorem crossSectionDisk_def (R : ℝ) :
    crossSectionDisk R = ⟨crossSectionDiskSet R, isOpen_crossSectionDiskSet R⟩ := by rfl

@[simp]
theorem coe_crossSectionDisk (R : ℝ) :
    (crossSectionDisk R : Set Vec2) = crossSectionDiskSet R := by rfl

@[simp]
theorem mem_crossSectionDisk_iff {R : ℝ} {x : Vec2} :
    x ∈ crossSectionDisk R ↔ x 0 ^ 2 + x 1 ^ 2 < R ^ 2 := by rfl

/-- Cross-sectional Jacobian factor $J(\hat x, \hat y) = |1 - \hat x \kappa|$ on $\mathbb{R}^2$. -/
noncomputable def jacobianFactor2D (aH bH : ℝ) (x : Vec2) : ℝ :=
  |1 - x 0 * helixCurvature aH bH|

theorem jacobianFactor2D_def (aH bH : ℝ) (x : Vec2) :
    jacobianFactor2D aH bH x = |1 - x 0 * helixCurvature aH bH| := by rfl

/-- Cross-sectional torsion-drift vector
$r(\hat x, \hat y) = J^{-2} (\tau \hat y, -\tau \hat x)^\top$ in `Vec2`. -/
noncomputable def torsionDrift2D (aH bH : ℝ) (x : Vec2) : Vec2 :=
  (jacobianFactor2D aH bH x)⁻¹ ^ 2 •
    vec2 (helixTorsion aH bH * x 1) (-(helixTorsion aH bH * x 0))

theorem torsionDrift2D_def (aH bH : ℝ) (x : Vec2) :
    torsionDrift2D aH bH x =
      (jacobianFactor2D aH bH x)⁻¹ ^ 2 •
        vec2 (helixTorsion aH bH * x 1) (-(helixTorsion aH bH * x 0)) := by rfl

@[simp]
theorem torsionDrift2D_zero (aH bH : ℝ) (x : Vec2) :
    torsionDrift2D aH bH x 0 =
      (jacobianFactor2D aH bH x)⁻¹ ^ 2 * (helixTorsion aH bH * x 1) := by
  simp [torsionDrift2D_def]

@[simp]
theorem torsionDrift2D_one (aH bH : ℝ) (x : Vec2) :
    torsionDrift2D aH bH x 1 =
      (jacobianFactor2D aH bH x)⁻¹ ^ 2 * (-(helixTorsion aH bH * x 0)) := by
  simp [torsionDrift2D_def]

/-- Cross-sectional $2 \times 2$ metric coefficient matrix
$\mathcal{A}(\hat x, \hat y) = J^{-2} \begin{bmatrix} J^2 + \tau^2 \hat y^2 & -\tau^2 \hat x \hat y
\\ -\tau^2 \hat x \hat y & J^2 + \tau^2 \hat x^2 \end{bmatrix}$. -/
noncomputable def reducedMetricMatrix2D (aH bH : ℝ) (x : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let J := jacobianFactor2D aH bH x
  let τ := helixTorsion aH bH
  (J⁻¹ ^ 2) • Matrix.of
    ![![J ^ 2 + τ ^ 2 * x 1 ^ 2, -(τ ^ 2 * x 0 * x 1)],
      ![-(τ ^ 2 * x 0 * x 1), J ^ 2 + τ ^ 2 * x 0 ^ 2]]

theorem reducedMetricMatrix2D_def (aH bH : ℝ) (x : Vec2) :
    reducedMetricMatrix2D aH bH x =
      let J := jacobianFactor2D aH bH x
      let τ := helixTorsion aH bH
      (J⁻¹ ^ 2) • Matrix.of
        ![![J ^ 2 + τ ^ 2 * x 1 ^ 2, -(τ ^ 2 * x 0 * x 1)],
          ![-(τ ^ 2 * x 0 * x 1), J ^ 2 + τ ^ 2 * x 0 ^ 2]] := by rfl

/-- Strong 2D quadratic eigenvalue boundary value problem on the cross section $\hat D$:
$\widehat{\mathrm{div}}(J \mathcal{A} \hat\nabla \hat U) +
\mathrm{i} \beta\,\widehat{\mathrm{div}}(J r \hat U) +
\mathrm{i} \beta J r \cdot \hat\nabla \hat U + J k^2 \hat n^2 \hat U = \beta^2 J^{-1} \hat U$
in $\hat D$, and $\hat U = 0$ on $\partial \hat D$. -/
def Solves2DStrongEigenproblem (aH bH R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ) (U2D : Vec2 → ℂ) : Prop :=
  (∀ x ∈ crossSectionDiskSet R,
      cdiv (fun y ↦ (jacobianFactor2D aH bH y : ℂ) •
        realMatMulCVec (reducedMetricMatrix2D aH bH y) (cgrad U2D y)) x +
        Complex.I * (β : ℂ) * cdiv (fun y ↦
          ((jacobianFactor2D aH bH y : ℂ) * U2D y) •
            realVecToCVec (torsionDrift2D aH bH y)) x +
        Complex.I * (β : ℂ) * (jacobianFactor2D aH bH x : ℂ) *
          realDotCVec (torsionDrift2D aH bH x) (cgrad U2D x) +
        ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) * U2D x =
        (β : ℂ) ^ 2 * ((jacobianFactor2D aH bH x)⁻¹ : ℂ) * U2D x) ∧
    (∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0)

theorem solves2DStrongEigenproblem_def (aH bH R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (U2D : Vec2 → ℂ) :
    Solves2DStrongEigenproblem aH bH R k n2D β U2D =
      ((∀ x ∈ crossSectionDiskSet R,
          cdiv (fun y ↦ (jacobianFactor2D aH bH y : ℂ) •
            realMatMulCVec (reducedMetricMatrix2D aH bH y) (cgrad U2D y)) x +
            Complex.I * (β : ℂ) * cdiv (fun y ↦
              ((jacobianFactor2D aH bH y : ℂ) * U2D y) •
                realVecToCVec (torsionDrift2D aH bH y)) x +
            Complex.I * (β : ℂ) * (jacobianFactor2D aH bH x : ℂ) *
              realDotCVec (torsionDrift2D aH bH x) (cgrad U2D x) +
            ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) * U2D x =
            (β : ℂ) ^ 2 * ((jacobianFactor2D aH bH x)⁻¹ : ℂ) * U2D x) ∧
        (∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0)) := by rfl

@[simp]
theorem solves2DStrongEigenproblem_iff {aH bH R k : ℝ} {n2D : Vec2 → ℝ} {β : ℝ}
    {U2D : Vec2 → ℂ} :
    Solves2DStrongEigenproblem aH bH R k n2D β U2D ↔
      (∀ x ∈ crossSectionDiskSet R,
          cdiv (fun y ↦ (jacobianFactor2D aH bH y : ℂ) •
            realMatMulCVec (reducedMetricMatrix2D aH bH y) (cgrad U2D y)) x +
            Complex.I * (β : ℂ) * cdiv (fun y ↦
              ((jacobianFactor2D aH bH y : ℂ) * U2D y) •
                realVecToCVec (torsionDrift2D aH bH y)) x +
            Complex.I * (β : ℂ) * (jacobianFactor2D aH bH x : ℂ) *
              realDotCVec (torsionDrift2D aH bH x) (cgrad U2D x) +
            ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) * U2D x =
            (β : ℂ) ^ 2 * ((jacobianFactor2D aH bH x)⁻¹ : ℂ) * U2D x) ∧
        (∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0) := by rfl

/-- Complex Sobolev gradient $\nabla u = \nabla(\mathrm{Re}\,u) + \mathrm{i} \nabla(\mathrm{Im}\,u)$
of $u \in H^1(\Omega; \mathbb{C})$ (`TauCeti.W12Complex volume Ω`). -/
noncomputable def w12ComplexGrad {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.W12Complex volume Ω) (x : EuclideanSpace ℝ (Fin d)) : CVec d :=
  realVecToCVec (TauCeti.W12Complex.gradRe u x) +
    Complex.I • realVecToCVec (TauCeti.W12Complex.gradIm u x)

theorem w12ComplexGrad_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.W12Complex volume Ω) :
    w12ComplexGrad u = fun x ↦
      realVecToCVec (TauCeti.W12Complex.gradRe u x) +
        Complex.I • realVecToCVec (TauCeti.W12Complex.gradIm u x) := by rfl

@[simp]
theorem w12ComplexGrad_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.W12Complex volume Ω) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    w12ComplexGrad u x i =
      (TauCeti.W12Complex.gradRe u x i : ℂ) +
        Complex.I * (TauCeti.W12Complex.gradIm u x i : ℂ) := by
  simp [w12ComplexGrad_def]

/-- Two-dimensional stiffness-minus-mass sesquilinear form
$(J \mathcal{A} \hat\nabla \hat U, \hat\nabla \hat V)_{\hat D}
- (J k^2 \hat n^2 \hat U, \hat V)_{\hat D}$ on $H^1(\hat D) \times H^1(\hat D)$. -/
noncomputable def sesqA2D (aH bH R k : ℝ) (n2D : Vec2 → ℝ)
    (Uhat Vhat : TauCeti.W12Complex volume (crossSectionDisk R)) : ℂ :=
  l2Inner (crossSectionDiskSet R)
    (fun x ↦ (jacobianFactor2D aH bH x : ℂ) •
      realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x))
    (w12ComplexGrad Vhat) -
    l2Inner (crossSectionDiskSet R)
      (fun x ↦ ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
        TauCeti.W12Complex.value Uhat x)
      (TauCeti.W12Complex.value Vhat)

theorem sesqA2D_def (aH bH R k : ℝ) (n2D : Vec2 → ℝ)
    (Uhat Vhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    sesqA2D aH bH R k n2D Uhat Vhat =
      l2Inner (crossSectionDiskSet R)
        (fun x ↦ (jacobianFactor2D aH bH x : ℂ) •
          realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x))
        (w12ComplexGrad Vhat) -
        l2Inner (crossSectionDiskSet R)
          (fun x ↦ ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
            TauCeti.W12Complex.value Uhat x)
          (TauCeti.W12Complex.value Vhat) := by rfl

/-- Two-dimensional gyroscopic sesquilinear form
$\mathrm{i} [(J \hat U, r \cdot \hat\nabla \hat V)_{\hat D} -
(J r \cdot \hat\nabla \hat U, \hat V)_{\hat D}]$ on $H^1(\hat D) \times H^1(\hat D)$. -/
noncomputable def sesqB2D (aH bH R : ℝ)
    (Uhat Vhat : TauCeti.W12Complex volume (crossSectionDisk R)) : ℂ :=
  Complex.I * (l2Inner (crossSectionDiskSet R)
    (fun x ↦ (jacobianFactor2D aH bH x : ℂ) * TauCeti.W12Complex.value Uhat x)
    (fun x ↦ realDotCVec (torsionDrift2D aH bH x) (w12ComplexGrad Vhat x)) -
    l2Inner (crossSectionDiskSet R)
      (fun x ↦ (jacobianFactor2D aH bH x : ℂ) *
        realDotCVec (torsionDrift2D aH bH x) (w12ComplexGrad Uhat x))
      (TauCeti.W12Complex.value Vhat))

theorem sesqB2D_def (aH bH R : ℝ)
    (Uhat Vhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    sesqB2D aH bH R Uhat Vhat =
      Complex.I * (l2Inner (crossSectionDiskSet R)
        (fun x ↦ (jacobianFactor2D aH bH x : ℂ) * TauCeti.W12Complex.value Uhat x)
        (fun x ↦ realDotCVec (torsionDrift2D aH bH x) (w12ComplexGrad Vhat x)) -
        l2Inner (crossSectionDiskSet R)
          (fun x ↦ (jacobianFactor2D aH bH x : ℂ) *
            realDotCVec (torsionDrift2D aH bH x) (w12ComplexGrad Uhat x))
          (TauCeti.W12Complex.value Vhat)) := by rfl

/-- Two-dimensional quadratic mass sesquilinear form
$(J^{-1} \hat U, \hat V)_{\hat D}$ on $H^1(\hat D) \times H^1(\hat D)$. -/
noncomputable def sesqC2D (aH bH R : ℝ)
    (Uhat Vhat : TauCeti.W12Complex volume (crossSectionDisk R)) : ℂ :=
  l2Inner (crossSectionDiskSet R)
    (fun x ↦ ((jacobianFactor2D aH bH x)⁻¹ : ℂ) * TauCeti.W12Complex.value Uhat x)
    (TauCeti.W12Complex.value Vhat)

theorem sesqC2D_def (aH bH R : ℝ)
    (Uhat Vhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    sesqC2D aH bH R Uhat Vhat =
      l2Inner (crossSectionDiskSet R)
        (fun x ↦ ((jacobianFactor2D aH bH x)⁻¹ : ℂ) * TauCeti.W12Complex.value Uhat x)
        (TauCeti.W12Complex.value Vhat) := by rfl

/-- Weak 2D quadratic eigenproblem on $H_0^1(\hat D)$:
$\hat U \in H_0^1(\hat D)$ and for all $\hat V \in H_0^1(\hat D)$,
$(J \mathcal{A} \hat\nabla \hat U, \hat\nabla \hat V)_{\hat D}
- (J k^2 \hat n^2 \hat U, \hat V)_{\hat D}
+ \beta \mathrm{i} [(J \hat U, r \cdot \hat\nabla \hat V)_{\hat D}
- (J r \cdot \hat\nabla \hat U, \hat V)_{\hat D}]
+ \beta^2 (J^{-1} \hat U, \hat V)_{\hat D} = 0$. -/
def Solves2DWeakEigenproblem (aH bH R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) : Prop :=
  Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
    ∀ Vhat : TauCeti.W12Complex volume (crossSectionDisk R),
      Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) →
        sesqA2D aH bH R k n2D Uhat Vhat +
          (β : ℂ) * sesqB2D aH bH R Uhat Vhat +
          (β : ℂ) ^ 2 * sesqC2D aH bH R Uhat Vhat = 0

theorem solves2DWeakEigenproblem_def (aH bH R k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    Solves2DWeakEigenproblem aH bH R k n2D β Uhat =
      (Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
        ∀ Vhat : TauCeti.W12Complex volume (crossSectionDisk R),
          Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) →
            sesqA2D aH bH R k n2D Uhat Vhat +
              (β : ℂ) * sesqB2D aH bH R Uhat Vhat +
              (β : ℂ) ^ 2 * sesqC2D aH bH R Uhat Vhat = 0) := by rfl

@[simp]
theorem solves2DWeakEigenproblem_iff {aH bH R k : ℝ} {n2D : Vec2 → ℝ} {β : ℝ}
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)} :
    Solves2DWeakEigenproblem aH bH R k n2D β Uhat ↔
      Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧
        ∀ Vhat : TauCeti.W12Complex volume (crossSectionDisk R),
          Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) →
            sesqA2D aH bH R k n2D Uhat Vhat +
              (β : ℂ) * sesqB2D aH bH R Uhat Vhat +
              (β : ℂ) ^ 2 * sesqC2D aH bH R Uhat Vhat = 0 := by rfl

/-- Cylindrical extension $(\hat x, \hat y, \hat z) \mapsto \hat U(\hat x, \hat y)$ of a 2D
Sobolev mode $\hat U \in H^1(\hat D)$ to the straight cylinder $\hat\Omega$. -/
noncomputable def lift2DToCylinder {R : ℝ}
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) (q : Vec3) : ℂ :=
  TauCeti.W12Complex.value Uhat (crossSectionProj q)

theorem lift2DToCylinder_def {R : ℝ} (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    lift2DToCylinder Uhat = fun q ↦ TauCeti.W12Complex.value Uhat (crossSectionProj q) := by rfl

@[simp]
theorem lift2DToCylinder_apply {R : ℝ}
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) (q : Vec3) :
    lift2DToCylinder Uhat q = TauCeti.W12Complex.value Uhat (crossSectionProj q) := by rfl

/-- Pullback $U = \hat U \circ \Phi^{-1}$ of a 2D cross-sectional Sobolev mode
$\hat U \in H^1(\hat D)$ to the 3D helical waveguide $\Omega$. -/
noncomputable def lift2DToHelix (aH bH R : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) (p : Vec3) : ℂ :=
  lift2DToCylinder Uhat (unbendingInv aH bH R p)

theorem lift2DToHelix_def (aH bH R : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    lift2DToHelix aH bH R Uhat = fun p ↦ lift2DToCylinder Uhat (unbendingInv aH bH R p) := by rfl

@[simp]
theorem lift2DToHelix_apply (aH bH R : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) (p : Vec3) :
    lift2DToHelix aH bH R Uhat p =
      TauCeti.W12Complex.value Uhat (crossSectionProj (unbendingInv aH bH R p)) := by rfl

end Papers.arxiv_2506_03276
