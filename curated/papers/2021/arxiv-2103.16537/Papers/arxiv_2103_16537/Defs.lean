module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Gradient

/-!
# Core Definitions for PDE-Based Shape Registration

Shared mathematical carriers, geometric functionals, Hamilton–Jacobi–Bellman operators, and
finite-difference scheme definitions for `arXiv:2103.16537`.

## Main declarations

* `Papers.arxiv_2103_16537.IsC1Immersion`, `curveLength`, `srvt`, `invSrvt`, `srvDist`,
  `PreShapeSpace`, `IsPosDiffeo01`, `IsAdmissibleReparam`, `srvObjective`, `srvConvexObjective`:
  Square-Root-Velocity-Transform (SRVT), pre-shape space, orientation-preserving diffeomorphisms,
  and relaxed reparametrisations.
* `Papers.arxiv_2103_16537.IsAdmissiblePathTo`, `pathActionOn`, `variationalObjective`,
  `timeValueFunction`, `valueFunction`, `IsAdmissibleDirectionSet`, `IsCompactDirectionSet`,
  `lpDirectionSphere`, `hamiltonianEReal`, `hamiltonian`, `IsHJBSubsolution`,
  `IsHJBSupersolution`, `IsHJBViscositySolution`: dynamic programming value function, admissible
  direction sets, and stationary HJB viscosity solutions on $(0, 1]^2$.
* `Papers.arxiv_2103_16537.gridStep`, `grid01`, `gridInterior`, `IsValidInterpFamily`,
  `IsCausalInterpFamily`, `duSchemeOp`, `IsDuSchemeSolution`, `duSqSchemeRhs`,
  `IsDuSqSchemeSolution`, `IsDiscreteDirectionFamily`, `ddpSchemeOp`, `IsDdpSchemeSolution`,
  `ConvergesOnGrid`: numerical discretisations and monotone HJB schemes on $[0, 1]_h^2$.

## Source correspondence

* `chapters/preliminaries.tex`: `\label{eq:SRVT}`, `\label{eq:Jdef}`.
* `chapters/problem.tex`: `\label{eq:prob}`.
* `chapters/value.tex`: `\label{eq:value}`, `\label{eq:hjb}`.
* `chapters/dphjb.tex`: `\label{eq:scheme}`, `\label{eq:ddp}`.
* `chapters/appendix.tex`: `\label{eq:scheme3}`, `\label{asm:ah}`.

## Formalization notes

See `Papers/arxiv_2103_16537/README.md#formalization-notes` for statement discrepancies regarding
unbounded direction sets in `thm:hjb` and causal stencil localisation in `asm:g`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 1: Ambient Coordinates and Domains -/

/-- The closed unit parameter interval $I = [0, 1]$. -/
def unitInterval01 : Set ℝ := Set.Icc 0 1

/-- Definitional unfolding of `unitInterval01`. -/
theorem unitInterval01_def : unitInterval01 = Set.Icc 0 1 := by rfl

@[simp]
theorem mem_unitInterval01_iff {t : ℝ} : t ∈ unitInterval01 ↔ 0 ≤ t ∧ t ≤ 1 := by rfl

/-- Constructor for a point $(x_1, x_2)$ in Euclidean $\mathbb{R}^2$. -/
def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₁, x₂]

/-- Definitional unfolding of `vec2`. -/
theorem vec2_def (x₁ x₂ : ℝ) : vec2 x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := by rfl

@[simp]
theorem vec2_zero_apply (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := by rfl

@[simp]
theorem vec2_one_apply (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := by rfl

@[simp]
theorem vec2_zero_zero : vec2 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- Eta reconstruction of a point in Euclidean $\mathbb{R}^2$ from its coordinates. -/
theorem vec2_eta (x : EuclideanSpace ℝ (Fin 2)) : vec2 (x 0) (x 1) = x := by
  ext i; fin_cases i <;> rfl

/-- The unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
def box01 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ unitInterval01 ∧ x 1 ∈ unitInterval01}

/-- Definitional unfolding of `box01`. -/
theorem box01_def : box01 = {x | x 0 ∈ unitInterval01 ∧ x 1 ∈ unitInterval01} := by rfl

@[simp]
theorem mem_box01_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ box01 ↔ (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by rfl

/-- The half-open HJB PDE domain $(0, 1]^2 \subseteq \mathbb{R}^2$. -/
def hjbDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioc 0 1 ∧ x 1 ∈ Set.Ioc 0 1}

/-- Definitional unfolding of `hjbDomain`. -/
theorem hjbDomain_def : hjbDomain = {x | x 0 ∈ Set.Ioc 0 1 ∧ x 1 ∈ Set.Ioc 0 1} := by rfl

@[simp]
theorem mem_hjbDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hjbDomain ↔ (0 < x 0 ∧ x 0 ≤ 1) ∧ (0 < x 1 ∧ x 1 ≤ 1) := by rfl

/-- The inflow boundary $\partial_0 [0, 1]^2 = (\{0\} \times [0, 1]) \cup ([0, 1] \times \{0\})$. -/
def inflowBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ box01 | x 0 = 0 ∨ x 1 = 0}

/-- Definitional unfolding of `inflowBoundary`. -/
theorem inflowBoundary_def : inflowBoundary = {x ∈ box01 | x 0 = 0 ∨ x 1 = 0} := by rfl

@[simp]
theorem mem_inflowBoundary_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ inflowBoundary ↔ x ∈ box01 ∧ (x 0 = 0 ∨ x 1 = 0) := by rfl

/-- The non-negative quadrant $\mathbb{R}_{\ge 0}^2 \subseteq \mathbb{R}^2$. -/
def nonnegQuadrant : Set (EuclideanSpace ℝ (Fin 2)) :=
  {α | 0 ≤ α 0 ∧ 0 ≤ α 1}

/-- Definitional unfolding of `nonnegQuadrant`. -/
theorem nonnegQuadrant_def : nonnegQuadrant = {α | 0 ≤ α 0 ∧ 0 ≤ α 1} := by rfl

@[simp]
theorem mem_nonnegQuadrant_iff {α : EuclideanSpace ℝ (Fin 2)} :
    α ∈ nonnegQuadrant ↔ 0 ≤ α 0 ∧ 0 ≤ α 1 := by rfl

/-- Coordinatewise partial order $x \le y$ on $\mathbb{R}^2$. -/
def CoordLe (x y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x 0 ≤ y 0 ∧ x 1 ≤ y 1

/-- Definitional unfolding of `CoordLe`. -/
theorem coordLe_def (x y : EuclideanSpace ℝ (Fin 2)) :
    CoordLe x y = (x 0 ≤ y 0 ∧ x 1 ≤ y 1) := by rfl

@[simp]
theorem coordLe_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    CoordLe x y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 := by rfl

/-- Elementwise strict inequality $x_1 < y_1 \wedge x_2 < y_2$ on $\mathbb{R}^2$. -/
def CoordLt (x y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x 0 < y 0 ∧ x 1 < y 1

/-- Definitional unfolding of `CoordLt`. -/
theorem coordLt_def (x y : EuclideanSpace ℝ (Fin 2)) :
    CoordLt x y = (x 0 < y 0 ∧ x 1 < y 1) := by rfl

@[simp]
theorem coordLt_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    CoordLt x y ↔ x 0 < y 0 ∧ x 1 < y 1 := by rfl

/-! ### Section 2: Square-Root-Velocity-Transform and Shape Space Carriers -/

/-- Space $\mathrm{Imm}(I; \mathbb{R}^d)$ of $C^1$ immersions of $I = [0, 1]$ into $\mathbb{R}^d$
with nowhere-vanishing velocity on $[0, 1]$. -/
def IsC1Immersion (d : ℕ) (c : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiffOn ℝ 1 c unitInterval01 ∧ ∀ t ∈ unitInterval01, derivWithin c unitInterval01 t ≠ 0

/-- Definitional unfolding of `IsC1Immersion`. -/
theorem isC1Immersion_def (d : ℕ) (c : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsC1Immersion d c =
      (ContDiffOn ℝ 1 c unitInterval01 ∧
        ∀ t ∈ unitInterval01, derivWithin c unitInterval01 t ≠ 0) := by rfl

@[simp]
theorem isC1Immersion_iff {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsC1Immersion d c ↔
      ContDiffOn ℝ 1 c unitInterval01 ∧
        ∀ t ∈ unitInterval01, derivWithin c unitInterval01 t ≠ 0 := by rfl

/-- Subtype of $C^1$ immersions $c : I \to \mathbb{R}^d$. -/
abbrev ImmersionCurve (d : ℕ) : Type :=
  {c : ℝ → EuclideanSpace ℝ (Fin d) // IsC1Immersion d c}

/-- Arc length $\mathrm{Length}(c) = \int_0^1 \lVert \dot{c}(t) \rVert \, dt$ of a curve on
$I = [0, 1]$. -/
def curveLength {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖derivWithin c unitInterval01 t‖

/-- Definitional unfolding of `curveLength`. -/
theorem curveLength_def {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) :
    curveLength c = ∫ t in (0 : ℝ)..1, ‖derivWithin c unitInterval01 t‖ := by rfl

/-- Scaled Square-Root-Velocity-Transform (SRVT)
$Q(c)(t) = \mathrm{Length}(c)^{-1/2} \lVert \dot{c}(t) \rVert^{-1/2} \dot{c}(t)$. -/
def srvt {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (curveLength c))⁻¹ •
    ((Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹ • derivWithin c unitInterval01 t)

/-- Definitional unfolding of `srvt`. -/
theorem srvt_def {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    srvt c t =
      (Real.sqrt (curveLength c))⁻¹ •
        ((Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹ • derivWithin c unitInterval01 t) := by rfl

/-- Inverse Square-Root-Velocity-Transform
$Q^{-1}(q)(t) = \int_0^t \lVert q(s) \rVert q(s) \, ds$. -/
def invSrvt {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ s in (0 : ℝ)..t, ‖q s‖ • q s

/-- Definitional unfolding of `invSrvt`. -/
theorem invSrvt_def {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    invSrvt q t = ∫ s in (0 : ℝ)..t, ‖q s‖ • q s := by rfl

/-- $L^2(I; \mathbb{R}^d)$ inner product $\int_0^1 \langle Q(c_1)(t), Q(c_2)(t) \rangle \, dt$ of
two SRVTs. -/
def srvInner {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..1, ⟪srvt c₁ t, srvt c₂ t⟫_ℝ

/-- Definitional unfolding of `srvInner`. -/
theorem srvInner_def {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    srvInner c₁ c₂ = ∫ t in (0 : ℝ)..1, ⟪srvt c₁ t, srvt c₂ t⟫_ℝ := by rfl

/-- Scaled Square-Root-Velocity (SRV) distance
$\mathrm{dist}(c_1, c_2) = \arccos(\int_0^1 \langle Q(c_1)(t), Q(c_2)(t)\rangle \, dt)$. -/
def srvDist {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.arccos (srvInner c₁ c₂)

/-- Definitional unfolding of `srvDist`. -/
theorem srvDist_def {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    srvDist c₁ c₂ = Real.arccos (srvInner c₁ c₂) := by rfl

/-- Equivalence of curves on $[0, 1]$ up to translations and positive scalings in $\mathbb{R}^d$. -/
def PreShapeEquiv {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (lam : ℝ) (b : EuclideanSpace ℝ (Fin d)),
    0 < lam ∧ ∀ t ∈ unitInterval01, c₂ t = lam • c₁ t + b

/-- Definitional unfolding of `PreShapeEquiv`. -/
theorem preShapeEquiv_def {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    PreShapeEquiv c₁ c₂ =
      (∃ (lam : ℝ) (b : EuclideanSpace ℝ (Fin d)),
        0 < lam ∧ ∀ t ∈ unitInterval01, c₂ t = lam • c₁ t + b) := by rfl

@[simp]
theorem preShapeEquiv_iff {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} :
    PreShapeEquiv c₁ c₂ ↔
      ∃ (lam : ℝ) (b : EuclideanSpace ℝ (Fin d)),
        0 < lam ∧ ∀ t ∈ unitInterval01, c₂ t = lam • c₁ t + b := by rfl

/-- Setoid on `ImmersionCurve d` induced by the group $G$ of translations and positive scalings. -/
def preShapeSetoid (d : ℕ) : Setoid (ImmersionCurve d) where
  r c₁ c₂ := PreShapeEquiv c₁.1 c₂.1
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro c
      exact ⟨1, 0, one_pos, fun t _ ↦ by simp⟩
    · rintro c₁ c₂ ⟨lam, b, hlam, h⟩
      refine ⟨lam⁻¹, -(lam⁻¹ • b), inv_pos.mpr hlam, fun t ht ↦ ?_⟩
      rw [h t ht, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_neg_cancel_right]
    · rintro c₁ c₂ c₃ ⟨lam₁, b₁, hlam₁, h₁⟩ ⟨lam₂, b₂, hlam₂, h₂⟩
      refine ⟨lam₂ * lam₁, lam₂ • b₁ + b₂, mul_pos hlam₂ hlam₁, fun t ht ↦ ?_⟩
      rw [h₂ t ht, h₁ t ht, smul_add, smul_smul, add_assoc]

/-- The pre-shape space $\mathrm{Imm}(I; \mathbb{R}^d) / G$. -/
abbrev PreShapeSpace (d : ℕ) : Type :=
  Quotient (preShapeSetoid d)

/-- Spherical linear interpolation weight $w(\tau) = \sin(\tau \theta) / \sin(\theta)$ with
continuous limit $\tau$ when $\sin(\theta) = 0$. -/
def slerpWeight (θ τ : ℝ) : ℝ :=
  if Real.sin θ = 0 then τ else Real.sin (τ * θ) / Real.sin θ

/-- Definitional unfolding of `slerpWeight`. -/
theorem slerpWeight_def (θ τ : ℝ) :
    slerpWeight θ τ = if Real.sin θ = 0 then τ else Real.sin (τ * θ) / Real.sin θ := by rfl

@[simp]
theorem slerpWeight_of_sin_ne_zero {θ : ℝ} (hθ : Real.sin θ ≠ 0) (τ : ℝ) :
    slerpWeight θ τ = Real.sin (τ * θ) / Real.sin θ := by
  simp [slerpWeight, hθ]

/-- Explicit pre-shape geodesic curve representative
$c_\tau = Q^{-1}(w(1 - \tau) Q(c_1) + w(\tau) Q(c_2))$. -/
def preShapeGeodesicCurve {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  invSrvt (fun t ↦
    slerpWeight (srvDist c₁ c₂) (1 - τ) • srvt c₁ t +
      slerpWeight (srvDist c₁ c₂) τ • srvt c₂ t)

/-- Definitional unfolding of `preShapeGeodesicCurve`. -/
theorem preShapeGeodesicCurve_def {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    preShapeGeodesicCurve c₁ c₂ τ =
      invSrvt (fun t ↦
        slerpWeight (srvDist c₁ c₂) (1 - τ) • srvt c₁ t +
          slerpWeight (srvDist c₁ c₂) τ • srvt c₂ t) := by rfl

/-- Orientation-preserving smooth diffeomorphisms $\mathrm{Diff}_+(I)$ of $I = [0, 1]$:
$\varphi \in C^\infty(I)$ with $\varphi(0) = 0$, $\varphi(1) = 1$, and $\varphi'(t) > 0$ on $I$. -/
def IsPosDiffeo01 (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) φ unitInterval01 ∧
    φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ unitInterval01, 0 < derivWithin φ unitInterval01 t

/-- Definitional unfolding of `IsPosDiffeo01`. -/
theorem isPosDiffeo01_def (φ : ℝ → ℝ) :
    IsPosDiffeo01 φ =
      (ContDiffOn ℝ (⊤ : ℕ∞) φ unitInterval01 ∧
        φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ unitInterval01, 0 < derivWithin φ unitInterval01 t) := by rfl

@[simp]
theorem isPosDiffeo01_iff {φ : ℝ → ℝ} :
    IsPosDiffeo01 φ ↔
      ContDiffOn ℝ (⊤ : ℕ∞) φ unitInterval01 ∧
        φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ unitInterval01, 0 < derivWithin φ unitInterval01 t := by rfl

/-- Unquotiented shape distance over smooth orientation-preserving diffeomorphisms
$\mathrm{Diff}_+(I)$. -/
def shapeDistCurves {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ,
    IsPosDiffeo01 φ₁ ∧ IsPosDiffeo01 φ₂ ∧ r = srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂)}

/-- Definitional unfolding of `shapeDistCurves`. -/
theorem shapeDistCurves_def {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    shapeDistCurves c₁ c₂ =
      sInf {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ,
        IsPosDiffeo01 φ₁ ∧ IsPosDiffeo01 φ₂ ∧ r = srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂)} := by rfl

/-- Relaxed reparametrisation space
$\Phi = \{\varphi \in AC(I) : \varphi(0) = 0, \varphi(1) = 1, \varphi'(t) \ge 0 \text{ a.e.}\}$. -/
def IsAdmissibleReparam (φ : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval φ 0 1 ∧
    φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ᵐ t ∂volume.restrict unitInterval01, 0 ≤ deriv φ t

/-- Definitional unfolding of `IsAdmissibleReparam`. -/
theorem isAdmissibleReparam_def (φ : ℝ → ℝ) :
    IsAdmissibleReparam φ =
      (AbsolutelyContinuousOnInterval φ 0 1 ∧
        φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ᵐ t ∂volume.restrict unitInterval01, 0 ≤ deriv φ t) := by rfl

@[simp]
theorem isAdmissibleReparam_iff {φ : ℝ → ℝ} :
    IsAdmissibleReparam φ ↔
      AbsolutelyContinuousOnInterval φ 0 1 ∧
        φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ᵐ t ∂volume.restrict unitInterval01, 0 ≤ deriv φ t := by rfl

/-- Explicit SRV registration functional $J(\varphi_1, \varphi_2)$. -/
def srvObjective {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) (φ₁ φ₂ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv φ₁ t * deriv φ₂ t)

/-- Definitional unfolding of `srvObjective`. -/
theorem srvObjective_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) (φ₁ φ₂ : ℝ → ℝ) :
    srvObjective q₁ q₂ φ₁ φ₂ =
      ∫ t in (0 : ℝ)..1, ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv φ₁ t * deriv φ₂ t) := by rfl

/-- Convexified SRV registration functional $J_c(\varphi_1, \varphi_2)$ with non-negative
truncated inner product. -/
def srvConvexObjective {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) (φ₁ φ₂ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, max (⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) 0 * Real.sqrt (deriv φ₁ t * deriv φ₂ t)

/-- Definitional unfolding of `srvConvexObjective`. -/
theorem srvConvexObjective_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) (φ₁ φ₂ : ℝ → ℝ) :
    srvConvexObjective q₁ q₂ φ₁ φ₂ =
      ∫ t in (0 : ℝ)..1,
        max (⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) 0 * Real.sqrt (deriv φ₁ t * deriv φ₂ t) := by rfl

/-! ### Section 3: Dynamic Programming Value Function and Stationary HJB Equation -/

/-- Admissible path set $\mathcal{A}(t, x)$ of absolutely continuous monotone trajectories
$\varphi \in AC(I; \mathbb{R}^2)$ with $\varphi(0) = 0$, $\varphi(t) = x$, and $\varphi'(s) \ge 0$
for almost every $s \in I$. -/
def IsAdmissiblePathTo (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  AbsolutelyContinuousOnInterval φ 0 1 ∧
    φ 0 = 0 ∧
    φ t = x ∧
    ∀ᵐ s ∂volume.restrict unitInterval01,
      0 ≤ deriv (fun τ ↦ φ τ 0) s ∧ 0 ≤ deriv (fun τ ↦ φ τ 1) s

/-- Definitional unfolding of `IsAdmissiblePathTo`. -/
theorem isAdmissiblePathTo_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsAdmissiblePathTo t x φ =
      (AbsolutelyContinuousOnInterval φ 0 1 ∧
        φ 0 = 0 ∧
        φ t = x ∧
        ∀ᵐ s ∂volume.restrict unitInterval01,
          0 ≤ deriv (fun τ ↦ φ τ 0) s ∧ 0 ≤ deriv (fun τ ↦ φ τ 1) s) := by rfl

@[simp]
theorem isAdmissiblePathTo_iff {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsAdmissiblePathTo t x φ ↔
      AbsolutelyContinuousOnInterval φ 0 1 ∧
        φ 0 = 0 ∧
        φ t = x ∧
        ∀ᵐ s ∂volume.restrict unitInterval01,
          0 ≤ deriv (fun τ ↦ φ τ 0) s ∧ 0 ≤ deriv (fun τ ↦ φ τ 1) s := by rfl

/-- Action integral $\int_a^b f(\varphi(s)) \sqrt{\varphi_1'(s)\varphi_2'(s)} \, ds$
over $[a, b]$. -/
def pathActionOn (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a b : ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ s in a..b, f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s)

/-- Definitional unfolding of `pathActionOn`. -/
theorem pathActionOn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a b : ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    pathActionOn f a b φ =
      ∫ s in a..b, f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) := by
  rfl

/-- Variational objective $J(\varphi)$ on $[0, 1]$. -/
def variationalObjective (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pathActionOn f 0 1 φ

/-- Definitional unfolding of `variationalObjective`. -/
theorem variationalObjective_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    variationalObjective f φ = pathActionOn f 0 1 φ := by rfl

/-- Time-parametrised value function $u(t, x)$ over admissible trajectories ending at $x$. -/
def timeValueFunction (f : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup (pathActionOn f 0 t '' {φ | IsAdmissiblePathTo t x φ})

/-- Definitional unfolding of `timeValueFunction`. -/
theorem timeValueFunction_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    timeValueFunction f t x = sSup (pathActionOn f 0 t '' {φ | IsAdmissiblePathTo t x φ}) := by
  rfl

/-- Stationary value function $u(x) = u(1, x)$ on $[0, 1]^2$. -/
def valueFunction (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  timeValueFunction f 1 x

/-- Definitional unfolding of `valueFunction`. -/
theorem valueFunction_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    valueFunction f x = timeValueFunction f 1 x := by rfl

/-- Non-negative conic hull $\mathrm{cone}(A) = \{c \alpha : c \ge 0, \alpha \in A\}$. -/
def coneSet (A : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∃ (c : ℝ) (α : EuclideanSpace ℝ (Fin 2)), 0 ≤ c ∧ α ∈ A ∧ y = c • α}

/-- Definitional unfolding of `coneSet`. -/
theorem coneSet_def (A : Set (EuclideanSpace ℝ (Fin 2))) :
    coneSet A = {y | ∃ (c : ℝ) (α : EuclideanSpace ℝ (Fin 2)), 0 ≤ c ∧ α ∈ A ∧ y = c • α} := by
  rfl

@[simp]
theorem mem_coneSet_iff {A : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ coneSet A ↔ ∃ (c : ℝ) (α : EuclideanSpace ℝ (Fin 2)), 0 ≤ c ∧ α ∈ A ∧ y = c • α := by rfl

/-- Closed conic hull $\overline{\mathrm{cone}}(A) = \mathrm{cl}(\mathrm{cone}(A))$. -/
def closedCone (A : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closure (coneSet A)

/-- Definitional unfolding of `closedCone`. -/
theorem closedCone_def (A : Set (EuclideanSpace ℝ (Fin 2))) :
    closedCone A = closure (coneSet A) := by rfl

/-- Admissible direction set $A \subseteq \mathbb{R}_{\ge 0}^2$ with dense conic hull
$\overline{\mathrm{cone}}(A) = \mathbb{R}_{\ge 0}^2$ and positive norm lower bound. -/
def IsAdmissibleDirectionSet (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  A ⊆ nonnegQuadrant ∧ closedCone A = nonnegQuadrant ∧ ∃ c > 0, ∀ α ∈ A, c ≤ ‖α‖

/-- Definitional unfolding of `IsAdmissibleDirectionSet`. -/
theorem isAdmissibleDirectionSet_def (A : Set (EuclideanSpace ℝ (Fin 2))) :
    IsAdmissibleDirectionSet A =
      (A ⊆ nonnegQuadrant ∧ closedCone A = nonnegQuadrant ∧ ∃ c > 0, ∀ α ∈ A, c ≤ ‖α‖) := by rfl

@[simp]
theorem isAdmissibleDirectionSet_iff {A : Set (EuclideanSpace ℝ (Fin 2))} :
    IsAdmissibleDirectionSet A ↔
      A ⊆ nonnegQuadrant ∧ closedCone A = nonnegQuadrant ∧ ∃ c > 0, ∀ α ∈ A, c ≤ ‖α‖ := by rfl

/-- Compact admissible direction set $A \subseteq \mathbb{R}_{\ge 0}^2$. -/
def IsCompactDirectionSet (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsAdmissibleDirectionSet A ∧ IsCompact A

/-- Definitional unfolding of `IsCompactDirectionSet`. -/
theorem isCompactDirectionSet_def (A : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCompactDirectionSet A = (IsAdmissibleDirectionSet A ∧ IsCompact A) := by rfl

@[simp]
theorem isCompactDirectionSet_iff {A : Set (EuclideanSpace ℝ (Fin 2))} :
    IsCompactDirectionSet A ↔ IsAdmissibleDirectionSet A ∧ IsCompact A := by rfl

/-- Positive quadrant $\ell^r$ sphere
$A_r(c) = \{\alpha \in \mathbb{R}_{\ge 0}^2 \mid \lVert\alpha\rVert_r = c\}$. -/
def lpDirectionSphere (r : ℝ≥0∞) (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {α ∈ nonnegQuadrant | ‖WithLp.toLp r (WithLp.ofLp α)‖ = c}

/-- Definitional unfolding of `lpDirectionSphere`. -/
theorem lpDirectionSphere_def (r : ℝ≥0∞) (c : ℝ) :
    lpDirectionSphere r c = {α ∈ nonnegQuadrant | ‖WithLp.toLp r (WithLp.ofLp α)‖ = c} := by rfl

@[simp]
theorem mem_lpDirectionSphere_iff {r : ℝ≥0∞} {c : ℝ} {α : EuclideanSpace ℝ (Fin 2)} :
    α ∈ lpDirectionSphere r c ↔ α ∈ nonnegQuadrant ∧ ‖WithLp.toLp r (WithLp.ofLp α)‖ = c := by rfl

/-- Pointwise Hamiltonian integrand $-\langle p, \alpha \rangle + f(x) \sqrt{\alpha_1 \alpha_2}$. -/
def hamiltonianTerm (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p α : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -⟪p, α⟫_ℝ + f x * Real.sqrt (α 0 * α 1)

/-- Definitional unfolding of `hamiltonianTerm`. -/
theorem hamiltonianTerm_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x p α : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianTerm f x p α = -⟪p, α⟫_ℝ + f x * Real.sqrt (α 0 * α 1) := by rfl

/-- Extended-real Hamiltonian $H(x, p) \in \overline{\mathbb{R}}$, avoiding real `sSup` truncation
on unbounded direction sets $A$. -/
def hamiltonianEReal (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ⨆ α ∈ A, (hamiltonianTerm f x p α : EReal)

/-- Definitional unfolding of `hamiltonianEReal`. -/
theorem hamiltonianEReal_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianEReal A f x p = ⨆ α ∈ A, (hamiltonianTerm f x p α : EReal) := by rfl

/-- Real-valued Hamiltonian $H(x, p)$ for compact non-empty admissible direction sets $A$. -/
def hamiltonian (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup (hamiltonianTerm f x p '' A)

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonian A f x p = sSup (hamiltonianTerm f x p '' A) := by rfl

/-- Viscosity subsolution of $H(x, Du) = 0$ on $(0, 1]^2$: whenever $\varphi$ is $C^1$ at
$x \in (0, 1]^2$ and touches $u$ from above on $(0, 1]^2$, $H(x, \nabla \varphi(x)) \ge 0$. -/
def IsHJBSubsolution (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiffAt ℝ 1 φ x →
      TauCeti.PDE.TouchesFromAboveOn hjbDomain u φ x →
        (0 : EReal) ≤ hamiltonianEReal A f x (∇ φ x)

/-- Definitional unfolding of `IsHJBSubsolution`. -/
theorem isHJBSubsolution_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHJBSubsolution A f u =
      (∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ x →
          TauCeti.PDE.TouchesFromAboveOn hjbDomain u φ x →
            (0 : EReal) ≤ hamiltonianEReal A f x (∇ φ x)) := by rfl

@[simp]
theorem isHJBSubsolution_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsHJBSubsolution A f u ↔
      ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ x →
          TauCeti.PDE.TouchesFromAboveOn hjbDomain u φ x →
            (0 : EReal) ≤ hamiltonianEReal A f x (∇ φ x) := by rfl

/-- Viscosity supersolution of $H(x, Du) = 0$ on $(0, 1]^2$: whenever $\varphi$ is $C^1$ at
$x \in (0, 1]^2$ and touches $u$ from below on $(0, 1]^2$, $H(x, \nabla \varphi(x)) \le 0$. -/
def IsHJBSupersolution (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiffAt ℝ 1 φ x →
      TauCeti.PDE.TouchesFromBelowOn hjbDomain u φ x →
        hamiltonianEReal A f x (∇ φ x) ≤ 0

/-- Definitional unfolding of `IsHJBSupersolution`. -/
theorem isHJBSupersolution_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHJBSupersolution A f u =
      (∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ x →
          TauCeti.PDE.TouchesFromBelowOn hjbDomain u φ x →
            hamiltonianEReal A f x (∇ φ x) ≤ 0) := by rfl

@[simp]
theorem isHJBSupersolution_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsHJBSupersolution A f u ↔
      ∀ x ∈ hjbDomain, ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 1 φ x →
          TauCeti.PDE.TouchesFromBelowOn hjbDomain u φ x →
            hamiltonianEReal A f x (∇ φ x) ≤ 0 := by rfl

/-- Continuous viscosity solution of the boundary-value problem
$H(x, Du) = 0$ in $(0, 1]^2$, $u(0, x_2) = u(x_1, 0) = 0$ on $[0, 1]$. -/
def IsHJBViscositySolution (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContinuousOn u box01 ∧
    (∀ t ∈ unitInterval01, u (vec2 0 t) = 0 ∧ u (vec2 t 0) = 0) ∧
    IsHJBSubsolution A f u ∧
    IsHJBSupersolution A f u

/-- Definitional unfolding of `IsHJBViscositySolution`. -/
theorem isHJBViscositySolution_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHJBViscositySolution A f u =
      (ContinuousOn u box01 ∧
        (∀ t ∈ unitInterval01, u (vec2 0 t) = 0 ∧ u (vec2 t 0) = 0) ∧
        IsHJBSubsolution A f u ∧
        IsHJBSupersolution A f u) := by rfl

@[simp]
theorem isHJBViscositySolution_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsHJBViscositySolution A f u ↔
      ContinuousOn u box01 ∧
        (∀ t ∈ unitInterval01, u (vec2 0 t) = 0 ∧ u (vec2 t 0) = 0) ∧
        IsHJBSubsolution A f u ∧
        IsHJBSupersolution A f u := by rfl

/-! ### Section 4: Grid Discretisation and Numerical Scheme Definitions -/

/-- Mesh step size $h = 1 / N$ for $N$ grid subdivisions. -/
def gridStep (N : ℕ) : ℝ := (1 : ℝ) / (N : ℝ)

/-- Definitional unfolding of `gridStep`. -/
theorem gridStep_def (N : ℕ) : gridStep N = (1 : ℝ) / (N : ℝ) := by rfl

/-- Uniform Cartesian grid $[0, 1]_h^2 = \{0, h, 2h, \dots, 1\}^2$ for $h = 1 / N$. -/
def grid01 (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ i j : ℕ, i ≤ N ∧ j ≤ N ∧ x = vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)}

/-- Definitional unfolding of `grid01`. -/
theorem grid01_def (N : ℕ) :
    grid01 N =
      {x | ∃ i j : ℕ, i ≤ N ∧ j ≤ N ∧ x = vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)} := by
  rfl

/-- Active grid nodes $(0, 1]_h^2 = \{h, 2h, \dots, 1\}^2$ where the discrete HJB equation is
solved. -/
def gridInterior (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ i j : ℕ, 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧
    x = vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)}

/-- Definitional unfolding of `gridInterior`. -/
theorem gridInterior_def (N : ℕ) :
    gridInterior N =
      {x | ∃ i j : ℕ, 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧
        x = vec2 ((i : ℝ) * gridStep N) ((j : ℝ) * gridStep N)} := by rfl

/-- Inflow grid boundary nodes $[0, 1]_h^2 \cap \partial_0 [0, 1]^2$. -/
def gridBoundary (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  grid01 N ∩ inflowBoundary

/-- Definitional unfolding of `gridBoundary`. -/
theorem gridBoundary_def (N : ℕ) : gridBoundary N = grid01 N ∩ inflowBoundary := by rfl

/-- Modulus of continuity $\omega : \mathbb{R} \to \mathbb{R}$ vanishing as $h \to 0^+$. -/
def IsModulusOfContinuity (ω : ℝ → ℝ) : Prop :=
  (∀ h > 0, 0 ≤ ω h) ∧ MonotoneOn ω (Set.Ioi 0) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_def (ω : ℝ → ℝ) :
    IsModulusOfContinuity ω =
      ((∀ h > 0, 0 ≤ ω h) ∧ MonotoneOn ω (Set.Ioi 0) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0)) := by rfl

@[simp]
theorem isModulusOfContinuity_iff {ω : ℝ → ℝ} :
    IsModulusOfContinuity ω ↔
      (∀ h > 0, 0 ≤ ω h) ∧ MonotoneOn ω (Set.Ioi 0) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) := by rfl

/-- Family of shifted-point approximations $g_{1/N}(x, \alpha, u)$ indexed by grid size $N$. -/
abbrev InterpFamily : Type :=
  ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ

/-- Monotonicity of $g_{1/N}(x, \alpha, \cdot)$ on grid functions. -/
def IsMonotoneInterp (A : Set (EuclideanSpace ℝ (Fin 2))) (g : InterpFamily) : Prop :=
  ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ,
    (∀ y ∈ grid01 N, u y ≤ v y) → g N x α u ≤ g N x α v

@[simp]
theorem isMonotoneInterp_iff {A : Set (EuclideanSpace ℝ (Fin 2))} {g : InterpFamily} :
    IsMonotoneInterp A g ↔
      ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ y ∈ grid01 N, u y ≤ v y) → g N x α u ≤ g N x α v := by rfl

/-- Ball localisation of $g_{1/N}(x, \alpha, \cdot)$ on $B_{C h}(x) \cap [0, 1]_h^2$. -/
def IsLocalisedInterp (A : Set (EuclideanSpace ℝ (Fin 2))) (g : InterpFamily) : Prop :=
  ∃ C > 0, ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ,
    (∀ y ∈ grid01 N, dist y x < C * gridStep N → u y = v y) → g N x α u = g N x α v

@[simp]
theorem isLocalisedInterp_iff {A : Set (EuclideanSpace ℝ (Fin 2))} {g : InterpFamily} :
    IsLocalisedInterp A g ↔
      ∃ C > 0, ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ y ∈ grid01 N, dist y x < C * gridStep N → u y = v y) → g N x α u = g N x α v := by
  rfl

/-- Causal past-stencil localisation on $B_{C h}^-(x) \setminus \{x\}$. -/
def IsCausalLocalisedInterp (A : Set (EuclideanSpace ℝ (Fin 2))) (g : InterpFamily) : Prop :=
  ∃ C > 0, ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ,
    (∀ y ∈ grid01 N, CoordLe y x → y ≠ x → dist y x < C * gridStep N → u y = v y) →
      g N x α u = g N x α v

@[simp]
theorem isCausalLocalisedInterp_iff {A : Set (EuclideanSpace ℝ (Fin 2))} {g : InterpFamily} :
    IsCausalLocalisedInterp A g ↔
      ∃ C > 0, ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ y ∈ grid01 N, CoordLe y x → y ≠ x → dist y x < C * gridStep N → u y = v y) →
          g N x α u = g N x α v := by rfl

/-- Preservation of constant functions $g_{1/N}(x, \alpha, \psi_0) = \psi_0$. -/
def IsConstPreservingInterp (A : Set (EuclideanSpace ℝ (Fin 2))) (g : InterpFamily) : Prop :=
  ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ c : ℝ, g N x α (fun _ ↦ c) = c

@[simp]
theorem isConstPreservingInterp_iff {A : Set (EuclideanSpace ℝ (Fin 2))} {g : InterpFamily} :
    IsConstPreservingInterp A g ↔
      ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ c : ℝ, g N x α (fun _ ↦ c) = c := by rfl

/-- Superlinear Taylor consistency of $g_{1/N}$ on smooth functions with bounded constant shifts. -/
def IsSuperlinearInterp (A : Set (EuclideanSpace ℝ (Fin 2))) (g : InterpFamily) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → ∀ L > 0,
    ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
      ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ ξ : ℝ, |ξ| ≤ L →
        |(g N x α (fun z ↦ ψ z + ξ) - ψ (x - gridStep N • α) - ξ) / gridStep N| ≤
          ω (gridStep N)

@[simp]
theorem isSuperlinearInterp_iff {A : Set (EuclideanSpace ℝ (Fin 2))} {g : InterpFamily} :
    IsSuperlinearInterp A g ↔
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → ∀ L > 0,
        ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
          ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ ξ : ℝ, |ξ| ≤ L →
            |(g N x α (fun z ↦ ψ z + ξ) - ψ (x - gridStep N • α) - ξ) / gridStep N| ≤
              ω (gridStep N) := by rfl

/-- Monotone, ball-localised, constant-preserving, superlinear approximation family. -/
def IsValidInterpFamily (A : Set (EuclideanSpace ℝ (Fin 2))) (g : InterpFamily) : Prop :=
  IsMonotoneInterp A g ∧
    IsLocalisedInterp A g ∧
    IsConstPreservingInterp A g ∧
    IsSuperlinearInterp A g

/-- Definitional unfolding of `IsValidInterpFamily`. -/
theorem isValidInterpFamily_def (A : Set (EuclideanSpace ℝ (Fin 2))) (g : InterpFamily) :
    IsValidInterpFamily A g =
      (IsMonotoneInterp A g ∧
        IsLocalisedInterp A g ∧
        IsConstPreservingInterp A g ∧
        IsSuperlinearInterp A g) := by rfl

@[simp]
theorem isValidInterpFamily_iff {A : Set (EuclideanSpace ℝ (Fin 2))} {g : InterpFamily} :
    IsValidInterpFamily A g ↔
      IsMonotoneInterp A g ∧
        IsLocalisedInterp A g ∧
        IsConstPreservingInterp A g ∧
        IsSuperlinearInterp A g := by rfl

/-- Causal approximation family with strictly past-directed stencil localisation
$B_{C h}^-(x) \setminus \{x\}$. -/
def IsCausalInterpFamily (A : Set (EuclideanSpace ℝ (Fin 2))) (g : InterpFamily) : Prop :=
  IsMonotoneInterp A g ∧
    IsCausalLocalisedInterp A g ∧
    IsConstPreservingInterp A g ∧
    IsSuperlinearInterp A g

/-- Definitional unfolding of `IsCausalInterpFamily`. -/
theorem isCausalInterpFamily_def (A : Set (EuclideanSpace ℝ (Fin 2))) (g : InterpFamily) :
    IsCausalInterpFamily A g =
      (IsMonotoneInterp A g ∧
        IsCausalLocalisedInterp A g ∧
        IsConstPreservingInterp A g ∧
        IsSuperlinearInterp A g) := by rfl

@[simp]
theorem isCausalInterpFamily_iff {A : Set (EuclideanSpace ℝ (Fin 2))} {g : InterpFamily} :
    IsCausalInterpFamily A g ↔
      IsMonotoneInterp A g ∧
        IsCausalLocalisedInterp A g ∧
        IsConstPreservingInterp A g ∧
        IsSuperlinearInterp A g := by rfl

/-- Discrete $Du$-based scheme residual operator $S_h(x, t, u)$. -/
def duSchemeOp (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sSup ((fun α ↦ (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1)) '' A)

/-- Definitional unfolding of `duSchemeOp`. -/
theorem duSchemeOp_def (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    duSchemeOp A f g N x t u =
      sSup ((fun α ↦ (g N x α u - t) / gridStep N + f x * Real.sqrt (α 0 * α 1)) '' A) := by rfl

/-- Right-hand side of the explicit $Du$-based HJB scheme. -/
def duSchemeRhs (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sSup ((fun α ↦ g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1)) '' A)

/-- Definitional unfolding of `duSchemeRhs`. -/
theorem duSchemeRhs_def (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    duSchemeRhs A f g N x u =
      sSup ((fun α ↦ g N x α u + gridStep N * f x * Real.sqrt (α 0 * α 1)) '' A) := by rfl

/-- Grid solution of the $Du$-based HJB scheme with zero inflow boundary values. -/
def IsDuSchemeSolution (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x ∈ gridBoundary N, u x = 0) ∧ ∀ x ∈ gridInterior N, u x = duSchemeRhs A f g N x u

/-- Definitional unfolding of `IsDuSchemeSolution`. -/
theorem isDuSchemeSolution_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : InterpFamily) (N : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsDuSchemeSolution A f g N u =
      ((∀ x ∈ gridBoundary N, u x = 0) ∧
        ∀ x ∈ gridInterior N, u x = duSchemeRhs A f g N x u) := by rfl

@[simp]
theorem isDuSchemeSolution_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {g : InterpFamily} {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsDuSchemeSolution A f g N u ↔
      (∀ x ∈ gridBoundary N, u x = 0) ∧ ∀ x ∈ gridInterior N, u x = duSchemeRhs A f g N x u := by
  rfl

/-- Right-hand side of the $D(u^2)$-based HJB scheme. -/
def duSqSchemeRhs (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sSup ((fun α ↦
    gridStep N * f x * Real.sqrt (α 0 * α 1) +
      Real.sqrt ((gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2)) '' A)

/-- Definitional unfolding of `duSqSchemeRhs`. -/
theorem duSqSchemeRhs_def (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    duSqSchemeRhs A f g N x u =
      sSup ((fun α ↦
        gridStep N * f x * Real.sqrt (α 0 * α 1) +
          Real.sqrt ((gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) + (g N x α u) ^ 2)) '' A) := by
  rfl

/-- Grid solution of the $D(u^2)$-based HJB scheme with zero inflow boundary values. -/
def IsDuSqSchemeSolution (A : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : InterpFamily) (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x ∈ gridBoundary N, u x = 0) ∧ ∀ x ∈ gridInterior N, u x = duSqSchemeRhs A f g N x u

/-- Definitional unfolding of `IsDuSqSchemeSolution`. -/
theorem isDuSqSchemeSolution_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : InterpFamily) (N : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsDuSqSchemeSolution A f g N u =
      ((∀ x ∈ gridBoundary N, u x = 0) ∧
        ∀ x ∈ gridInterior N, u x = duSqSchemeRhs A f g N x u) := by rfl

@[simp]
theorem isDuSqSchemeSolution_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {g : InterpFamily} {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsDuSqSchemeSolution A f g N u ↔
      (∀ x ∈ gridBoundary N, u x = 0) ∧
        ∀ x ∈ gridInterior N, u x = duSqSchemeRhs A f g N x u := by rfl

/-- Embedding $(k, l) \mapsto (k, l) \in \mathbb{R}^2$ of non-negative integer stencils. -/
def natVec2 (p : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (p.1 : ℝ) (p.2 : ℝ)

/-- Definitional unfolding of `natVec2`. -/
theorem natVec2_def (p : ℕ × ℕ) : natVec2 p = vec2 (p.1 : ℝ) (p.2 : ℝ) := by rfl

@[simp]
theorem natVec2_zero_apply (p : ℕ × ℕ) : natVec2 p 0 = (p.1 : ℝ) := by rfl

@[simp]
theorem natVec2_one_apply (p : ℕ × ℕ) : natVec2 p 1 = (p.2 : ℝ) := by rfl

/-- Finite integer stencil family $A_h \subseteq \mathbb{N}_0^2 \setminus \{0\}$ with
vanishing step products $h \lVert\alpha\rVert \to 0$ and directional density in $A_2(1)$. -/
def IsDiscreteDirectionFamily (Ah : ℝ → Finset (ℕ × ℕ)) : Prop :=
  (∀ h > 0, (0, 0) ∉ Ah h) ∧
    (∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → ∀ p ∈ Ah h, h * ‖natVec2 p‖ < ε) ∧
    (∀ β ∈ lpDirectionSphere 2 1, ∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      ∃ p ∈ Ah h, ‖(‖natVec2 p‖)⁻¹ • natVec2 p - β‖ < ε)

/-- Definitional unfolding of `IsDiscreteDirectionFamily`. -/
theorem isDiscreteDirectionFamily_def (Ah : ℝ → Finset (ℕ × ℕ)) :
    IsDiscreteDirectionFamily Ah =
      ((∀ h > 0, (0, 0) ∉ Ah h) ∧
        (∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → ∀ p ∈ Ah h, h * ‖natVec2 p‖ < ε) ∧
        (∀ β ∈ lpDirectionSphere 2 1, ∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
          ∃ p ∈ Ah h, ‖(‖natVec2 p‖)⁻¹ • natVec2 p - β‖ < ε)) := by rfl

@[simp]
theorem isDiscreteDirectionFamily_iff {Ah : ℝ → Finset (ℕ × ℕ)} :
    IsDiscreteDirectionFamily Ah ↔
      (∀ h > 0, (0, 0) ∉ Ah h) ∧
        (∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → ∀ p ∈ Ah h, h * ‖natVec2 p‖ < ε) ∧
        (∀ β ∈ lpDirectionSphere 2 1, ∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
          ∃ p ∈ Ah h, ‖(‖natVec2 p‖)⁻¹ • natVec2 p - β‖ < ε) := by rfl

/-- Fully discretised dynamic programming residual operator. -/
def ddpSchemeOp (Ah : ℝ → Finset (ℕ × ℕ)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sSup ((fun p : ℕ × ℕ ↦
    let α := natVec2 p
    (u (x - gridStep N • α) - t) / (gridStep N * ‖α‖) +
      f x * (Real.sqrt (α 0 * α 1) / ‖α‖)) '' (Ah (gridStep N) : Set (ℕ × ℕ)))

/-- Definitional unfolding of `ddpSchemeOp`. -/
theorem ddpSchemeOp_def (Ah : ℝ → Finset (ℕ × ℕ)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ddpSchemeOp Ah f N x t u =
      sSup ((fun p : ℕ × ℕ ↦
        let α := natVec2 p
        (u (x - gridStep N • α) - t) / (gridStep N * ‖α‖) +
          f x * (Real.sqrt (α 0 * α 1) / ‖α‖)) '' (Ah (gridStep N) : Set (ℕ × ℕ))) := by rfl

/-- Right-hand side of the discretised dynamic programming scheme. -/
def ddpSchemeRhs (Ah : ℝ → Finset (ℕ × ℕ)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sSup ((fun p : ℕ × ℕ ↦
    let α := natVec2 p
    u (x - gridStep N • α) + gridStep N * f x * Real.sqrt (α 0 * α 1)) ''
      (Ah (gridStep N) : Set (ℕ × ℕ)))

/-- Definitional unfolding of `ddpSchemeRhs`. -/
theorem ddpSchemeRhs_def (Ah : ℝ → Finset (ℕ × ℕ)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ddpSchemeRhs Ah f N x u =
      sSup ((fun p : ℕ × ℕ ↦
        let α := natVec2 p
        u (x - gridStep N • α) + gridStep N * f x * Real.sqrt (α 0 * α 1)) ''
          (Ah (gridStep N) : Set (ℕ × ℕ))) := by rfl

/-- Solution of the discretised dynamic programming scheme with zero values outside $(0, 1]^2$. -/
def IsDdpSchemeSolution (Ah : ℝ → Finset (ℕ × ℕ)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x : EuclideanSpace ℝ (Fin 2), (x 0 ≤ 0 ∨ x 1 ≤ 0) → u x = 0) ∧
    ∀ x ∈ gridInterior N, u x = ddpSchemeRhs Ah f N x u

/-- Definitional unfolding of `IsDdpSchemeSolution`. -/
theorem isDdpSchemeSolution_def (Ah : ℝ → Finset (ℕ × ℕ)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsDdpSchemeSolution Ah f N u =
      ((∀ x : EuclideanSpace ℝ (Fin 2), (x 0 ≤ 0 ∨ x 1 ≤ 0) → u x = 0) ∧
        ∀ x ∈ gridInterior N, u x = ddpSchemeRhs Ah f N x u) := by rfl

@[simp]
theorem isDdpSchemeSolution_iff {Ah : ℝ → Finset (ℕ × ℕ)} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {N : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsDdpSchemeSolution Ah f N u ↔
      (∀ x : EuclideanSpace ℝ (Fin 2), (x 0 ≤ 0 ∨ x 1 ≤ 0) → u x = 0) ∧
        ∀ x ∈ gridInterior N, u x = ddpSchemeRhs Ah f N x u := by rfl

/-- Uniform convergence on $[0, 1]_{1/N}^2$ as $N \to \infty$. -/
def ConvergesOnGrid (uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N in atTop, ∀ x ∈ grid01 N, |uSeq N x - u x| < ε

/-- Definitional unfolding of `ConvergesOnGrid`. -/
theorem convergesOnGrid_def (uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ConvergesOnGrid uSeq u =
      (∀ ε > 0, ∀ᶠ N in atTop, ∀ x ∈ grid01 N, |uSeq N x - u x| < ε) := by rfl

@[simp]
theorem convergesOnGrid_iff {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    ConvergesOnGrid uSeq u ↔
      ∀ ε > 0, ∀ᶠ N in atTop, ∀ x ∈ grid01 N, |uSeq N x - u x| < ε := by rfl

end Papers.arxiv_2103_16537
