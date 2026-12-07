module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Evangelista, Elena Morotti, Elena
   Loli Piccolomini, James Nagy, "Ambiguity in solving imaging inverse problems with deep
   learning based operators", arXiv:2305.19774 (v1), https://arxiv.org/abs/2305.19774. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Core Definitions for Inverse Problems, Reconstructors, and Skip-Connected Networks

This module defines the core mathematical objects and predicates of `arXiv:2305.19774v1`
(Sections 1 and 2.1–2.3) on canonical `EuclideanSpace ℝ (Fin n)` inner product spaces, using
`Metric.infDist` and `NeuralNetwork.multidimAct`, together with complete `_def` and
`@[simp]`/`@[grind =]` APIs:

1. **Inverse problem and variational formulation** (`introduction.tex`):
   `noisyObservation` (Eq. (P)), `variationalObjective` (Eq. (1)),
   `IsVariationalMinimizer`, and `normalizedImageDomain`.
2. **Corrupted images, reconstructors, and accuracy** (`reconstructors.tex`, Definitions 2.1–2.2,
   Eqs. (2)–(3)):
   `corruptedImages` via `Metric.infDist`, `IsReconstructorOn`, `IsReconstructor`,
   `reconstructingError`, `accuracyMeasure`, and `IsAccurateReconstructor`.
3. **Skip-connected neural network reconstructors** (`reconstructors.tex`, Definition 2.3):
   `coordActivation`, `SkipArchitecture`, `SkipNetworkParams`, `skipLayerTrace`, `nnReconstructor`,
   and `nnReconstructorFamily`.

Stability constants, `δ`-stability, and `δ`-stabilizer definitions live in
`Papers/arxiv_2305_19774/StabilityDefs.lean`.

## Main declarations

* `Papers.arxiv_2305_19774.noisyObservation`, `Papers.arxiv_2305_19774.variationalObjective`,
  `Papers.arxiv_2305_19774.IsVariationalMinimizer`,
  `Papers.arxiv_2305_19774.normalizedImageDomain`.
* `Papers.arxiv_2305_19774.corruptedImages`, `Papers.arxiv_2305_19774.IsReconstructorOn`,
  `Papers.arxiv_2305_19774.IsReconstructor`, `Papers.arxiv_2305_19774.reconstructingError`,
  `Papers.arxiv_2305_19774.accuracyMeasure`,
  `Papers.arxiv_2305_19774.IsAccurateReconstructor`.
* `Papers.arxiv_2305_19774.coordActivation`, `Papers.arxiv_2305_19774.SkipArchitecture`,
  `Papers.arxiv_2305_19774.SkipNetworkParams`, `Papers.arxiv_2305_19774.skipLayerTrace`,
  `Papers.arxiv_2305_19774.nnReconstructor`, `Papers.arxiv_2305_19774.nnReconstructorFamily`.

## Source correspondence

* `introduction.tex`: Eq. (P) and Eq. (1).
* `reconstructors.tex`: Definitions 2.1–2.3, Eqs. (2)–(5).
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2305_19774

/-! ### Section 1: Inverse problem model and variational objective -/

section IntroductionDefs

variable {n : ℕ}

/-- The blurred and noisy observation `y^δ = K x^{gt} + e` of a ground-truth sharp image
`x_gt : EuclideanSpace ℝ (Fin n)` under a linear blurring operator
`K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)` and additive noise vector
`e : EuclideanSpace ℝ (Fin n)`. -/
def noisyObservation (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x_gt e : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  K x_gt + e

/-- Definitional formula for `noisyObservation`. -/
theorem noisyObservation_def (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x_gt e : EuclideanSpace ℝ (Fin n)) :
    noisyObservation K x_gt e = K x_gt + e := (rfl)

@[simp, grind =]
theorem noisyObservation_zero_noise
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x_gt : EuclideanSpace ℝ (Fin n)) :
    noisyObservation K x_gt 0 = K x_gt := by
  simp [noisyObservation]

@[simp, grind =]
theorem noisyObservation_sub_noiseless
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x_gt e : EuclideanSpace ℝ (Fin n)) :
    noisyObservation K x_gt e - K x_gt = e :=
  add_sub_cancel_left (K x_gt) e

/-- The regularized variational objective functional `F(K x, y^δ) + λ R(x)` for a data-fidelity
measure `F`, regularization functional `R`, blurring operator `K`, observation `y_delta`, and
regularization parameter `lam : ℝ`. -/
def variationalObjective
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  F (K x) y_delta + lam * R x

/-- Definitional formula for `variationalObjective`. -/
theorem variationalObjective_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    variationalObjective F R K y_delta lam x = F (K x) y_delta + lam * R x := (rfl)

@[simp, grind =]
theorem variationalObjective_zero_reg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    variationalObjective F R K y_delta 0 x = F (K x) y_delta := by
  simp [variationalObjective]

/-- A vector `x_star` minimizes the regularized variational problem
`\arg\min_{x ∈ X} F(K x, y^δ) + λ R(x)` over `X` if `x_star ∈ X` and `x_star` achieves the
least objective value on `X`. -/
def IsVariationalMinimizer (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x_star : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLeast (variationalObjective F R K y_delta lam '' X)
    (variationalObjective F R K y_delta lam x_star) ∧ x_star ∈ X

/-- Definitional unfolding of `IsVariationalMinimizer`. -/
theorem isVariationalMinimizer_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x_star : EuclideanSpace ℝ (Fin n)) :
    IsVariationalMinimizer X F R K y_delta lam x_star ↔
      IsLeast (variationalObjective F R K y_delta lam '' X)
        (variationalObjective F R K y_delta lam x_star) ∧ x_star ∈ X := Iff.rfl

@[simp, grind =]
theorem isVariationalMinimizer_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {y_delta : EuclideanSpace ℝ (Fin n)} {lam : ℝ} {x_star : EuclideanSpace ℝ (Fin n)} :
    IsVariationalMinimizer X F R K y_delta lam x_star ↔
      x_star ∈ X ∧ ∀ x ∈ X,
        variationalObjective F R K y_delta lam x_star ≤
          variationalObjective F R K y_delta lam x := by
  constructor
  · rintro ⟨⟨_, hlb⟩, hx⟩
    exact ⟨hx, fun x hx' ↦ hlb ⟨x, hx', rfl⟩⟩
  · rintro ⟨hx, hle⟩
    refine ⟨⟨⟨x_star, hx, rfl⟩, ?_⟩, hx⟩
    rintro _ ⟨x, hx', rfl⟩
    exact hle x hx'

/-- The normalized grayscale image domain `[0, 1]^n ⊆ ℝ^n`. -/
def normalizedImageDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional formula for `normalizedImageDomain`. -/
theorem normalizedImageDomain_def (n : ℕ) :
    normalizedImageDomain n = {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} := (rfl)

@[simp, grind =]
theorem mem_normalizedImageDomain_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ normalizedImageDomain n ↔ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

end IntroductionDefs

/-! ### Section 2.1 & 2.2: Corrupted images, reconstructors, and accuracy -/

section ReconstructorDefs

variable {n : ℕ}

/-- The set `Y^δ = {y^δ ∈ ℝ^n | \inf_{y ∈ Rg(K)} ‖y - y^δ‖ ≤ δ}` of corrupted images at noise
level `δ`, formulated via `Metric.infDist`. -/
def corruptedImages (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y_delta | Metric.infDist y_delta (LinearMap.range K : Set (EuclideanSpace ℝ (Fin n))) ≤ δ}

/-- Definitional formula for `corruptedImages`. -/
theorem corruptedImages_def (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (δ : ℝ) :
    corruptedImages K δ =
      {y_delta |
        Metric.infDist y_delta (LinearMap.range K : Set (EuclideanSpace ℝ (Fin n))) ≤ δ} :=
  (rfl)

@[simp, grind =]
theorem mem_corruptedImages_iff
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {y_delta : EuclideanSpace ℝ (Fin n)} :
    y_delta ∈ corruptedImages K δ ↔
      Metric.infDist y_delta (LinearMap.range K : Set (EuclideanSpace ℝ (Fin n))) ≤ δ :=
  Iff.rfl

/-- A function `ψ : ℝ^n → ℝ^n` is a *reconstructor on `Y^δ`* if it is continuous on
`corruptedImages K δ`. -/
def IsReconstructorOn (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn ψ (corruptedImages K δ)

/-- Definitional unfolding of `IsReconstructorOn`. -/
theorem isReconstructorOn_def
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsReconstructorOn K δ ψ ↔ ContinuousOn ψ (corruptedImages K δ) := Iff.rfl

@[simp, grind =]
theorem isReconstructorOn_iff
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsReconstructorOn K δ ψ ↔ ContinuousOn ψ (corruptedImages K δ) := Iff.rfl

/-- A globally continuous map `ψ : ℝ^n → ℝ^n` is a *reconstructor*. -/
def IsReconstructor (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Continuous ψ

/-- Definitional unfolding of `IsReconstructor`. -/
theorem isReconstructor_def (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsReconstructor ψ ↔ Continuous ψ := Iff.rfl

@[simp, grind =]
theorem isReconstructor_iff {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsReconstructor ψ ↔ Continuous ψ := Iff.rfl

/-- Any globally continuous reconstructor `ψ : ℝ^n → ℝ^n` is a reconstructor on `Y^δ` for every
`K` and `δ`. -/
theorem IsReconstructor.isReconstructorOn
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hψ : IsReconstructor ψ)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    IsReconstructorOn K δ ψ :=
  hψ.continuousOn

/-- The reconstructing error `E_ψ(x^{gt}, y^δ) = ‖ψ(y^δ) - x^{gt}‖`. -/
def reconstructingError (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x_gt y_delta : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖ψ y_delta - x_gt‖

/-- Definitional formula for `reconstructingError`. -/
theorem reconstructingError_def (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x_gt y_delta : EuclideanSpace ℝ (Fin n)) :
    reconstructingError ψ x_gt y_delta = ‖ψ y_delta - x_gt‖ := (rfl)

@[simp]
theorem reconstructingError_nonneg (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x_gt y_delta : EuclideanSpace ℝ (Fin n)) :
    0 ≤ reconstructingError ψ x_gt y_delta :=
  norm_nonneg _

@[simp, grind =]
theorem reconstructingError_eq_zero_iff
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x_gt y_delta : EuclideanSpace ℝ (Fin n)) :
    reconstructingError ψ x_gt y_delta = 0 ↔ ψ y_delta = x_gt := by
  rw [reconstructingError_def, norm_eq_zero, sub_eq_zero]

/-- The worst-case noiseless error (inaccuracy measure)
`η = \sup_{x^{gt} ∈ X} E_ψ(x^{gt}, K x^{gt})` over the ground-truth domain `X`. -/
def accuracyMeasure (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) '' X)

/-- Definitional formula for `accuracyMeasure`. -/
theorem accuracyMeasure_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    accuracyMeasure X K ψ =
      sSup ((fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) '' X) := (rfl)

/-- A continuous reconstructor `ψ : ℝ^n → ℝ^n` is *`η⁻¹`-accurate* on `(X, K)` if
`η = accuracyMeasure X K ψ` and `E_ψ(x^{gt}, K x^{gt}) ≤ η` for all `x^{gt} ∈ X`. -/
structure IsAccurateReconstructor (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η : ℝ) : Prop where
  /-- `ψ` is continuous on `ℝ^n`. -/
  continuous_reconstructor : Continuous ψ
  /-- `η` is the supremum noiseless reconstructing error over `X`. -/
  eta_eq : η = accuracyMeasure X K ψ
  /-- Every ground-truth image `x_gt ∈ X` has noiseless reconstructing error at most `η`. -/
  error_le : ∀ x_gt ∈ X, reconstructingError ψ x_gt (K x_gt) ≤ η

@[simp, grind =]
theorem isAccurateReconstructor_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η : ℝ} :
    IsAccurateReconstructor X K ψ η ↔
      Continuous ψ ∧ η = accuracyMeasure X K ψ ∧
        ∀ x_gt ∈ X, reconstructingError ψ x_gt (K x_gt) ≤ η :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem IsAccurateReconstructor.isReconstructor
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (h : IsAccurateReconstructor X K ψ η) : IsReconstructor ψ :=
  h.continuous_reconstructor

theorem IsAccurateReconstructor.eta_nonneg
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (h : IsAccurateReconstructor X K ψ η) (hX : X.Nonempty) : 0 ≤ η := by
  obtain ⟨x₀, hx₀⟩ := hX
  exact le_trans (reconstructingError_nonneg ψ x₀ (K x₀)) (h.error_le x₀ hx₀)

end ReconstructorDefs

/-! ### Section 2.3: Skip-connected neural network architectures and parameters -/

section SkipNetworkDefs

/-- Componentwise application of a scalar activation `ρ : ℝ → ℝ` on `EuclideanSpace ℝ (Fin m)`,
backed by `NeuralNetwork.multidimAct`. -/
def coordActivation {m : ℕ} (ρ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (NeuralNetwork.multidimAct ρ z.ofLp)

/-- Definitional formula for `coordActivation`. -/
theorem coordActivation_def {m : ℕ} (ρ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    coordActivation ρ z = WithLp.toLp 2 (NeuralNetwork.multidimAct ρ z.ofLp) := (rfl)

@[simp, grind =]
theorem coordActivation_apply {m : ℕ} (ρ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    coordActivation ρ z i = ρ (z i) := (rfl)

/-- If `ρ : ℝ → ℝ` is continuous, then `coordActivation ρ` is continuous on
`EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_coordActivation {m : ℕ} {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous (coordActivation ρ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  have hfn : (coordActivation ρ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      fun z ↦ WithLp.toLp 2 (NeuralNetwork.multidimAct ρ z.ofLp) := (rfl)
  rw [hfn]
  exact (PiLp.continuous_toLp 2 _).comp
    ((NeuralNetwork.continuous_multidimAct hρ).comp (PiLp.continuous_ofLp 2 _))

/-- If `ρ : ℝ → ℝ` is `K_ρ`-Lipschitz, then `coordActivation ρ` is `K_ρ`-Lipschitz on
`EuclideanSpace ℝ (Fin m)`. -/
theorem lipschitzWith_coordActivation {m : ℕ} {ρ : ℝ → ℝ} {K_ρ : ℝ≥0}
    (hρ : LipschitzWith K_ρ ρ) :
    LipschitzWith K_ρ
      (coordActivation ρ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have hcoord : ∀ i : Fin m, ‖ρ (x i) - ρ (y i)‖ ≤ (K_ρ : ℝ) * ‖x i - y i‖ := fun i ↦ by
    simpa [Real.dist_eq] using hρ.dist_le_mul (x i) (y i)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := hcoord i
  have hsq := mul_self_le_mul_self (norm_nonneg _) hi
  simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hsq

/-- A skip-connected neural network architecture `A = (ν, S)` of depth `L` on `ℝ^n`, specifying
the layer widths `ν = (ν_0, ..., ν_L)` with `ν_0 = ν_L = n` and skip connection operators
`S_{l, k} : ℝ^{ν_k} →ₗ[ℝ] ℝ^{ν_{l+1}}` for `l : Fin L` and `1 ≤ k ≤ l`. -/
structure SkipArchitecture (L n : ℕ) where
  /-- Width `ν_l` of layer `l : Fin (L + 1)`. -/
  width : Fin (L + 1) → ℕ
  /-- The input layer width `ν_0` equals `n`. -/
  width_zero : width 0 = n
  /-- The output layer width `ν_L` equals `n`. -/
  width_last : width (Fin.last L) = n
  /-- Skip connection linear operators `S_{l, k + 1} : ℝ^{ν_{k + 1}} →ₗ[ℝ] ℝ^{ν_{l + 1}}`
  for `0 ≤ l < L` and `0 ≤ k < l`. -/
  skip : (l : Fin L) → (k : Fin l.1) →
    EuclideanSpace ℝ (Fin (width ⟨k.1 + 1, by omega⟩)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (width l.succ))

/-- Canonical isometric identification between `EuclideanSpace ℝ (Fin n)` and the input layer space
`EuclideanSpace ℝ (Fin (A.width 0))`. -/
def SkipArchitecture.inputEquiv {L n : ℕ} (A : SkipArchitecture L n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (A.width 0)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr A.width_zero.symm)

/-- Canonical isometric identification between the output layer space
`EuclideanSpace ℝ (Fin (A.width (Fin.last L)))` and `EuclideanSpace ℝ (Fin n)`. -/
def SkipArchitecture.outputEquiv {L n : ℕ} (A : SkipArchitecture L n) :
    EuclideanSpace ℝ (Fin (A.width (Fin.last L))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr A.width_last)

theorem SkipArchitecture.continuous_inputEquiv {L n : ℕ} (A : SkipArchitecture L n) :
    Continuous A.inputEquiv :=
  A.inputEquiv.continuous

theorem SkipArchitecture.continuous_outputEquiv {L n : ℕ} (A : SkipArchitecture L n) :
    Continuous A.outputEquiv :=
  A.outputEquiv.continuous

theorem SkipArchitecture.lipschitzWith_inputEquiv {L n : ℕ} (A : SkipArchitecture L n) :
    LipschitzWith 1 A.inputEquiv :=
  A.inputEquiv.toLinearIsometry.lipschitzWith

theorem SkipArchitecture.lipschitzWith_outputEquiv {L n : ℕ} (A : SkipArchitecture L n) :
    LipschitzWith 1 A.outputEquiv :=
  A.outputEquiv.toLinearIsometry.lipschitzWith

theorem SkipArchitecture.inputEquiv_def {L n : ℕ} (A : SkipArchitecture L n) :
    A.inputEquiv = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr A.width_zero.symm) := (rfl)

@[simp, grind =]
theorem SkipArchitecture.inputEquiv_apply {L n : ℕ} (A : SkipArchitecture L n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin (A.width 0)) :
    A.inputEquiv x i = x (i.cast A.width_zero) := (rfl)

theorem SkipArchitecture.outputEquiv_def {L n : ℕ} (A : SkipArchitecture L n) :
    A.outputEquiv = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr A.width_last) := (rfl)

@[simp, grind =]
theorem SkipArchitecture.outputEquiv_apply {L n : ℕ} (A : SkipArchitecture L n)
    (x : EuclideanSpace ℝ (Fin (A.width (Fin.last L)))) (i : Fin n) :
    A.outputEquiv x i = x (i.cast A.width_last.symm) := (rfl)

/-- Trainable weight and bias parameters `θ = ((W^l, b^l))_{l=0}^{L-1}` for a skip-connected
architecture `A : SkipArchitecture L n`. -/
@[ext]
structure SkipNetworkParams {L n : ℕ} (A : SkipArchitecture L n) where
  /-- Weight operator `W^l : ℝ^{ν_l} →ₗ[ℝ] ℝ^{ν_{l+1}}` at layer `l : Fin L`. -/
  weight : (l : Fin L) →
    EuclideanSpace ℝ (Fin (A.width l.castSucc)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (A.width l.succ))
  /-- Bias vector `b^l ∈ ℝ^{ν_{l+1}}` at layer `l : Fin L`. -/
  bias : (l : Fin L) → EuclideanSpace ℝ (Fin (A.width l.succ))

/-- Total number of trainable scalar weight and bias parameters in `SkipNetworkParams A`. -/
def SkipArchitecture.paramCount {L n : ℕ} (A : SkipArchitecture L n) : ℕ :=
  ∑ l : Fin L, A.width l.succ * (A.width l.castSucc + 1)

theorem SkipArchitecture.paramCount_def {L n : ℕ} (A : SkipArchitecture L n) :
    A.paramCount = ∑ l : Fin L, A.width l.succ * (A.width l.castSucc + 1) := (rfl)

private def skipLayerTraceAux {L n : ℕ} (A : SkipArchitecture L n) (ρ : ℝ → ℝ)
    (θ : SkipNetworkParams A) (y_delta : EuclideanSpace ℝ (Fin n)) :
    (m : ℕ) → (hm : m ≤ L) → EuclideanSpace ℝ (Fin (A.width ⟨m, Nat.lt_succ_of_le hm⟩))
  | 0, _ => A.inputEquiv y_delta
  | l + 1, hl =>
    let lFin : Fin L := ⟨l, hl⟩
    let z_l := skipLayerTraceAux A ρ θ y_delta l (Nat.le_of_succ_le hl)
    let skipSum :=
      ∑ k : Fin lFin.1,
        A.skip lFin k (skipLayerTraceAux A ρ θ y_delta (k.1 + 1) (by omega))
    coordActivation ρ (θ.weight lFin z_l + θ.bias lFin + skipSum)

/-- Layerwise activation trace `z^l ∈ ℝ^{ν_l}` of a skip-connected neural network for `l ≤ L`:
`z^0 = y^δ` and `z^{l+1} = ρ(W^l z^l + b^l + ∑_{k=1}^l S_{l, k} z^k)`. -/
def skipLayerTrace {L n : ℕ} (A : SkipArchitecture L n) (ρ : ℝ → ℝ)
    (θ : SkipNetworkParams A) (y_delta : EuclideanSpace ℝ (Fin n)) (l : Fin (L + 1)) :
    EuclideanSpace ℝ (Fin (A.width l)) :=
  skipLayerTraceAux A ρ θ y_delta l.1 (Nat.lt_succ_iff.mp l.2)

/-- Base case `z^0 = y^δ` of the skip-connected forward recurrence. -/
@[simp, grind =]
theorem skipLayerTrace_zero {L n : ℕ} (A : SkipArchitecture L n) (ρ : ℝ → ℝ)
    (θ : SkipNetworkParams A) (y_delta : EuclideanSpace ℝ (Fin n)) :
    skipLayerTrace A ρ θ y_delta 0 = A.inputEquiv y_delta := by
  change skipLayerTraceAux A ρ θ y_delta 0 (Nat.zero_le L) = A.inputEquiv y_delta
  exact skipLayerTraceAux.eq_1 A ρ θ y_delta (Nat.zero_le L)

/-- Inductive step `z^{l+1} = ρ(W^l z^l + b^l + ∑_{k=1}^l S_{l, k} z^k)` of the skip-connected
forward recurrence. -/
theorem skipLayerTrace_succ {L n : ℕ} (A : SkipArchitecture L n) (ρ : ℝ → ℝ)
    (θ : SkipNetworkParams A) (y_delta : EuclideanSpace ℝ (Fin n)) (l : Fin L) :
    skipLayerTrace A ρ θ y_delta l.succ =
      coordActivation ρ
        (θ.weight l (skipLayerTrace A ρ θ y_delta l.castSucc) + θ.bias l +
          ∑ k : Fin l.1,
            A.skip l k (skipLayerTrace A ρ θ y_delta ⟨k.1 + 1, by omega⟩)) := by
  change skipLayerTraceAux A ρ θ y_delta (l.1 + 1) l.2 = _
  rw [skipLayerTraceAux.eq_2]
  simp only [skipLayerTrace]
  exact (rfl)

/-- The neural network reconstructor `ψ_θ(y^δ) = z^L` associated with architecture `A`, activation
`ρ`, and parameters `θ`. -/
def nnReconstructor {L n : ℕ} (A : SkipArchitecture L n) (ρ : ℝ → ℝ)
    (θ : SkipNetworkParams A) (y_delta : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  A.outputEquiv (skipLayerTrace A ρ θ y_delta (Fin.last L))

/-- Definitional formula for `nnReconstructor`. -/
theorem nnReconstructor_def {L n : ℕ} (A : SkipArchitecture L n) (ρ : ℝ → ℝ)
    (θ : SkipNetworkParams A) (y_delta : EuclideanSpace ℝ (Fin n)) :
    nnReconstructor A ρ θ y_delta =
      A.outputEquiv (skipLayerTrace A ρ θ y_delta (Fin.last L)) := (rfl)

/-- The parametric family `Ξ_θ^A = {ψ_θ | θ}` of neural network reconstructors with architecture
`A` and activation `ρ`. -/
def nnReconstructorFamily {L n : ℕ} (A : SkipArchitecture L n) (ρ : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  Set.range (nnReconstructor A ρ)

/-- Definitional formula for `nnReconstructorFamily`. -/
theorem nnReconstructorFamily_def {L n : ℕ} (A : SkipArchitecture L n) (ρ : ℝ → ℝ) :
    nnReconstructorFamily A ρ = Set.range (nnReconstructor A ρ) := (rfl)

@[simp, grind =]
theorem mem_nnReconstructorFamily_iff {L n : ℕ} {A : SkipArchitecture L n} {ρ : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    ψ ∈ nnReconstructorFamily A ρ ↔ ∃ θ : SkipNetworkParams A, nnReconstructor A ρ θ = ψ :=
  Iff.rfl

end SkipNetworkDefs

end Papers.arxiv_2305_19774
