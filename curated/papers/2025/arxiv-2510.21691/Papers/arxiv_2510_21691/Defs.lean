module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v4),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Core Definitions for Uncertainty Calibration of Equivariant Functions

This module formalizes the foundational definitions, symmetry taxonomy, iterated orbit-integration
interface, dissent functionals, orbit moments, evidential regression quantities, and calibration
error metrics from Sections 3–6 and Appendix A of Edward Berman, Jacob Ginesin, Marco Pacini, and
Robin Walters, *On Uncertainty Calibration for Equivariant Functions* (`arXiv:2510.21691v4`).

## Main declarations

* `Papers.«arxiv-2510.21691».IsEquivariant`, `Papers.«arxiv-2510.21691».IsInvariant`,
  `Papers.«arxiv-2510.21691».IsRepEquivariant`: group equivariance and invariance of maps.
* `Papers.«arxiv-2510.21691».IsPointwiseCorrectEquivariant`,
  `Papers.«arxiv-2510.21691».IsPointwiseIncorrectEquivariant`,
  `Papers.«arxiv-2510.21691».IsPointwiseExtrinsicEquivariant`,
  `Papers.«arxiv-2510.21691».HasCorrectEquivariance`: equivariance taxonomy (Section 3.3).
* `Papers.«arxiv-2510.21691».errCls`, `Papers.«arxiv-2510.21691».accCls`,
  `Papers.«arxiv-2510.21691».errReg`: classification error, accuracy, and `L²` regression error.
* `Papers.«arxiv-2510.21691».orbitMeasure`,
  `Papers.«arxiv-2510.21691».IsOrbitDecomposition`: orbit measure lifted via Jacobian weight
  `α(x, g)` and fundamental-domain measure disintegration (Section 3.1 and Appendix A).
* `Papers.«arxiv-2510.21691».majorityOrbitDissent`,
  `Papers.«arxiv-2510.21691».minorityOrbitDissent`: majority and minority label orbit dissent
  `k(Gx)` and `κ(Gx)` (Sections 3.4 and 4.4).
* `Papers.«arxiv-2510.21691».orbitDensity`, `Papers.«arxiv-2510.21691».orbitMean`,
  `Papers.«arxiv-2510.21691».orbitVariance`, `Papers.«arxiv-2510.21691».equivariantOrbitGram`,
  `Papers.«arxiv-2510.21691».equivariantOrbitWeight`,
  `Papers.«arxiv-2510.21691».equivariantOrbitMean`: invariant and equivariant orbit moments
  (Section 3.4).
* `Papers.«arxiv-2510.21691».NormalInverseGammaPrior`: Normal-Inverse-Gamma conjugate prior
  distribution and predictive/aleatoric/epistemic moments (Section 3.5).
* `Papers.«arxiv-2510.21691».fiberAcc`, `Papers.«arxiv-2510.21691».ece`,
  `Papers.«arxiv-2510.21691».fiberErrReg`, `Papers.«arxiv-2510.21691».gence`,
  `Papers.«arxiv-2510.21691».genceSq`, `Papers.«arxiv-2510.21691».genceSqScalar`,
  `Papers.«arxiv-2510.21691».aleatoricBleed`: expected calibration error (ECE), generalized
  expected normalized calibration error (`GENCE` and `GENCE_sq`), and aleatoric bleed
  (Sections 4, 5, and 6).

## Source correspondence

* Section 3.1 (`eq:equivariance_app`, fundamental domain): `IsEquivariant`, `IsInvariant`,
  `IsRepEquivariant`, `orbitMeasure`, `IsOrbitDecomposition`.
* Section 3.2 (`sec:summary`): `errCls`, `accCls`, `errReg`.
* Section 3.3 (`sec:equivariant_taxonomy`): `IsPointwiseCorrectEquivariant`,
  `IsPointwiseIncorrectEquivariant`, `IsPointwiseExtrinsicEquivariant`, `HasCorrectEquivariance`.
* Section 3.4 (`sec:reg_bounds_wang_old`): `majorityOrbitDissent`, `orbitDensity`, `orbitMean`,
  `orbitVariance`, `equivariantOrbitGram`, `equivariantOrbitWeight`, `equivariantOrbitMean`.
* Section 3.5 (`sec:der`, `eq:st`): `NormalInverseGammaPrior`,
  `NormalInverseGammaPrior.prediction`, `NormalInverseGammaPrior.aleatoricUncertainty`,
  `NormalInverseGammaPrior.epistemicUncertainty`, `NormalInverseGammaPrior.studentTPDFReal`.
* Section 4.1 (`sec:class_bounds`, `eq:ECE`, `eq:well_def`) & Section 4.4: `fiberAcc`, `ece`,
  `minorityOrbitDissent`.
* Section 5.1 (`eq:domain_restrict_reg`, `def:GENCE`, `eq:ENCE`, `eq:alt_ENCE`): `vecAbs`,
  `vecSqrt`, `vecSq`, `fiberErrReg`, `gence`, `genceSq`, `genceSqScalar`.
* Section 6 (`sec:uncertainty_taxonomy`): `aleatoricBleed`.
* Appendix A (`sec:iterated_integral`): `integral_orbitMeasure`,
  `IsOrbitDecomposition.integral_eq`.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Equivariance, invariance, and symmetry taxonomy (Sections 3.1 & 3.3) -/

section Symmetry

/-- A map `h : X → Y` is `G`-equivariant if `h (g • x) = g • h x` for all `g : G` and `x : X`. -/
def IsEquivariant (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (h : X → Y) : Prop :=
  ∀ (g : G) (x : X), h (g • x) = g • h x

/-- Definitional unfolding of `IsEquivariant`. -/
theorem isEquivariant_def (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (h : X → Y) :
    IsEquivariant G h = ∀ (g : G) (x : X), h (g • x) = g • h x := by rfl

@[simp]
theorem isEquivariant_iff {G X Y : Type*} [SMul G X] [SMul G Y] {h : X → Y} :
    IsEquivariant G h ↔ ∀ (g : G) (x : X), h (g • x) = g • h x := by rfl

/-- A map `h : X → Y` is `G`-invariant if `h (g • x) = h x` for all `g : G` and `x : X`. -/
def IsInvariant (G : Type*) {X Y : Type*} [SMul G X] (h : X → Y) : Prop :=
  ∀ (g : G) (x : X), h (g • x) = h x

/-- Definitional unfolding of `IsInvariant`. -/
theorem isInvariant_def (G : Type*) {X Y : Type*} [SMul G X] (h : X → Y) :
    IsInvariant G h = ∀ (g : G) (x : X), h (g • x) = h x := by rfl

@[simp]
theorem isInvariant_iff {G X Y : Type*} [SMul G X] {h : X → Y} :
    IsInvariant G h ↔ ∀ (g : G) (x : X), h (g • x) = h x := by rfl

/-- Post-composing a `G`-invariant map with any function preserves `G`-invariance. -/
theorem IsInvariant.comp {G X Y Z : Type*} [SMul G X] {h : X → Y}
    (hh : IsInvariant G h) (φ : Y → Z) : IsInvariant G (φ ∘ h) :=
  fun g x ↦ congrArg φ (hh g x)

/-- Linear-representation equivariance `h (g • x) = ρY g (h x)` for continuous linear operators
`ρY : G → (Y →L[ℝ] Y)`. -/
def IsRepEquivariant {G X Y : Type*} [SMul G X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ρY : G → (Y →L[ℝ] Y)) (h : X → Y) : Prop :=
  ∀ (g : G) (x : X), h (g • x) = ρY g (h x)

/-- Definitional unfolding of `IsRepEquivariant`. -/
theorem isRepEquivariant_def {G X Y : Type*} [SMul G X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (ρY : G → (Y →L[ℝ] Y)) (h : X → Y) :
    IsRepEquivariant ρY h = ∀ (g : G) (x : X), h (g • x) = ρY g (h x) := by rfl

@[simp]
theorem isRepEquivariant_iff {G X Y : Type*} [SMul G X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {ρY : G → (Y →L[ℝ] Y)} {h : X → Y} :
    IsRepEquivariant ρY h ↔ ∀ (g : G) (x : X), h (g • x) = ρY g (h x) := by rfl

/-- Trivial identity output representation reduces `IsRepEquivariant` to `IsInvariant`
(Section 3.1). -/
theorem isRepEquivariant_id_iff_isInvariant {G X Y : Type*} [SMul G X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {h : X → Y} :
    IsRepEquivariant (fun _ : G ↦ ContinuousLinearMap.id ℝ Y) h ↔ IsInvariant G h := by rfl

/-- Pointwise correct equivariance at `(g, x)` with respect to density `p` and ground truth `f`
(Definitions 3.5–3.7 of Wang et al. 2024, Section 3.3): `p x ≠ 0`, `p (g • x) ≠ 0`, and
`f (g • x) = g • f x`. -/
def IsPointwiseCorrectEquivariant {G X Y : Type*} [SMul G X] [SMul G Y]
    (p : X → ℝ) (f : X → Y) (g : G) (x : X) : Prop :=
  p x ≠ 0 ∧ p (g • x) ≠ 0 ∧ f (g • x) = g • f x

/-- Definitional unfolding of `IsPointwiseCorrectEquivariant`. -/
theorem isPointwiseCorrectEquivariant_def {G X Y : Type*} [SMul G X] [SMul G Y]
    (p : X → ℝ) (f : X → Y) (g : G) (x : X) :
    IsPointwiseCorrectEquivariant p f g x =
      (p x ≠ 0 ∧ p (g • x) ≠ 0 ∧ f (g • x) = g • f x) := by rfl

@[simp]
theorem isPointwiseCorrectEquivariant_iff {G X Y : Type*} [SMul G X] [SMul G Y]
    {p : X → ℝ} {f : X → Y} {g : G} {x : X} :
    IsPointwiseCorrectEquivariant p f g x ↔ p x ≠ 0 ∧ p (g • x) ≠ 0 ∧ f (g • x) = g • f x := by
  rfl

/-- Pointwise incorrect equivariance at `(g, x)`: `p x ≠ 0`, `p (g • x) ≠ 0`, and
`f (g • x) ≠ g • f x` (Section 3.3). -/
def IsPointwiseIncorrectEquivariant {G X Y : Type*} [SMul G X] [SMul G Y]
    (p : X → ℝ) (f : X → Y) (g : G) (x : X) : Prop :=
  p x ≠ 0 ∧ p (g • x) ≠ 0 ∧ f (g • x) ≠ g • f x

/-- Definitional unfolding of `IsPointwiseIncorrectEquivariant`. -/
theorem isPointwiseIncorrectEquivariant_def {G X Y : Type*} [SMul G X] [SMul G Y]
    (p : X → ℝ) (f : X → Y) (g : G) (x : X) :
    IsPointwiseIncorrectEquivariant p f g x =
      (p x ≠ 0 ∧ p (g • x) ≠ 0 ∧ f (g • x) ≠ g • f x) := by rfl

@[simp]
theorem isPointwiseIncorrectEquivariant_iff {G X Y : Type*} [SMul G X] [SMul G Y]
    {p : X → ℝ} {f : X → Y} {g : G} {x : X} :
    IsPointwiseIncorrectEquivariant p f g x ↔ p x ≠ 0 ∧ p (g • x) ≠ 0 ∧ f (g • x) ≠ g • f x := by
  rfl

/-- Pointwise extrinsic equivariance at `(g, x)`: `p x ≠ 0` while `p (g • x) = 0`, moving an
in-distribution point out of the support of `p` (Section 3.3). -/
def IsPointwiseExtrinsicEquivariant {G X : Type*} [SMul G X]
    (p : X → ℝ) (g : G) (x : X) : Prop :=
  p x ≠ 0 ∧ p (g • x) = 0

/-- Definitional unfolding of `IsPointwiseExtrinsicEquivariant`. -/
theorem isPointwiseExtrinsicEquivariant_def {G X : Type*} [SMul G X]
    (p : X → ℝ) (g : G) (x : X) :
    IsPointwiseExtrinsicEquivariant p g x = (p x ≠ 0 ∧ p (g • x) = 0) := by rfl

@[simp]
theorem isPointwiseExtrinsicEquivariant_iff {G X : Type*} [SMul G X]
    {p : X → ℝ} {g : G} {x : X} :
    IsPointwiseExtrinsicEquivariant p g x ↔ p x ≠ 0 ∧ p (g • x) = 0 := by rfl

/-- Global correct equivariance across all in-support points `p x ≠ 0` and transformations `g : G`
(Section 3.3). -/
def HasCorrectEquivariance (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y]
    (p : X → ℝ) (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), p x ≠ 0 → IsPointwiseCorrectEquivariant p f g x

/-- Definitional unfolding of `HasCorrectEquivariance`. -/
theorem hasCorrectEquivariance_def (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y]
    (p : X → ℝ) (f : X → Y) :
    HasCorrectEquivariance G p f =
      ∀ (g : G) (x : X), p x ≠ 0 → IsPointwiseCorrectEquivariant p f g x := by rfl

@[simp]
theorem hasCorrectEquivariance_iff {G X Y : Type*} [SMul G X] [SMul G Y]
    {p : X → ℝ} {f : X → Y} :
    HasCorrectEquivariance G p f ↔
      ∀ (g : G) (x : X), p x ≠ 0 → IsPointwiseCorrectEquivariant p f g x := by rfl

/-- Exhaustive trichotomy of the pointwise equivariance taxonomy at any in-support point
`p x ≠ 0` (Section 3.3). -/
theorem pointwiseEquivariance_trichotomy {G X Y : Type*} [SMul G X] [SMul G Y]
    {p : X → ℝ} {f : X → Y} (g : G) {x : X} (hx : p x ≠ 0) :
    IsPointwiseCorrectEquivariant p f g x ∨
      IsPointwiseIncorrectEquivariant p f g x ∨
      IsPointwiseExtrinsicEquivariant p g x := by
  by_cases hgx : p (g • x) = 0
  · exact Or.inr (Or.inr ⟨hx, hgx⟩)
  · by_cases hf : f (g • x) = g • f x
    · exact Or.inl ⟨hx, hgx, hf⟩
    · exact Or.inr (Or.inl ⟨hx, hgx, hf⟩)

end Symmetry

/-! ### Classification and regression error functionals (Section 3.2) -/

section Errors

/-- Classification error rate `𝔼_{x ∼ μ}[1(f(x) ≠ h(x))]` under measure `μ` (Section 3.2). -/
noncomputable def errCls {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (f h : X → Y) : ℝ :=
  ∫ x, {z : X | f z ≠ h z}.indicator (1 : X → ℝ) x ∂μ

/-- Definitional unfolding of `errCls`. -/
theorem errCls_def {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (f h : X → Y) :
    errCls μ f h = ∫ x, {z : X | f z ≠ h z}.indicator (1 : X → ℝ) x ∂μ := by rfl

/-- Classification accuracy `𝔼_{x ∼ μ}[1(f(x) = h(x))]` under measure `μ` (Sections 3.2 & 4.1). -/
noncomputable def accCls {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (f h : X → Y) : ℝ :=
  ∫ x, {z : X | f z = h z}.indicator (1 : X → ℝ) x ∂μ

/-- Definitional unfolding of `accCls`. -/
theorem accCls_def {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (f h : X → Y) :
    accCls μ f h = ∫ x, {z : X | f z = h z}.indicator (1 : X → ℝ) x ∂μ := by rfl

/-- Classification error is nonnegative for every measure `μ`. -/
theorem errCls_nonneg {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (f h : X → Y) :
    0 ≤ errCls μ f h :=
  integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Classification accuracy is nonnegative for every measure `μ`. -/
theorem accCls_nonneg {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (f h : X → Y) :
    0 ≤ accCls μ f h :=
  integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Classification accuracy under any probability measure is at most `1`. -/
theorem accCls_le_one {X Y : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f h : X → Y) : accCls μ f h ≤ 1 := by
  by_cases hint : Integrable ({z : X | f z = h z}.indicator (1 : X → ℝ)) μ
  · calc accCls μ f h ≤ ∫ _ : X, (1 : ℝ) ∂μ :=
          integral_mono hint (integrable_const 1) fun x ↦
            Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
      _ = 1 := by simp
  · rw [accCls, integral_undef hint]
    exact zero_le_one

/-- Accuracy and classification error sum to `1` under any probability measure when the agreement
set `{z | f z = h z}` is measurable. -/
theorem accCls_add_errCls {X Y : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f h : X → Y} (hm : MeasurableSet {z : X | f z = h z}) :
    accCls μ f h + errCls μ f h = 1 := by
  have h1 : Integrable ({z : X | f z = h z}.indicator (1 : X → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hm
  have h2 : Integrable ({z : X | f z ≠ h z}.indicator (1 : X → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hm.compl
  rw [accCls, errCls, ← integral_add h1 h2]
  have hsum : ∀ x : X, {z : X | f z = h z}.indicator (1 : X → ℝ) x +
      {z : X | f z ≠ h z}.indicator (1 : X → ℝ) x = 1 := fun x ↦ by
    by_cases hfx : f x = h x <;> simp [hfx]
  simp [hsum]

/-- Squared-norm regression error `𝔼_{x ∼ μ}[‖h(x) - f(x)‖²]` under measure `μ` (Section 3.2). -/
noncomputable def errReg {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    (μ : Measure X) (f h : X → E) : ℝ :=
  ∫ x, ‖h x - f x‖ ^ 2 ∂μ

/-- Definitional unfolding of `errReg`. -/
theorem errReg_def {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    (μ : Measure X) (f h : X → E) : errReg μ f h = ∫ x, ‖h x - f x‖ ^ 2 ∂μ := by rfl

/-- Regression error is nonnegative for every measure `μ`. -/
theorem errReg_nonneg {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    (μ : Measure X) (f h : X → E) : 0 ≤ errReg μ f h :=
  integral_nonneg fun x ↦ sq_nonneg ‖h x - f x‖

end Errors

/-! ### Iterated integration over fundamental domains and orbits (Section 3.1 & Appendix A) -/

section OrbitIntegration

/-- The orbit measure on `G • x ⊆ X` obtained by pushing forward the Jacobian-weighted group
measure `α(x, g) dμG(g)` along the orbit map `g ↦ g • x` (Appendix A). -/
noncomputable def orbitMeasure {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    (μG : Measure G) (α : X → G → ℝ) (x : X) : Measure X :=
  (μG.withDensity fun g ↦ ENNReal.ofReal (α x g)).map (· • x)

/-- Definitional unfolding of `orbitMeasure`. -/
theorem orbitMeasure_def {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    (μG : Measure G) (α : X → G → ℝ) (x : X) :
    orbitMeasure μG α x = (μG.withDensity fun g ↦ ENNReal.ofReal (α x g)).map (· • x) := by rfl

/-- Appendix A iterated-orbit lifting identity `∫_{Gx} φ(z) dz = ∫_G φ(g • x) α(x, g) dg` for
vector-valued Bochner integrals. -/
theorem integral_orbitMeasure {G X E : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μG : Measure G} {α : X → G → ℝ} {x : X}
    (hsmul : Measurable (· • x : G → X)) (hα_meas : Measurable (α x))
    (hα_nn : ∀ g, 0 ≤ α x g) {φ : X → E} (hφ : AEStronglyMeasurable φ (orbitMeasure μG α x)) :
    ∫ z, φ z ∂orbitMeasure μG α x = ∫ g, α x g • φ (g • x) ∂μG := by
  rw [orbitMeasure, integral_map hsmul.aemeasurable hφ,
    integral_withDensity_eq_integral_toReal_smul hα_meas.ennreal_ofReal
      (ae_of_all _ fun g ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hα_nn g)]

/-- Real-valued form of the Appendix A orbit integral identity
`∫_{Gx} φ(z) dz = ∫_G φ(g • x) * α(x, g) dg`. -/
theorem integral_orbitMeasure_real {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    [SMul G X] {μG : Measure G} {α : X → G → ℝ} {x : X}
    (hsmul : Measurable (· • x : G → X)) (hα_meas : Measurable (α x))
    (hα_nn : ∀ g, 0 ≤ α x g) {φ : X → ℝ} (hφ : AEStronglyMeasurable φ (orbitMeasure μG α x)) :
    ∫ z, φ z ∂orbitMeasure μG α x = ∫ g, φ (g • x) * α x g ∂μG := by
  rw [integral_orbitMeasure hsmul hα_meas hα_nn hφ]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- A fundamental-domain orbit decomposition of a reference measure `μX` on a `G`-space `X` into a
transversal measure `ν` concentrated on fundamental domain `F ⊆ X` and the Jacobian-weighted orbit
measures `orbitMeasure μG α x` (Section 3.1, Assumption 2, and Appendix A). -/
structure IsOrbitDecomposition (G : Type*) {X : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace X] [MulAction G X] (F : Set X) (μX ν : Measure X)
    (μG : Measure G) (α : X → G → ℝ) : Prop where
  /-- Joint measurability of the group action `G × X → X`. -/
  measurable_smul : Measurable fun p : G × X ↦ p.1 • p.2
  /-- Joint measurability of the orbit Jacobian `α : X × G → ℝ`. -/
  measurable_weight : Measurable (Function.uncurry α)
  /-- Nonnegativity of the orbit Jacobian `α(x, g) ≥ 0`. -/
  weight_nonneg : ∀ x g, 0 ≤ α x g
  /-- Right-equivariance `α(h • x, g) = α(x, g * h)` of the orbit Jacobian along each orbit. -/
  weight_smul : ∀ (h g : G) (x : X), α (h • x) g = α x (g * h)
  /-- Right multiplication invariance of the group reference measure `μG`. -/
  isMulRightInvariant : Measure.IsMulRightInvariant μG
  /-- The transversal measure `ν` is supported on the fundamental domain `F`. -/
  null_compl : ν Fᶜ = 0
  /-- Fubini/disintegration identity `∫_X = ∫_F ∫_{Gx}`. -/
  bind_eq : ν.bind (orbitMeasure μG α) = μX

section DecompositionAPI

variable {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
  {F : Set X} {μX ν : Measure X} {μG : Measure G} {α : X → G → ℝ}

/-- Measurability of the orbit map `g ↦ g • x` from `IsOrbitDecomposition`. -/
theorem IsOrbitDecomposition.measurable_smul_left
    (h : IsOrbitDecomposition G F μX ν μG α) (x : X) : Measurable (· • x : G → X) :=
  h.measurable_smul.comp (measurable_id.prodMk measurable_const)

/-- Measurability of the translation `x ↦ g • x` from `IsOrbitDecomposition`. -/
theorem IsOrbitDecomposition.measurable_smul_right
    (h : IsOrbitDecomposition G F μX ν μG α) (g : G) : Measurable (g • · : X → X) :=
  h.measurable_smul.comp (measurable_const.prodMk measurable_id)

/-- Measurability of `g ↦ α x g` for fixed `x : X` from `IsOrbitDecomposition`. -/
theorem IsOrbitDecomposition.measurable_weight_apply
    (h : IsOrbitDecomposition G F μX ν μG α) (x : X) : Measurable (α x) :=
  h.measurable_weight.comp (measurable_const.prodMk measurable_id)

/-- Restriction `ν.restrict F` coincides with `ν` since `ν Fᶜ = 0`. -/
theorem IsOrbitDecomposition.restrict_eq_self
    (h : IsOrbitDecomposition G F μX ν μG α) : ν.restrict F = ν :=
  Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr h.null_compl)

/-- Orbit invariance of `orbitMeasure`: points in the same `G`-orbit have the exact same orbit
measure `orbitMeasure μG α (k • x) = orbitMeasure μG α x`. -/
theorem IsOrbitDecomposition.orbitMeasure_smul [MeasurableMul G]
    (h : IsOrbitDecomposition G F μX ν μG α) (k : G) (x : X) :
    orbitMeasure μG α (k • x) = orbitMeasure μG α x := by
  have : μG.IsMulRightInvariant := h.isMulRightInvariant
  ext B hB
  have hsmul_x : Measurable (· • x : G → X) := h.measurable_smul_left x
  have hsmul_kx : Measurable (· • (k • x) : G → X) := h.measurable_smul_left (k • x)
  rw [orbitMeasure, orbitMeasure, Measure.map_apply hsmul_kx hB, Measure.map_apply hsmul_x hB,
    withDensity_apply _ (hsmul_kx hB), withDensity_apply _ (hsmul_x hB),
    ← lintegral_indicator (hsmul_kx hB), ← lintegral_indicator (hsmul_x hB)]
  have hfun : ((· • (k • x)) ⁻¹' B).indicator (fun g' ↦ ENNReal.ofReal (α (k • x) g')) =
      fun g : G ↦ ((· • x) ⁻¹' B).indicator (fun g' ↦ ENNReal.ofReal (α x g')) (g * k) := by
    ext g
    by_cases hmem : (g * k) • x ∈ B
    · have hmem' : g • (k • x) ∈ B := by rwa [← mul_smul]
      simp [Set.mem_preimage, hmem, hmem', h.weight_smul]
    · have hmem' : g • (k • x) ∉ B := by rwa [← mul_smul]
      simp [Set.mem_preimage, hmem, hmem']
  rw [hfun, lintegral_mul_right_eq_self]

/-- Every `G`-invariant function is constant on `orbitMeasure μG α x`: integrating `φ z * ψ (h z)`
equals `(∫ φ z) * ψ (h x)`. -/
theorem IsOrbitDecomposition.integral_orbitMeasure_mul_of_isInvariant
    (h : IsOrbitDecomposition G F μX ν μG α) {Y : Type*} {φ : X → ℝ} {hY : X → Y}
    (hhY : IsInvariant G hY) (ψ : Y → ℝ) (x : X)
    (hφ : AEStronglyMeasurable (fun z ↦ φ z * ψ (hY z)) (orbitMeasure μG α x))
    (hφ' : AEStronglyMeasurable φ (orbitMeasure μG α x)) :
    ∫ z, φ z * ψ (hY z) ∂orbitMeasure μG α x = (∫ z, φ z ∂orbitMeasure μG α x) * ψ (hY x) := by
  rw [integral_orbitMeasure_real (h.measurable_smul_left x) (h.measurable_weight_apply x)
      (h.weight_nonneg x) hφ,
    integral_orbitMeasure_real (h.measurable_smul_left x) (h.measurable_weight_apply x)
      (h.weight_nonneg x) hφ']
  have heq : (fun g : G ↦ φ (g • x) * ψ (hY (g • x)) * α x g) =
      fun g : G ↦ φ (g • x) * α x g * ψ (hY x) := by
    ext g
    rw [hhY g x]
    ring
  rw [heq, integral_mul_const]

/-- Nonnegative iterated integration `∫⁻_X f = ∫⁻_{x ∈ F} ∫⁻_{z ∈ Gx} f(z)` for an orbit
decomposition. -/
theorem IsOrbitDecomposition.lintegral_eq (h : IsOrbitDecomposition G F μX ν μG α)
    {f : X → ℝ≥0∞} (hf : Measurable f)
    (hmeas_orb : AEMeasurable (orbitMeasure μG α) ν) :
    ∫⁻ x, f x ∂μX = ∫⁻ x in F, ∫⁻ z, f z ∂orbitMeasure μG α x ∂ν := by
  rw [← h.bind_eq, Measure.lintegral_bind hmeas_orb hf.aemeasurable, h.restrict_eq_self]

/-- Bochner iterated integration `∫_X f = ∫_{x ∈ F} ∫_{z ∈ Gx} f(z)` for an orbit decomposition. -/
theorem IsOrbitDecomposition.integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsOrbitDecomposition G F μX ν μG α) {f : X → E}
    (hmeas_orb : AEMeasurable (orbitMeasure μG α) ν) (hf_int : Integrable f μX) :
    ∫ x, f x ∂μX = ∫ x in F, ∫ z, f z ∂orbitMeasure μG α x ∂ν := by
  have hf_int' : Integrable f (ν.bind (orbitMeasure μG α)) := h.bind_eq ▸ hf_int
  rw [← h.bind_eq, Measure.integral_bind hmeas_orb hf_int', h.restrict_eq_self]

/-- Transversal integrability of orbit integrals from `Integrable f μX`. -/
theorem IsOrbitDecomposition.integrable_orbitIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : IsOrbitDecomposition G F μX ν μG α) {f : X → E}
    (hmeas_orb : Measurable (orbitMeasure μG α)) (hf_int : Integrable f μX) :
    IntegrableOn (fun x ↦ ∫ z, f z ∂orbitMeasure μG α x) F ν := by
  have hf_int' : Integrable f (ν.bind (orbitMeasure μG α)) := h.bind_eq ▸ hf_int
  rw [IntegrableOn, h.restrict_eq_self]
  exact Measure.integrable_integral_bind hmeas_orb hf_int'

end DecompositionAPI

end OrbitIntegration

/-! ### Orbit dissent and orbit moments (Sections 3.4 & 4.4) -/

section OrbitMoments

/-- Integrated probability density `p(Gx) = ∫_{Gx} q(z) dz` on the orbit of `x` (Section 3.4). -/
noncomputable def orbitDensity {X : Type*} [MeasurableSpace X]
    (orb : X → Measure X) (q : X → ℝ) (x : X) : ℝ :=
  ∫ z, q z ∂orb x

/-- Definitional unfolding of `orbitDensity`. -/
theorem orbitDensity_def {X : Type*} [MeasurableSpace X]
    (orb : X → Measure X) (q : X → ℝ) (x : X) :
    orbitDensity orb q x = ∫ z, q z ∂orb x := by rfl

/-- Orbit density is nonnegative when `q ≥ 0`. -/
theorem orbitDensity_nonneg {X : Type*} [MeasurableSpace X]
    (orb : X → Measure X) {q : X → ℝ} (hq : ∀ z, 0 ≤ q z) (x : X) :
    0 ≤ orbitDensity orb q x :=
  integral_nonneg hq

/-- Majority label total dissent `k(Gx) = min_{y ∈ Y} ∫_{Gx} q(z) 1(f(z) ≠ y) dz`
(Definition 1, Section 3.4). -/
noncomputable def majorityOrbitDissent {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (orb : X → Measure X) (q : X → ℝ) (f : X → Y) (x : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun y ↦
    ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orb x

/-- Definitional unfolding of `majorityOrbitDissent`. -/
theorem majorityOrbitDissent_def {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (orb : X → Measure X) (q : X → ℝ) (f : X → Y) (x : X) :
    majorityOrbitDissent orb q f x = Finset.univ.inf' Finset.univ_nonempty fun y ↦
      ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orb x := by rfl

/-- Majority label dissent is at most the orbit disagreement with any fixed label `y : Y`. -/
theorem majorityOrbitDissent_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (orb : X → Measure X) (q : X → ℝ) (f : X → Y) (x : X) (y : Y) :
    majorityOrbitDissent orb q f x ≤
      ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orb x :=
  Finset.inf'_le _ (Finset.mem_univ y)

/-- Majority label dissent is nonnegative when `q ≥ 0`. -/
theorem majorityOrbitDissent_nonneg {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (orb : X → Measure X) {q : X → ℝ} (hq : ∀ z, 0 ≤ q z) (f : X → Y) (x : X) :
    0 ≤ majorityOrbitDissent orb q f x :=
  Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦
    integral_nonneg fun z ↦ mul_nonneg (hq z) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)

/-- Minority label total dissent `κ(Gx) = max_{y ∈ Y} ∫_{Gx} q(z) 1(f(z) ≠ y) dz`
(Definition 3, Section 4.4). -/
noncomputable def minorityOrbitDissent {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (orb : X → Measure X) (q : X → ℝ) (f : X → Y) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun y ↦
    ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orb x

/-- Definitional unfolding of `minorityOrbitDissent`. -/
theorem minorityOrbitDissent_def {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (orb : X → Measure X) (q : X → ℝ) (f : X → Y) (x : X) :
    minorityOrbitDissent orb q f x = Finset.univ.sup' Finset.univ_nonempty fun y ↦
      ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orb x := by rfl

/-- Orbit disagreement with any fixed label `y : Y` is at most the minority label dissent. -/
theorem le_minorityOrbitDissent {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (orb : X → Measure X) (q : X → ℝ) (f : X → Y) (x : X) (y : Y) :
    ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orb x ≤
      minorityOrbitDissent orb q f x :=
  Finset.le_sup' (fun y' ↦ ∫ z, q z * {w : X | f w ≠ y'}.indicator (1 : X → ℝ) z ∂orb x)
    (Finset.mem_univ y)

/-- Orbit mean `𝔼_{Gx}[f] = (∫_{Gx} q(z) f(z) dz) / (∫_{Gx} q(z) dz)` (Section 3.4 & 5.1). -/
noncomputable def orbitMean {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (orb : X → Measure X) (q : X → ℝ) (f : X → E) (x : X) : E :=
  (orbitDensity orb q x)⁻¹ • ∫ z, q z • f z ∂orb x

/-- Definitional unfolding of `orbitMean`. -/
theorem orbitMean_def {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (orb : X → Measure X) (q : X → ℝ) (f : X → E) (x : X) :
    orbitMean orb q f x = (orbitDensity orb q x)⁻¹ • ∫ z, q z • f z ∂orb x := by rfl

/-- Orbit variance `𝕍_{Gx}[f] = (∫_{Gx} q(z) ‖𝔼_{Gx}[f] - f(z)‖² dz) / p(Gx)`
(Section 3.4 & 5.1). -/
noncomputable def orbitVariance {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (orb : X → Measure X) (q : X → ℝ) (f : X → E) (x : X) : ℝ :=
  (orbitDensity orb q x)⁻¹ * ∫ z, q z * ‖orbitMean orb q f x - f z‖ ^ 2 ∂orb x

/-- Definitional unfolding of `orbitVariance`. -/
theorem orbitVariance_def {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (orb : X → Measure X) (q : X → ℝ) (f : X → E) (x : X) :
    orbitVariance orb q f x =
      (orbitDensity orb q x)⁻¹ * ∫ z, q z * ‖orbitMean orb q f x - f z‖ ^ 2 ∂orb x := by rfl

/-- Orbit variance is nonnegative when `q ≥ 0`. -/
theorem orbitVariance_nonneg {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (orb : X → Measure X) {q : X → ℝ} (hq : ∀ z, 0 ≤ q z)
    (f : X → E) (x : X) : 0 ≤ orbitVariance orb q f x :=
  mul_nonneg (inv_nonneg.2 (orbitDensity_nonneg orb hq x))
    (integral_nonneg fun z ↦ mul_nonneg (hq z) (sq_nonneg _))

/-- Equivariant orbit Gram operator `Q_{Gx} = ∫_G p(gx) ρ_Y(g)† ρ_Y(g) α(x, g) dg`
(Wang et al. Theorem 4.9, Section 3.4). -/
noncomputable def equivariantOrbitGram {G X E : Type*} [Group G] [MeasurableSpace G]
    [MulAction G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μG : Measure G) (ρY : G →* (E →L[ℝ] E)) (p : X → ℝ) (α : X → G → ℝ) (x : X) : E →L[ℝ] E :=
  ∫ g, (p (g • x) * α x g) • ((ρY g).adjoint * ρY g) ∂μG

/-- Definitional unfolding of `equivariantOrbitGram`. -/
theorem equivariantOrbitGram_def {G X E : Type*} [Group G] [MeasurableSpace G]
    [MulAction G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μG : Measure G) (ρY : G →* (E →L[ℝ] E)) (p : X → ℝ) (α : X → G → ℝ) (x : X) :
    equivariantOrbitGram μG ρY p α x =
      ∫ g, (p (g • x) * α x g) • ((ρY g).adjoint * ρY g) ∂μG := by rfl

/-- Normalized operator weight `q(gx) = Q_{Gx}⁻¹ p(gx) ρ_Y(g)† ρ_Y(g) α(x, g)` satisfying
`∫_G q(gx) dg = Id` when `Q_{Gx}` is invertible (Section 3.4). -/
noncomputable def equivariantOrbitWeight {G X E : Type*} [Group G] [MeasurableSpace G]
    [MulAction G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μG : Measure G) (ρY : G →* (E →L[ℝ] E)) (p : X → ℝ) (α : X → G → ℝ)
    (x : X) (g : G) : E →L[ℝ] E :=
  Ring.inverse (equivariantOrbitGram μG ρY p α x) *
    ((p (g • x) * α x g) • ((ρY g).adjoint * ρY g))

/-- Definitional unfolding of `equivariantOrbitWeight`. -/
theorem equivariantOrbitWeight_def {G X E : Type*} [Group G] [MeasurableSpace G]
    [MulAction G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μG : Measure G) (ρY : G →* (E →L[ℝ] E)) (p : X → ℝ) (α : X → G → ℝ) (x : X) (g : G) :
    equivariantOrbitWeight μG ρY p α x g =
      Ring.inverse (equivariantOrbitGram μG ρY p α x) *
        ((p (g • x) * α x g) • ((ρY g).adjoint * ρY g)) := by rfl

/-- Equivariant orbit mean `ℰ_G[f, x] = ∫_G q(gx) (ρ_Y(g⁻¹) f(gx)) dg` (Section 3.4). -/
noncomputable def equivariantOrbitMean {G X E : Type*} [Group G] [MeasurableSpace G]
    [MulAction G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μG : Measure G) (ρY : G →* (E →L[ℝ] E)) (p : X → ℝ) (α : X → G → ℝ)
    (f : X → E) (x : X) : E :=
  ∫ g, equivariantOrbitWeight μG ρY p α x g (ρY g⁻¹ (f (g • x))) ∂μG

/-- Definitional unfolding of `equivariantOrbitMean`. -/
theorem equivariantOrbitMean_def {G X E : Type*} [Group G] [MeasurableSpace G]
    [MulAction G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μG : Measure G) (ρY : G →* (E →L[ℝ] E)) (p : X → ℝ) (α : X → G → ℝ) (f : X → E) (x : X) :
    equivariantOrbitMean μG ρY p α f x =
      ∫ g, equivariantOrbitWeight μG ρY p α x g (ρY g⁻¹ (f (g • x))) ∂μG := by rfl

end OrbitMoments

/-! ### Normal-Inverse-Gamma evidential prior and moments (Section 3.5) -/

section EvidentialRegression

/-- Four-parameter Normal-Inverse-Gamma conjugate prior distribution `m = (γ, ν, α, β)` with
`ν > 0`, `α > 1`, `β > 0` for evidential regression (Amini et al. 2020, Section 3.5). -/
@[ext]
structure NormalInverseGammaPrior where
  /-- Predictive center `γ ∈ ℝ`. -/
  γ : ℝ
  /-- Normal precision scale `ν > 0`. -/
  ν : ℝ
  /-- Inverse-Gamma shape `α > 1`. -/
  α : ℝ
  /-- Inverse-Gamma scale `β > 0`. -/
  β : ℝ
  /-- Positivity of `ν`. -/
  ν_pos : 0 < ν
  /-- Shape condition `1 < α` ensuring finite variance expectation. -/
  one_lt_α : 1 < α
  /-- Positivity of `β`. -/
  β_pos : 0 < β

/-- Predictive mean `𝔼[μ] = γ` (Section 3.5). -/
def NormalInverseGammaPrior.prediction (m : NormalInverseGammaPrior) : ℝ := m.γ

@[simp]
theorem NormalInverseGammaPrior.prediction_eq (m : NormalInverseGammaPrior) :
    m.prediction = m.γ := by rfl

/-- Aleatoric uncertainty `𝔼[σ²] = β / (α - 1)` under `σ² ∼ InvGamma(α, β)` (Section 3.5). -/
noncomputable def NormalInverseGammaPrior.aleatoricUncertainty
    (m : NormalInverseGammaPrior) : ℝ :=
  m.β / (m.α - 1)

/-- Definitional unfolding of `NormalInverseGammaPrior.aleatoricUncertainty`. -/
theorem NormalInverseGammaPrior.aleatoricUncertainty_def (m : NormalInverseGammaPrior) :
    m.aleatoricUncertainty = m.β / (m.α - 1) := by rfl

/-- Epistemic uncertainty `Var[μ] = β / (ν * (α - 1))` (Section 3.5). -/
noncomputable def NormalInverseGammaPrior.epistemicUncertainty
    (m : NormalInverseGammaPrior) : ℝ :=
  m.β / (m.ν * (m.α - 1))

/-- Definitional unfolding of `NormalInverseGammaPrior.epistemicUncertainty`. -/
theorem NormalInverseGammaPrior.epistemicUncertainty_def (m : NormalInverseGammaPrior) :
    m.epistemicUncertainty = m.β / (m.ν * (m.α - 1)) := by rfl

/-- Scale `σ = √(β (1 + ν) / (α ν))` of the Student-t marginal predictive distribution
`St(y; γ, σ, 2α)` in Section 3.5 (`eq:st`). -/
noncomputable def NormalInverseGammaPrior.studentTScale (m : NormalInverseGammaPrior) : ℝ :=
  √(m.β * (1 + m.ν) / (m.α * m.ν))

/-- Definitional unfolding of `NormalInverseGammaPrior.studentTScale`. -/
theorem NormalInverseGammaPrior.studentTScale_def (m : NormalInverseGammaPrior) :
    m.studentTScale = √(m.β * (1 + m.ν) / (m.α * m.ν)) := by rfl

/-- Location-scale Student-t predictive density `St(t; γ, σ, 2α)` expressed via canonical
`TauCeti.Probability.studentTPDFReal` (Section 3.5, `eq:st`). -/
noncomputable def NormalInverseGammaPrior.studentTPDFReal
    (m : NormalInverseGammaPrior) (t : ℝ) : ℝ :=
  (m.studentTScale)⁻¹ *
    TauCeti.Probability.studentTPDFReal (2 * m.α) ((t - m.γ) / m.studentTScale)

/-- Definitional unfolding of `NormalInverseGammaPrior.studentTPDFReal`. -/
theorem NormalInverseGammaPrior.studentTPDFReal_def (m : NormalInverseGammaPrior) (t : ℝ) :
    m.studentTPDFReal t = (m.studentTScale)⁻¹ *
      TauCeti.Probability.studentTPDFReal (2 * m.α) ((t - m.γ) / m.studentTScale) := by rfl

end EvidentialRegression

/-! ### Calibration error metrics: ECE, GENCE, GENCE_sq, and aleatoric bleed (Sections 4–6) -/

section CalibrationMetrics

/-- Fiberwise conditional accuracy `Acc_p(h) = ℙ(f(x) = h_Y(x) | h_P(x) = p)` evaluated under a
fiber conditional measure family `κ : ℝ → Measure X` (Section 4.1). -/
noncomputable def fiberAcc {X Y : Type*} [MeasurableSpace X]
    (κ : ℝ → Measure X) (f hY : X → Y) (p : ℝ) : ℝ :=
  accCls (κ p) f hY

/-- Definitional unfolding of `fiberAcc`. -/
theorem fiberAcc_def {X Y : Type*} [MeasurableSpace X]
    (κ : ℝ → Measure X) (f hY : X → Y) (p : ℝ) :
    fiberAcc κ f hY p = accCls (κ p) f hY := by rfl

@[simp]
theorem fiberAcc_apply {X Y : Type*} [MeasurableSpace X]
    (κ : ℝ → Measure X) (f hY : X → Y) (p : ℝ) :
    fiberAcc κ f hY p = ∫ x, {z : X | f z = hY z}.indicator (1 : X → ℝ) x ∂κ p := by rfl

/-- Expected Calibration Error `ECE(h) = ∫ |Acc_p(h) - p| dμP(p)` with respect to pushforward
confidence measure `μP` and fiber conditional distribution `κ` (Section 4.1, `eq:ECE`). -/
noncomputable def ece {X Y : Type*} [MeasurableSpace X]
    (μP : Measure ℝ) (κ : ℝ → Measure X) (f : X → Y) (h : X → Y × ℝ) : ℝ :=
  ∫ p, |fiberAcc κ f (Prod.fst ∘ h) p - p| ∂μP

/-- Definitional unfolding of `ece`. -/
theorem ece_def {X Y : Type*} [MeasurableSpace X]
    (μP : Measure ℝ) (κ : ℝ → Measure X) (f : X → Y) (h : X → Y × ℝ) :
    ece μP κ f h = ∫ p, |fiberAcc κ f (Prod.fst ∘ h) p - p| ∂μP := by rfl

/-- Coordinatewise absolute value `|v| = (|v_i|)_i` on `EuclideanSpace ℝ (Fin n)` (Section 5.1). -/
def vecAbs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ |v i|

@[simp]
theorem vecAbs_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecAbs v i = |v i| := by rfl

@[simp]
theorem norm_vecAbs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ‖vecAbs v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, vecAbs]

/-- Coordinatewise square root `√s = (√s_i)_i` on `EuclideanSpace ℝ (Fin n)` (Section 5.1). -/
noncomputable def vecSqrt {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ √(s i)

@[simp]
theorem vecSqrt_apply {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecSqrt s i = √(s i) := by rfl

/-- Coordinatewise square `v² = (v_i²)_i` on `EuclideanSpace ℝ (Fin n)` (Section 5.1). -/
def vecSq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (v i) ^ 2

@[simp]
theorem vecSq_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecSq v i = (v i) ^ 2 := by rfl

/-- Domain-restricted regression error `err_reg(h, s) = ∫_{X_s} ‖h_μ(x) - f(x)‖₂² d(κ s)(x)` on
variance fiber `s` (Section 5.1, `eq:domain_restrict_reg`). -/
noncomputable def fiberErrReg {X : Type*} [MeasurableSpace X] {n : ℕ}
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  errReg (κ s) f hμ

/-- Definitional unfolding of `fiberErrReg`. -/
theorem fiberErrReg_def {X : Type*} [MeasurableSpace X] {n : ℕ}
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin n)) :
    fiberErrReg κ f hμ s = errReg (κ s) f hμ := by rfl

@[simp]
theorem fiberErrReg_apply {X : Type*} [MeasurableSpace X] {n : ℕ}
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin n)) :
    fiberErrReg κ f hμ s = ∫ x, ‖hμ x - f x‖ ^ 2 ∂κ s := by rfl

/-- Generalized Expected Normalized Calibration Error (`GENCE`, Definition 4, `eq:ENCE`):
`∫_𝒮 (𝔼_{X_s}[‖√((2/π) s) - |h_μ(x) - f(x)|‖₂²]) / ‖√((2/π) s)‖₂² dμS(s)`. -/
noncomputable def gence {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μS : Measure (EuclideanSpace ℝ (Fin n)))
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s, (∫ x, ‖vecSqrt ((2 / Real.pi) • s) - vecAbs (hμ x - f x)‖ ^ 2 ∂κ s) /
    ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 ∂μS

/-- Definitional unfolding of `gence`. -/
theorem gence_def {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μS : Measure (EuclideanSpace ℝ (Fin n)))
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin n)) :
    gence μS κ f hμ =
      ∫ s, (∫ x, ‖vecSqrt ((2 / Real.pi) • s) - vecAbs (hμ x - f x)‖ ^ 2 ∂κ s) /
        ‖vecSqrt ((2 / Real.pi) • s)‖ ^ 2 ∂μS := by rfl

/-- Squared-residual Generalized Expected Normalized Calibration Error (`GENCE_sq`, `eq:alt_ENCE`):
`∫_𝒮 (𝔼_{X_s}[‖s - (h_μ(x) - f(x))²‖₂²]) / ‖s‖₂² dμS(s)`. -/
noncomputable def genceSq {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μS : Measure (EuclideanSpace ℝ (Fin n)))
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s, (∫ x, ‖s - vecSq (hμ x - f x)‖ ^ 2 ∂κ s) / ‖s‖ ^ 2 ∂μS

/-- Definitional unfolding of `genceSq`. -/
theorem genceSq_def {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μS : Measure (EuclideanSpace ℝ (Fin n)))
    (κ : EuclideanSpace ℝ (Fin n) → Measure X)
    (f hμ : X → EuclideanSpace ℝ (Fin n)) :
    genceSq μS κ f hμ =
      ∫ s, (∫ x, ‖s - vecSq (hμ x - f x)‖ ^ 2 ∂κ s) / ‖s‖ ^ 2 ∂μS := by rfl

/-- Scalar (`1`-dimensional) specialization of `GENCE_sq` (`Section 5.5`):
`∫ s, (∫ x, (s - (h_μ(x) - f(x))²)² d(κ s)(x)) / s² dμS(s)`. -/
noncomputable def genceSqScalar {X : Type*} [MeasurableSpace X]
    (μS : Measure ℝ) (κ : ℝ → Measure X) (f hμ : X → ℝ) : ℝ :=
  ∫ s, (∫ x, (s - (hμ x - f x) ^ 2) ^ 2 ∂κ s) / s ^ 2 ∂μS

/-- Definitional unfolding of `genceSqScalar`. -/
theorem genceSqScalar_def {X : Type*} [MeasurableSpace X]
    (μS : Measure ℝ) (κ : ℝ → Measure X) (f hμ : X → ℝ) :
    genceSqScalar μS κ f hμ = ∫ s, (∫ x, (s - (hμ x - f x) ^ 2) ^ 2 ∂κ s) / s ^ 2 ∂μS := by rfl

/-- Aleatoric bleed: squared-norm regression error `errReg μ f h` between predicted aleatoric
uncertainty `h : X → E` and ground-truth dispersion `f : X → E` (Definition 5, Section 6). -/
noncomputable def aleatoricBleed {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    (μ : Measure X) (f h : X → E) : ℝ :=
  errReg μ f h

/-- Definitional unfolding of `aleatoricBleed`. -/
theorem aleatoricBleed_def {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    (μ : Measure X) (f h : X → E) : aleatoricBleed μ f h = errReg μ f h := by rfl

@[simp]
theorem aleatoricBleed_apply {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    (μ : Measure X) (f h : X → E) : aleatoricBleed μ f h = ∫ x, ‖h x - f x‖ ^ 2 ∂μ := by rfl

end CalibrationMetrics

end Papers.arxiv_2510_21691
