module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Ramírez, Gonzalo Galiano, Emanuele
   Schiavi, "Non-convex non-local flows for saliency detection", arXiv:1805.09408 (v1),
   https://arxiv.org/abs/1805.09408. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Nonlocal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Variational Framework, Regularized Nonlocal Fluxes, and Energies

This module formalizes the variational energies, regularized nonlocal $p$-Laplacian kernels,
diffusion operators, and first-variation identities from Sections 2–3 of Ramírez, Galiano, and
Schiavi (`arXiv:1805.09408v1`).

## Main declarations

* `Papers.arxiv_1805_09408.radialTranslateKernel`,
  `Papers.arxiv_1805_09408.gaussianSpatialKernel`: symmetric nonnegative translation and
  Gaussian spatial weights on normed spaces.
* `Papers.arxiv_1805_09408.phiReg`, `Papers.arxiv_1805_09408.diffKernel`,
  `Papers.arxiv_1805_09408.semiImplicitKernel`: the regularized potential $\phi_{\varepsilon,p}$,
  flux kernel $k_{\varepsilon,p}$, and semi-implicit kernel $\tilde k_{\varepsilon,p}$, with
  derivative, oddness, sign-preservation, and growth bounds.
* `Papers.arxiv_1805_09408.nonlocalFlux`,
  `Papers.arxiv_1805_09408.semiImplicitNonlocalFlux`: the nonlocal diffusion operators
  $K_{\varepsilon,p}$ and $\tilde K_{\varepsilon,p}$, with product-integrability and $L^2$ bounds
  for $0 < p \le 2$.
* `Papers.arxiv_1805_09408.fidelityEnergy`,
  `Papers.arxiv_1805_09408.localPLaplacianEnergy`,
  `Papers.arxiv_1805_09408.nonlocalPLaplacianEnergy`,
  `Papers.arxiv_1805_09408.regNonlocalEnergy`,
  `Papers.arxiv_1805_09408.saliencyConcavePotential`,
  `Papers.arxiv_1805_09408.saliencyConcaveEnergy`,
  `Papers.arxiv_1805_09408.saliencyParamA`, `Papers.arxiv_1805_09408.saliencyParamB`:
  variational energy functionals and their Gâteaux first-variation formulas.

## Source correspondence (`arXiv:1805.09408v1`, `arxiv.tex`)

* Section 2.1 (Eq. (1)): `fidelityEnergy`, `localPLaplacianEnergy`.
* Section 2.2 (Eq. (3), $J_{\varepsilon,p}^{\mathrm{nl}}$): `nonlocalPLaplacianEnergy`, `phiReg`,
  `regNonlocalEnergy`.
* Section 2.3: `saliencyConcavePotential`, `saliencyConcaveEnergy`,
  `saliencyConcavePotential_min_on_unit`.
* Section 3 (Eqs. (5), (7), (8)): `diffKernel`, `nonlocalFlux`,
  `saliencyParamA`, `saliencyParamB`, `hasDerivAt_regNonlocalEnergy`,
  `hasDerivAt_fidelity_add_saliencyConcave`.
* Section 4.1 (Eq. (16)) & Section 4.2: `semiImplicitKernel`,
  `semiImplicitNonlocalFlux`, `gaussianSpatialKernel`.

## Formalization notes

* In Section 2.2 (`arxiv.tex:294`), the Fréchet differential $DJ_p^{\mathrm{nl}}(u)$ is printed
  without a leading minus sign; the actual $L^2$-gradient of $J_{\varepsilon,p}^{\mathrm{nl}}(u)$
  is $-K_{\varepsilon,p}(u)$ (`hasDerivAt_regNonlocalEnergy`), which matches the Euler–Lagrange
  equation Eq. (4) (`arxiv.tex:299`) and evolution PDE Eq. (6) (`arxiv.tex:439`).
-/

public section

noncomputable section

namespace Papers.arxiv_1805_09408

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### 1. Spatial Kernels -/

section SpatialKernels

/-- Translation kernel `(x, y) ↦ w (x - y)` induced by a spatial weight `w : E → ℝ`. -/
def radialTranslateKernel {E : Type*} [Sub E] (w : E → ℝ) (x y : E) : ℝ :=
  w (x - y)

/-- Definitional formula for `radialTranslateKernel`. -/
theorem radialTranslateKernel_def {E : Type*} [Sub E] (w : E → ℝ) :
    radialTranslateKernel w = fun x y ↦ w (x - y) := (rfl)

/-- Pointwise evaluation of `radialTranslateKernel`. -/
@[simp, grind =]
theorem radialTranslateKernel_apply {E : Type*} [Sub E] (w : E → ℝ) (x y : E) :
    radialTranslateKernel w x y = w (x - y) := (rfl)

/-- Any even nonnegative weight induces a symmetric nonnegative kernel in the sense of
`TauCeti.PDE.IsSymmetricNonnegKernel`. -/
theorem isSymmetricNonnegKernel_radialTranslateKernel {E : Type*} [AddCommGroup E]
    {w : E → ℝ} (h_nonneg : ∀ z, 0 ≤ w z) (h_even : ∀ z, w (-z) = w z) :
    TauCeti.PDE.IsSymmetricNonnegKernel (radialTranslateKernel w) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ h_nonneg (x - y)⟩
  simp only [radialTranslateKernel_apply]
  rw [← neg_sub y x, h_even]

/-- Any radial nonnegative weight `w z = φ ‖z‖` induces a symmetric nonnegative kernel. -/
theorem isSymmetricNonnegKernel_radialTranslateKernel_of_norm {E : Type*} [SeminormedAddCommGroup E]
    {w : E → ℝ} (h_nonneg : ∀ z, 0 ≤ w z) (h_rad : ∃ φ : ℝ → ℝ, ∀ z, w z = φ ‖z‖) :
    TauCeti.PDE.IsSymmetricNonnegKernel (radialTranslateKernel w) := by
  obtain ⟨φ, hφ⟩ := h_rad
  exact isSymmetricNonnegKernel_radialTranslateKernel h_nonneg fun z ↦ by
    rw [hφ, hφ, norm_neg]

/-- Spatial Gaussian kernel `w(x) = C⁻¹ exp(-‖x‖² / ρ²)` on a normed space. -/
def gaussianSpatialKernel {E : Type*} [SeminormedAddCommGroup E] (C ρ : ℝ) (x : E) : ℝ :=
  C⁻¹ * Real.exp (-(‖x‖ ^ 2) / ρ ^ 2)

/-- Definitional formula for `gaussianSpatialKernel`. -/
theorem gaussianSpatialKernel_def {E : Type*} [SeminormedAddCommGroup E] (C ρ : ℝ) :
    gaussianSpatialKernel (E := E) C ρ = fun x ↦ C⁻¹ * Real.exp (-(‖x‖ ^ 2) / ρ ^ 2) := (rfl)

/-- Pointwise evaluation of `gaussianSpatialKernel`. -/
@[simp, grind =]
theorem gaussianSpatialKernel_apply {E : Type*} [SeminormedAddCommGroup E] (C ρ : ℝ) (x : E) :
    gaussianSpatialKernel C ρ x = C⁻¹ * Real.exp (-(‖x‖ ^ 2) / ρ ^ 2) := (rfl)

/-- `gaussianSpatialKernel` is continuous. -/
theorem continuous_gaussianSpatialKernel {E : Type*} [SeminormedAddCommGroup E] (C ρ : ℝ) :
    Continuous (gaussianSpatialKernel (E := E) C ρ) := by
  unfold gaussianSpatialKernel
  fun_prop

/-- `gaussianSpatialKernel` is nonnegative for `0 ≤ C`. -/
theorem gaussianSpatialKernel_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {C : ℝ} (hC : 0 ≤ C) (ρ : ℝ) (x : E) :
    0 ≤ gaussianSpatialKernel C ρ x :=
  mul_nonneg (inv_nonneg.mpr hC) (Real.exp_pos _).le

/-- `gaussianSpatialKernel` is strictly positive at `0` when `0 < C`. -/
theorem gaussianSpatialKernel_zero_pos {E : Type*} [SeminormedAddCommGroup E]
    {C : ℝ} (hC : 0 < C) (ρ : ℝ) :
    0 < gaussianSpatialKernel C ρ (0 : E) := by
  simp [gaussianSpatialKernel_apply, hC]

/-- `gaussianSpatialKernel` is even. -/
theorem gaussianSpatialKernel_neg {E : Type*} [SeminormedAddCommGroup E] (C ρ : ℝ) (x : E) :
    gaussianSpatialKernel C ρ (-x) = gaussianSpatialKernel C ρ x := by
  simp [gaussianSpatialKernel_apply, norm_neg]

/-- `gaussianSpatialKernel` is bounded above by `C⁻¹` when `0 ≤ C`. -/
theorem gaussianSpatialKernel_le {E : Type*} [SeminormedAddCommGroup E]
    {C : ℝ} (hC : 0 ≤ C) (ρ : ℝ) (x : E) :
    gaussianSpatialKernel C ρ x ≤ C⁻¹ := by
  rw [gaussianSpatialKernel_apply]
  have hexp : Real.exp (-(‖x‖ ^ 2) / ρ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
  exact mul_le_of_le_one_right (inv_nonneg.mpr hC) hexp

/-- `gaussianSpatialKernel` induces a symmetric nonnegative kernel for `0 ≤ C`. -/
theorem isSymmetricNonnegKernel_gaussianSpatialKernel {E : Type*} [NormedAddCommGroup E]
    {C : ℝ} (hC : 0 ≤ C) (ρ : ℝ) :
    TauCeti.PDE.IsSymmetricNonnegKernel
      (radialTranslateKernel (gaussianSpatialKernel (E := E) C ρ)) :=
  isSymmetricNonnegKernel_radialTranslateKernel
    (gaussianSpatialKernel_nonneg hC ρ) (gaussianSpatialKernel_neg C ρ)

end SpatialKernels

/-! ### 2. Regularized Potential, Diffusion Kernel, and Semi-Implicit Kernel -/

section RegularizedKernels

/-- Regularized $p$-Laplacian potential
$\phi_{\varepsilon,p}(s) = \frac{2}{p}(s^2 + \varepsilon^2)^{p/2} - \frac{2}{p}\varepsilon^p$. -/
def phiReg (ε p s : ℝ) : ℝ :=
  (2 / p) * (s ^ 2 + ε ^ 2) ^ (p / 2) - (2 / p) * ε ^ p

/-- Definitional formula for `phiReg`. -/
theorem phiReg_def (ε p : ℝ) :
    phiReg ε p = fun s ↦ (2 / p) * (s ^ 2 + ε ^ 2) ^ (p / 2) - (2 / p) * ε ^ p := (rfl)

/-- Pointwise evaluation of `phiReg`. -/
@[simp, grind =]
theorem phiReg_apply (ε p s : ℝ) :
    phiReg ε p s = (2 / p) * (s ^ 2 + ε ^ 2) ^ (p / 2) - (2 / p) * ε ^ p := (rfl)

/-- Differential flux kernel $k_{\varepsilon,p}(s) = s(s^2 + \varepsilon^2)^{(p-2)/2}$. -/
def diffKernel (ε p s : ℝ) : ℝ :=
  s * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2)

/-- Definitional formula for `diffKernel`. -/
theorem diffKernel_def (ε p : ℝ) :
    diffKernel ε p = fun s ↦ s * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2) := (rfl)

/-- Pointwise evaluation of `diffKernel`. -/
@[simp, grind =]
theorem diffKernel_apply (ε p s : ℝ) :
    diffKernel ε p s = s * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2) := (rfl)

/-- Semi-implicit differential flux kernel
$\tilde k_{\varepsilon,p}(s, \sigma) = \sigma(s^2 + \varepsilon^2)^{(p-2)/2}$. -/
def semiImplicitKernel (ε p s σ : ℝ) : ℝ :=
  σ * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2)

/-- Definitional formula for `semiImplicitKernel`. -/
theorem semiImplicitKernel_def (ε p : ℝ) :
    semiImplicitKernel ε p = fun s σ ↦ σ * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2) := (rfl)

/-- Pointwise evaluation of `semiImplicitKernel`. -/
@[simp, grind =]
theorem semiImplicitKernel_apply (ε p s σ : ℝ) :
    semiImplicitKernel ε p s σ = σ * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2) := (rfl)

theorem phiReg_zero {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ) : phiReg ε p 0 = 0 := by
  rw [phiReg_apply, sq, zero_mul, zero_add, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε,
    show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring, sub_self]

theorem phiReg_neg (ε p s : ℝ) : phiReg ε p (-s) = phiReg ε p s := by
  simp [phiReg_apply]

theorem phiReg_nonneg {ε p : ℝ} (hε : 0 ≤ ε) (hp : 0 < p) (s : ℝ) : 0 ≤ phiReg ε p s := by
  rw [phiReg_apply, sub_nonneg]
  have h1 : ε ^ 2 ≤ s ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg s)
  have hpow : ε ^ p ≤ (s ^ 2 + ε ^ 2) ^ (p / 2) := by
    calc ε ^ p = (ε ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε,
            show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring]
      _ ≤ (s ^ 2 + ε ^ 2) ^ (p / 2) := Real.rpow_le_rpow (sq_nonneg ε) h1 (by positivity)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem diffKernel_zero (ε p : ℝ) : diffKernel ε p 0 = 0 := by
  simp [diffKernel_apply]

theorem diffKernel_neg (ε p s : ℝ) : diffKernel ε p (-s) = -diffKernel ε p s := by
  simp [diffKernel_apply, neg_mul]

theorem semiImplicitKernel_self (ε p s : ℝ) :
    semiImplicitKernel ε p s s = diffKernel ε p s := (rfl)

theorem semiImplicitKernel_neg_left (ε p s σ : ℝ) :
    semiImplicitKernel ε p (-s) σ = semiImplicitKernel ε p s σ := by
  simp [semiImplicitKernel_apply]

theorem semiImplicitKernel_neg_right (ε p s σ : ℝ) :
    semiImplicitKernel ε p s (-σ) = -semiImplicitKernel ε p s σ := by
  simp [semiImplicitKernel_apply, neg_mul]

/-- `k_{ε,p}(s)` has the same sign as `s`: `0 ≤ s * k_{ε,p}(s)`. -/
theorem mul_diffKernel_nonneg (ε p s : ℝ) : 0 ≤ s * diffKernel ε p s := by
  rw [diffKernel_apply, ← mul_assoc, ← sq]
  exact mul_nonneg (sq_nonneg s) (Real.rpow_nonneg (by positivity) _)

/-- Monotonicity sign property `(a - b) * k_{ε,p}(a - b) ≥ 0`. -/
theorem sub_mul_diffKernel_sub_nonneg (ε p a b : ℝ) :
    0 ≤ (a - b) * diffKernel ε p (a - b) :=
  mul_diffKernel_nonneg ε p (a - b)

/-- Sign preservation of `k_{ε,p}(u - v)` against any monotone transform `φ(u) - φ(v)`:
if `(a - b) * (c - d) ≤ 0`, then `k_{ε,p}(a - b) * (c - d) ≤ 0`. -/
theorem diffKernel_sub_mul_nonpos_of_mul_nonpos (ε p : ℝ) {a b c d : ℝ}
    (h : (a - b) * (c - d) ≤ 0) :
    diffKernel ε p (a - b) * (c - d) ≤ 0 := by
  rw [diffKernel_apply, mul_right_comm]
  exact mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg (by positivity) _)

/-- Sign preservation for the semi-implicit kernel `\tilde k_{ε,p}`:
if `(a - b) * (c - d) ≤ 0`, then `\tilde k_{ε,p}(s, a - b) * (c - d) ≤ 0`. -/
theorem semiImplicitKernel_sub_mul_nonpos_of_mul_nonpos (ε p s : ℝ) {a b c d : ℝ}
    (h : (a - b) * (c - d) ≤ 0) :
    semiImplicitKernel ε p s (a - b) * (c - d) ≤ 0 := by
  rw [semiImplicitKernel_apply, mul_right_comm]
  exact mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg (by positivity) _)

/-- Sign preservation for non-decreasing test transforms:
if `0 ≤ (a - b) * (c - d)`, then `0 ≤ \tilde k_{ε,p}(s, a - b) * (c - d)`. -/
theorem semiImplicitKernel_sub_mul_nonneg_of_mul_nonneg (ε p s : ℝ) {a b c d : ℝ}
    (h : 0 ≤ (a - b) * (c - d)) :
    0 ≤ semiImplicitKernel ε p s (a - b) * (c - d) := by
  rw [semiImplicitKernel_apply, mul_right_comm]
  exact mul_nonneg h (Real.rpow_nonneg (by positivity) _)

/-- Derivative of the regularized potential: `φ'_{ε,p}(s) = 2 * k_{ε,p}(s)` for `ε ≠ 0`, `p ≠ 0`. -/
theorem hasDerivAt_phiReg {ε : ℝ} (hε : ε ≠ 0) {p : ℝ} (hp : p ≠ 0) (s : ℝ) :
    HasDerivAt (phiReg ε p) (2 * diffKernel ε p s) s := by
  have hbase_pos : 0 < s ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_iff.mpr hε)
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * s) s :=
    ((hasDerivAt_pow 2 s).add_const (ε ^ 2)).congr_deriv (by norm_num)
  have hrpow : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
      (2 * s * (p / 2) * (s ^ 2 + ε ^ 2) ^ (p / 2 - 1)) s :=
    hinner.rpow_const (Or.inl hbase_pos.ne')
  have hsub : p / 2 - 1 = (p - 2) / 2 := by ring
  rw [hsub] at hrpow
  refine ((hrpow.const_mul (2 / p)).sub_const ((2 / p) * ε ^ p)).congr_deriv ?_
  rw [diffKernel_apply]
  field_simp [hp]

/-- For `p ≤ 2` and `ε > 0`, `|k_{ε,p}(s)| ≤ ε^{p - 2} |s|`. -/
theorem abs_diffKernel_le_of_le_two {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2) (s : ℝ) :
    |diffKernel ε p s| ≤ ε ^ (p - 2) * |s| := by
  rw [diffKernel_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg s)
  have hbase : ε ^ 2 ≤ s ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg s)
  calc (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2)
      ≤ (ε ^ 2) ^ ((p - 2) / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) hbase (by linarith)
    _ = ε ^ (p - 2) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
          show ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 by norm_num; ring]

/-- Weight bound for the semi-implicit kernel when `p ≤ 2` and `ε > 0`. -/
theorem abs_semiImplicitKernel_le_of_le_two {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2) (s σ : ℝ) :
    |semiImplicitKernel ε p s σ| ≤ ε ^ (p - 2) * |σ| := by
  rw [semiImplicitKernel_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg σ)
  have hbase : ε ^ 2 ≤ s ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg s)
  calc (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2)
      ≤ (ε ^ 2) ^ ((p - 2) / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) hbase (by linarith)
    _ = ε ^ (p - 2) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
          show ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 by norm_num; ring]

/-- For `p ≤ 1` and `ε > 0` (hyper-Laplacian and 1-Laplacian range), `k_{ε,p}` is uniformly
bounded: `|k_{ε,p}(s)| ≤ ε^{p - 1}`. -/
theorem abs_diffKernel_le_of_le_one {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 1) (s : ℝ) :
    |diffKernel ε p s| ≤ ε ^ (p - 1) := by
  rw [diffKernel_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hpos : 0 < s ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hε)
  have hs_le : |s| ≤ (s ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (abs_nonneg s), sq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hrpow : (s ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2) =
      (s ^ 2 + ε ^ 2) ^ ((p - 1) / 2) := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  calc |s| * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2)
      ≤ (s ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2) :=
        mul_le_mul_of_nonneg_right hs_le (Real.rpow_nonneg hpos.le _)
    _ = (s ^ 2 + ε ^ 2) ^ ((p - 1) / 2) := hrpow
    _ ≤ (ε ^ 2) ^ ((p - 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (le_add_of_nonneg_left (sq_nonneg s))
          (by linarith)
    _ = ε ^ (p - 1) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
          show ((2 : ℕ) : ℝ) * ((p - 1) / 2) = p - 1 by norm_num; ring]

/-- Growth bound for `phiReg` when `0 < ε`, `0 < p ≤ 2`: `phiReg ε p s ≤ ε^{p - 2} * s^2`. -/
theorem phiReg_le_of_le_two {ε p : ℝ} (hε : 0 < ε) (hp0 : 0 < p) (hp2 : p ≤ 2) (s : ℝ) :
    phiReg ε p s ≤ ε ^ (p - 2) * s ^ 2 := by
  let u : ℝ := s ^ 2 / ε ^ 2
  have hu : 0 ≤ u := by positivity
  have h1u : (1 + u) ^ (p / 2) - 1 ≤ (p / 2) * u := by
    have hderiv : ∀ x ∈ Set.Icc 0 u,
        HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (p / 2)) ((p / 2) * (1 + x) ^ (p / 2 - 1)) x := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      exact (((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (Or.inl hx1.ne')).congr_deriv
        (by ring)
    have hle := Convex.image_sub_le_mul_sub_of_deriv_le (C := p / 2) (convex_Icc 0 u)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x (interior_subset hx)).deriv]
        have hx1 : (1 : ℝ) ≤ 1 + x := by linarith [(interior_subset hx).1]
        have hpow1 : (1 + x) ^ (p / 2 - 1) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hx1 (by linarith)
        exact mul_le_of_le_one_right (by positivity) hpow1)
      0 (Set.left_mem_Icc.mpr hu) u (Set.right_mem_Icc.mpr hu) hu
    simpa only [add_zero, Real.one_rpow, sub_zero] using hle
  have hfac : 0 < (2 / p) * ε ^ p := by positivity
  have hmul := mul_le_mul_of_nonneg_left h1u hfac.le
  have hlhs : (2 / p) * ε ^ p * ((1 + u) ^ (p / 2) - 1) = phiReg ε p s := by
    have heq : ε ^ 2 * (1 + u) = s ^ 2 + ε ^ 2 := by
      dsimp [u]
      field_simp [hε.ne']
      ring
    have hrpow : ε ^ p * (1 + u) ^ (p / 2) = (s ^ 2 + ε ^ 2) ^ (p / 2) := by
      calc ε ^ p * (1 + u) ^ (p / 2)
          = (ε ^ 2) ^ (p / 2) * (1 + u) ^ (p / 2) := by
              rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
                show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring]
        _ = (ε ^ 2 * (1 + u)) ^ (p / 2) :=
              (Real.mul_rpow (sq_nonneg ε) (by linarith)).symm
        _ = (s ^ 2 + ε ^ 2) ^ (p / 2) := by rw [heq]
    rw [phiReg_apply]
    linear_combination (2 / p) * hrpow
  have hrhs : (2 / p) * ε ^ p * ((p / 2) * u) = ε ^ (p - 2) * s ^ 2 := by
    dsimp [u]
    have hpow : ε ^ p / ε ^ 2 = ε ^ (p - 2) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_sub hε]
      norm_num
    calc (2 / p) * ε ^ p * ((p / 2) * (s ^ 2 / ε ^ 2))
        = (ε ^ p / ε ^ 2) * s ^ 2 := by field_simp [hp0.ne', hε.ne']
      _ = ε ^ (p - 2) * s ^ 2 := by rw [hpow]
  rwa [hlhs, hrhs] at hmul

/-- Continuity of `diffKernel ε p` when `ε ≠ 0`. -/
theorem continuous_diffKernel {ε : ℝ} (hε : ε ≠ 0) (p : ℝ) : Continuous (diffKernel ε p) := by
  unfold diffKernel
  refine continuous_id.mul ((continuous_pow 2 |>.add continuous_const).rpow_const fun s ↦ ?_)
  left
  exact (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_iff.mpr hε)).ne'

/-- Continuity of `phiReg ε p` when `ε ≠ 0`. -/
theorem continuous_phiReg {ε : ℝ} (hε : ε ≠ 0) (p : ℝ) : Continuous (phiReg ε p) := by
  unfold phiReg
  refine (continuous_const.mul ((continuous_pow 2 |>.add continuous_const).rpow_const fun s ↦
    Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_iff.mpr hε)).ne')).sub continuous_const

/-- Continuity of `semiImplicitKernel ε p` when `ε ≠ 0`. -/
theorem continuous_semiImplicitKernel {ε : ℝ} (hε : ε ≠ 0) (p : ℝ) :
    Continuous (Function.uncurry (semiImplicitKernel ε p)) := by
  unfold semiImplicitKernel Function.uncurry
  refine continuous_snd.mul
    (((continuous_fst.pow 2).add continuous_const).rpow_const fun q ↦ ?_)
  left
  exact (add_pos_of_nonneg_of_pos (sq_nonneg q.1) (sq_pos_iff.mpr hε)).ne'

/-- Measurability of `diffKernel ε p`. -/
theorem measurable_diffKernel (ε p : ℝ) : Measurable (diffKernel ε p) := by
  unfold diffKernel
  exact measurable_id.mul (((measurable_id.pow_const 2).add_const _).pow_const _)

/-- Measurability of `phiReg ε p`. -/
theorem measurable_phiReg (ε p : ℝ) : Measurable (phiReg ε p) := by
  unfold phiReg
  exact (measurable_const.mul (((measurable_id.pow_const 2).add_const _).pow_const _)).sub_const _

/-- Measurability of `semiImplicitKernel ε p` as a function of `(s, σ)`. -/
theorem measurable_semiImplicitKernel (ε p : ℝ) :
    Measurable (Function.uncurry (semiImplicitKernel ε p)) := by
  unfold semiImplicitKernel Function.uncurry
  exact measurable_snd.mul (((measurable_fst.pow_const 2).add_const _).pow_const _)

end RegularizedKernels

/-! ### 3. Nonlocal Diffusion Operators and L² Bounds -/

section NonlocalFlux

variable {X : Type*} [MeasurableSpace X]

/-- Nonlocal regularized $p$-Laplacian diffusion operator
$K_{\varepsilon,p}(u)(x) = \int_X w(x, y) k_{\varepsilon,p}(u(y) - u(x))\,d\mu(y)$. -/
def nonlocalFlux (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  ∫ y, w x y * diffKernel ε p (u y - u x) ∂μ

/-- Definitional formula for `nonlocalFlux`. -/
theorem nonlocalFlux_def (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ) (u : X → ℝ) :
    nonlocalFlux μ w ε p u = fun x ↦ ∫ y, w x y * diffKernel ε p (u y - u x) ∂μ := (rfl)

/-- Pointwise evaluation of `nonlocalFlux`. -/
@[simp, grind =]
theorem nonlocalFlux_apply (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ) (u : X → ℝ) (x : X) :
    nonlocalFlux μ w ε p u x = ∫ y, w x y * diffKernel ε p (u y - u x) ∂μ := (rfl)

/-- Semi-implicit nonlocal regularized $p$-Laplacian diffusion operator
$\tilde K_{\varepsilon,p}(u, v)(x) = \int_X w(x, y)
\tilde k_{\varepsilon,p}(u(y)-u(x), v(y)-v(x))\,d\mu(y)$. -/
def semiImplicitNonlocalFlux (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ)
    (u v : X → ℝ) (x : X) : ℝ :=
  ∫ y, w x y * semiImplicitKernel ε p (u y - u x) (v y - v x) ∂μ

/-- Definitional formula for `semiImplicitNonlocalFlux`. -/
theorem semiImplicitNonlocalFlux_def (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ)
    (u v : X → ℝ) :
    semiImplicitNonlocalFlux μ w ε p u v =
      fun x ↦ ∫ y, w x y * semiImplicitKernel ε p (u y - u x) (v y - v x) ∂μ := (rfl)

/-- Pointwise evaluation of `semiImplicitNonlocalFlux`. -/
@[simp, grind =]
theorem semiImplicitNonlocalFlux_apply (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ)
    (u v : X → ℝ) (x : X) :
    semiImplicitNonlocalFlux μ w ε p u v x =
      ∫ y, w x y * semiImplicitKernel ε p (u y - u x) (v y - v x) ∂μ := (rfl)

@[simp]
theorem semiImplicitNonlocalFlux_self (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ) (u : X → ℝ) :
    semiImplicitNonlocalFlux μ w ε p u u = nonlocalFlux μ w ε p u := (rfl)

theorem nonlocalFlux_const (μ : Measure X) (w : X → X → ℝ) (ε p c : ℝ) (x : X) :
    nonlocalFlux μ w ε p (fun _ ↦ c) x = 0 := by
  simp [nonlocalFlux_apply]

theorem semiImplicitNonlocalFlux_const_right (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ)
    (u : X → ℝ) (c : ℝ) (x : X) :
    semiImplicitNonlocalFlux μ w ε p u (fun _ ↦ c) x = 0 := by
  simp [semiImplicitNonlocalFlux_apply, semiImplicitKernel_apply]

/-- A.e. congruence of `nonlocalFlux` under a.e.-equal inputs. -/
theorem nonlocalFlux_congr_ae {μ : Measure X} {w : X → X → ℝ} {ε p : ℝ} {u₁ u₂ : X → ℝ}
    (hu : u₁ =ᵐ[μ] u₂) :
    nonlocalFlux μ w ε p u₁ =ᵐ[μ] nonlocalFlux μ w ε p u₂ := by
  filter_upwards [hu] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hu] with y hy
  rw [hx, hy]

/-- A.e. congruence of `semiImplicitNonlocalFlux` under a.e.-equal inputs. -/
theorem semiImplicitNonlocalFlux_congr_ae {μ : Measure X} {w : X → X → ℝ} {ε p : ℝ}
    {u₁ u₂ v₁ v₂ : X → ℝ} (hu : u₁ =ᵐ[μ] u₂) (hv : v₁ =ᵐ[μ] v₂) :
    semiImplicitNonlocalFlux μ w ε p u₁ v₁ =ᵐ[μ] semiImplicitNonlocalFlux μ w ε p u₂ v₂ := by
  filter_upwards [hu, hv] with x hxu hxv
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with y hyu hyv
  rw [hxu, hyu, hxv, hyv]

/-- Product-integrability of `w(x, y) * \tilde k_{ε,p}(u(y) - u(x), v(y) - v(x)) * g(x)`
when `0 < ε`, `p ≤ 2`, `μ` is finite, `w` is bounded and measurable, and `v, g ∈ L²(μ)`. -/
theorem integrable_prod_semiImplicitKernel_mul {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2)
    {u v g : X → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z : X × X ↦
      w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * g z.1)
      (μ.prod μ) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hμ0 : μ.prod μ = 0 := Measure.eq_zero_of_isEmpty (μ.prod μ)
    rw [hμ0]
    exact integrable_zero_measure
  have hMw : 0 ≤ Mw := (abs_nonneg _).trans (hw_bdd x₀ x₀)
  have hu21 : AEStronglyMeasurable (fun z : X × X ↦ u z.2 - u z.1) (μ.prod μ) :=
    hu_meas.comp_snd.sub hu_meas.comp_fst
  have hv21 : MemLp (fun z : X × X ↦ v z.2 - v z.1) 2 (μ.prod μ) :=
    (hv.comp_snd μ).sub (hv.comp_fst μ)
  have hg1 : MemLp (fun z : X × X ↦ g z.1) 2 (μ.prod μ) := hg.comp_fst μ
  have hmeas_k : AEStronglyMeasurable
      (fun z : X × X ↦ semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1)) (μ.prod μ) :=
    (continuous_semiImplicitKernel hε.ne' p).comp_aestronglyMeasurable
      (hu21.prodMk hv21.aestronglyMeasurable)
  have hmeas : AEStronglyMeasurable (fun z : X × X ↦
      w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * g z.1) (μ.prod μ) :=
    (hw_meas.mul hmeas_k).mul hg1.aestronglyMeasurable
  have hdom_mem : Integrable (fun z : X × X ↦ (Mw * ε ^ (p - 2)) * (|v z.2 - v z.1| * |g z.1|))
      (μ.prod μ) :=
    (hv21.norm.integrable_mul hg1.norm).const_mul (Mw * ε ^ (p - 2))
  refine Integrable.mono' hdom_mem hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |w z.1 z.2| * |semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1)| * |g z.1|
      ≤ Mw * (ε ^ (p - 2) * |v z.2 - v z.1|) * |g z.1| := by
        gcongr
        · exact hw_bdd z.1 z.2
        · exact abs_semiImplicitKernel_le_of_le_two hε hp _ _
    _ = Mw * ε ^ (p - 2) * (|v z.2 - v z.1| * |g z.1|) := by ring

/-- Product-integrability of `w(x, y) * k_{ε,p}(u(y) - u(x)) * g(x)` when `0 < ε`, `p ≤ 2`,
`μ` is finite, `w` is bounded and measurable, and `u, g ∈ L²(μ)`. -/
theorem integrable_prod_diffKernel_mul {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2)
    {u g : X → ℝ} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z : X × X ↦ w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * g z.1)
      (μ.prod μ) :=
  integrable_prod_semiImplicitKernel_mul hw_meas hw_bdd hε hp hu.aestronglyMeasurable hu hg

/-- `semiImplicitNonlocalFlux μ w ε p u v` lies in `L²(μ)` whenever `0 < ε`, `p ≤ 2`,
`μ` is finite, `w` is bounded and measurable, `u` is a.e. strongly measurable, and `v ∈ L²(μ)`. -/
theorem memLp_semiImplicitNonlocalFlux {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2)
    {u v : X → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ) :
    MemLp (semiImplicitNonlocalFlux μ w ε p u v) 2 μ := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · rw [Measure.eq_zero_of_isEmpty μ, memLp_iff]
    simp
  have hMw : 0 ≤ Mw := (abs_nonneg _).trans (hw_bdd x₀ x₀)
  have h1 : MemLp (fun _ : X ↦ (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  have hint := integrable_prod_semiImplicitKernel_mul hw_meas hw_bdd hε hp hu_meas hv h1
  have hint' : Integrable
      (fun z : X × X ↦ w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1))
      (μ.prod μ) := by
    simpa only [mul_one] using hint
  have hint_x : Integrable (semiImplicitNonlocalFlux μ w ε p u v) μ := by
    simpa only [semiImplicitNonlocalFlux_def] using hint'.integral_prod_left
  have hmeas : AEStronglyMeasurable (semiImplicitNonlocalFlux μ w ε p u v) μ :=
    hint_x.aestronglyMeasurable
  let C₀ : ℝ := Mw * ε ^ (p - 2) * ∫ y, |v y| ∂μ
  let C₁ : ℝ := Mw * ε ^ (p - 2) * μ.real Set.univ
  have hv1 : Integrable (fun y ↦ |v y|) μ := (hv.integrable one_le_two).norm
  have hdom : MemLp (fun x ↦ C₀ + C₁ * |v x|) 2 μ :=
    (memLp_const C₀).add (hv.norm.const_mul C₁)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hbound_y : Integrable (fun y ↦ Mw * ε ^ (p - 2) * (|v y| + |v x|)) μ :=
    (hv1.add (integrable_const |v x|)).const_mul _
  rw [Real.norm_eq_abs, semiImplicitNonlocalFlux_apply]
  calc |∫ y, w x y * semiImplicitKernel ε p (u y - u x) (v y - v x) ∂μ|
      ≤ ∫ y, |w x y * semiImplicitKernel ε p (u y - u x) (v y - v x)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, Mw * ε ^ (p - 2) * (|v y| + |v x|) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          hbound_y (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [abs_mul]
        calc |w x y| * |semiImplicitKernel ε p (u y - u x) (v y - v x)|
            ≤ Mw * (ε ^ (p - 2) * |v y - v x|) :=
              mul_le_mul (hw_bdd x y) (abs_semiImplicitKernel_le_of_le_two hε hp _ _)
                (abs_nonneg _) hMw
          _ ≤ Mw * (ε ^ (p - 2) * (|v y| + |v x|)) := by
              gcongr
              exact abs_sub _ _
          _ = Mw * ε ^ (p - 2) * (|v y| + |v x|) := by ring
    _ = C₀ + C₁ * |v x| := by
        rw [integral_const_mul, integral_add hv1 (integrable_const |v x|), integral_const,
          smul_eq_mul]
        dsimp only [C₀, C₁]
        ring

/-- `nonlocalFlux μ w ε p u` lies in `L²(μ)` whenever `0 < ε`, `p ≤ 2`, `μ` is finite,
`w` is bounded and measurable, and `u ∈ L²(μ)`. -/
theorem memLp_nonlocalFlux {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2)
    {u : X → ℝ} (hu : MemLp u 2 μ) :
    MemLp (nonlocalFlux μ w ε p u) 2 μ :=
  memLp_semiImplicitNonlocalFlux hw_meas hw_bdd hε hp hu.aestronglyMeasurable hu

end NonlocalFlux

/-! ### 4. Variational Energies and First Variations -/

section Energies

variable {X : Type*} [MeasurableSpace X]

/-- $L^2$-fidelity energy $F(u) = \frac{1}{2} \int_X |u(x) - f(x)|^2\,d\mu(x)$. -/
def fidelityEnergy (μ : Measure X) (f u : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, (u x - f x) ^ 2 ∂μ

/-- Definitional formula for `fidelityEnergy`. -/
theorem fidelityEnergy_def (μ : Measure X) (f u : X → ℝ) :
    fidelityEnergy μ f u = (1 / 2 : ℝ) * ∫ x, (u x - f x) ^ 2 ∂μ := (rfl)

/-- Local $p$-Laplacian energy $J_p(u) = \frac{1}{p} \int_\Omega |\nabla u|^p$ on `TauCeti.W1p`. -/
def localPLaplacianEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : TopologicalSpace.Opens E) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : TauCeti.W1p μ Ω p) : ℝ :=
  (1 / p.toReal) * ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient u x‖ ^ p.toReal ∂μ

/-- Definitional formula for `localPLaplacianEnergy`. -/
theorem localPLaplacianEnergy_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : TopologicalSpace.Opens E) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : TauCeti.W1p μ Ω p) :
    localPLaplacianEnergy μ Ω u =
      (1 / p.toReal) * ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient u x‖ ^ p.toReal ∂μ := (rfl)

/-- Nonlocal $p$-Laplacian energy
$J_p^{\mathrm{nl}}(u) = \frac{1}{2p} \int_{X \times X} w(x, y) |u(y) - u(x)|^p\,d\mu^2$. -/
def nonlocalPLaplacianEnergy (μ : Measure X) (w : X → X → ℝ) (p : ℝ) (u : X → ℝ) : ℝ :=
  (1 / (2 * p)) * ∫ x, ∫ y, w x y * |u y - u x| ^ p ∂μ ∂μ

/-- Definitional formula for `nonlocalPLaplacianEnergy`. -/
theorem nonlocalPLaplacianEnergy_def (μ : Measure X) (w : X → X → ℝ) (p : ℝ) (u : X → ℝ) :
    nonlocalPLaplacianEnergy μ w p u =
      (1 / (2 * p)) * ∫ x, ∫ y, w x y * |u y - u x| ^ p ∂μ ∂μ := (rfl)

/-- Regularized nonlocal $p$-Laplacian energy
$J_{\varepsilon,p}^{\mathrm{nl}}(u) = \frac{1}{4} \int_{X \times X} w(x, y)
\phi_{\varepsilon,p}(u(y) - u(x))\,d(\mu \otimes \mu)$. -/
def regNonlocalEnergy (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ) (u : X → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ z : X × X, w z.1 z.2 * phiReg ε p (u z.2 - u z.1) ∂(μ.prod μ)

/-- Definitional formula for `regNonlocalEnergy`. -/
theorem regNonlocalEnergy_def (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ) (u : X → ℝ) :
    regNonlocalEnergy μ w ε p u =
      (1 / 4 : ℝ) * ∫ z : X × X, w z.1 z.2 * phiReg ε p (u z.2 - u z.1) ∂(μ.prod μ) := (rfl)

/-- Concave quadratic saliency potential $h(s) = -\frac{1}{2}(1 - \delta s)^2$. -/
def saliencyConcavePotential (δ s : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (1 - δ * s) ^ 2

/-- Definitional formula for `saliencyConcavePotential`. -/
theorem saliencyConcavePotential_def (δ : ℝ) :
    saliencyConcavePotential δ = fun s ↦ -(1 / 2 : ℝ) * (1 - δ * s) ^ 2 := (rfl)

/-- Pointwise evaluation of `saliencyConcavePotential`. -/
@[simp, grind =]
theorem saliencyConcavePotential_apply (δ s : ℝ) :
    saliencyConcavePotential δ s = -(1 / 2 : ℝ) * (1 - δ * s) ^ 2 := (rfl)

theorem saliencyConcavePotential_le_zero (δ s : ℝ) : saliencyConcavePotential δ s ≤ 0 := by
  rw [saliencyConcavePotential_apply]
  nlinarith [sq_nonneg (1 - δ * s)]

theorem saliencyConcavePotential_eq_zero_iff {δ : ℝ} (hδ : δ ≠ 0) (s : ℝ) :
    saliencyConcavePotential δ s = 0 ↔ s = δ⁻¹ := by
  rw [saliencyConcavePotential_apply]
  constructor
  · intro h
    have hsq : (1 - δ * s) ^ 2 = 0 := by linarith
    have hsub : 1 - δ * s = 0 := sq_eq_zero_iff.mp hsq
    field_simp [hδ]
    linarith
  · rintro rfl
    simp [mul_inv_cancel₀ hδ]

/-- On `[0, 1]`, the concave quadratic potential $h(s) = -\frac{1}{2}(1 - \delta s)^2$ attains its
minimum at the endpoints $\{0, 1\}$ (the binary saliency labels). -/
theorem saliencyConcavePotential_min_on_unit (δ : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    min (saliencyConcavePotential δ 0) (saliencyConcavePotential δ 1) ≤
      saliencyConcavePotential δ s := by
  simp only [saliencyConcavePotential_apply, mul_zero, mul_one, sub_zero]
  have hconv : (1 - δ * s) ^ 2 ≤ max ((1 : ℝ) ^ 2) ((1 - δ) ^ 2) := by
    have hlin : 1 - δ * s = (1 - s) * 1 + s * (1 - δ) := by ring
    rw [hlin]
    have h1 : |((1 - s) * 1 + s * (1 - δ))| ≤ (1 - s) * |1| + s * |1 - δ| :=
      (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0])
    have h2 : (1 - s) * |1| + s * |1 - δ| ≤ max |1| |1 - δ| := by
      have hm1 : |1| ≤ max |1| |1 - δ| := le_max_left _ _
      have hm2 : |1 - δ| ≤ max |1| |1 - δ| := le_max_right _ _
      nlinarith [sub_nonneg.mpr hs1, hs0]
    calc ((1 - s) * 1 + s * (1 - δ)) ^ 2
        = |((1 - s) * 1 + s * (1 - δ))| ^ 2 := (sq_abs _).symm
      _ ≤ (max |(1 : ℝ)| |1 - δ|) ^ 2 := by
          gcongr
          exact h1.trans h2
      _ = max ((1 : ℝ) ^ 2) ((1 - δ) ^ 2) := by
          rcases le_total |(1 : ℝ)| |1 - δ| with h | h
          · rw [max_eq_right h, sq_abs, max_eq_right (sq_le_sq.mpr h)]
          · rw [max_eq_left h, sq_abs, max_eq_left (sq_le_sq.mpr h)]
  rcases le_total ((1 : ℝ) ^ 2) ((1 - δ) ^ 2) with h | h
  · rw [max_eq_right h] at hconv
    exact min_le_of_right_le (by linarith)
  · rw [max_eq_left h] at hconv
    exact min_le_of_left_le (by linarith)

/-- Concave saliency energy $H(u) = \int_X -\frac{1}{2}(1 - \delta u(x))^2\,d\mu(x)$. -/
def saliencyConcaveEnergy (μ : Measure X) (δ : ℝ) (u : X → ℝ) : ℝ :=
  ∫ x, saliencyConcavePotential δ (u x) ∂μ

/-- Definitional formula for `saliencyConcaveEnergy`. -/
theorem saliencyConcaveEnergy_def (μ : Measure X) (δ : ℝ) (u : X → ℝ) :
    saliencyConcaveEnergy μ δ u = ∫ x, saliencyConcavePotential δ (u x) ∂μ := (rfl)

/-- Reaction coefficient $a = \frac{\delta^2}{\alpha} - \lambda$. -/
def saliencyParamA (α δ lam : ℝ) : ℝ :=
  δ ^ 2 / α - lam

/-- Definitional formula for `saliencyParamA`. -/
theorem saliencyParamA_def (α δ lam : ℝ) :
    saliencyParamA α δ lam = δ ^ 2 / α - lam := (rfl)

/-- Forcing function $b(x) = \frac{\delta}{\alpha} - \lambda f(x)$. -/
def saliencyParamB {Y : Type*} (α δ lam : ℝ) (f : Y → ℝ) (x : Y) : ℝ :=
  δ / α - lam * f x

omit [MeasurableSpace X] in
/-- Definitional formula for `saliencyParamB`. -/
theorem saliencyParamB_def (α δ lam : ℝ) (f : X → ℝ) :
    saliencyParamB α δ lam f = fun x ↦ δ / α - lam * f x := (rfl)

omit [MeasurableSpace X] in
/-- Pointwise evaluation of `saliencyParamB`. -/
@[simp, grind =]
theorem saliencyParamB_apply (α δ lam : ℝ) (f : X → ℝ) (x : X) :
    saliencyParamB α δ lam f x = δ / α - lam * f x := (rfl)

/-- Directional (Gâteaux) derivative of `regNonlocalEnergy` at `u` along `v`:
`d/dt|_{t=0} J_{ε,p}^{nl}(u + t v) = -∫ K_{ε,p}(u)(x) v(x) dμ(x)`. -/
theorem hasDerivAt_regNonlocalEnergy {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp0 : 0 < p) (hp2 : p ≤ 2)
    {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    HasDerivAt (fun t : ℝ ↦ regNonlocalEnergy μ w ε p (fun x ↦ u x + t * v x))
      (-(∫ x, nonlocalFlux μ w ε p u x * v x ∂μ)) 0 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hμ0 : μ = 0 := Measure.eq_zero_of_isEmpty μ
    have hfn : (fun t : ℝ ↦ regNonlocalEnergy μ w ε p (fun x ↦ u x + t * v x)) = fun _ ↦ 0 := by
      ext t
      simp [regNonlocalEnergy_def, hμ0]
    have hd0 : -(∫ x, nonlocalFlux μ w ε p u x * v x ∂μ) = 0 := by
      simp [hμ0]
    rw [hfn, hd0]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hMw : 0 ≤ Mw := (abs_nonneg _).trans (hw_bdd x₀ x₀)
  let μ2 := μ.prod μ
  let F : ℝ → X × X → ℝ := fun t z ↦
    w z.1 z.2 * phiReg ε p ((u z.2 + t * v z.2) - (u z.1 + t * v z.1))
  let F' : ℝ → X × X → ℝ := fun t z ↦
    w z.1 z.2 * (2 * diffKernel ε p ((u z.2 + t * v z.2) - (u z.1 + t * v z.1)) * (v z.2 - v z.1))
  let bound : X × X → ℝ := fun z ↦
    2 * Mw * ε ^ (p - 2) * ((|u z.2 - u z.1| + |v z.2 - v z.1|) * |v z.2 - v z.1|)
  have hu21 : MemLp (fun z : X × X ↦ u z.2 - u z.1) 2 μ2 := (hu.comp_snd μ).sub (hu.comp_fst μ)
  have hv21 : MemLp (fun z : X × X ↦ v z.2 - v z.1) 2 μ2 := (hv.comp_snd μ).sub (hv.comp_fst μ)
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ2 := fun t ↦ by
    have hdiff :
        AEStronglyMeasurable (fun z : X × X ↦ (u z.2 + t * v z.2) - (u z.1 + t * v z.1)) μ2 :=
      ((hu.aestronglyMeasurable.comp_snd).add (hv.aestronglyMeasurable.comp_snd.const_mul t)).sub
        ((hu.aestronglyMeasurable.comp_fst).add (hv.aestronglyMeasurable.comp_fst.const_mul t))
    exact hw_meas.mul ((continuous_phiReg hε.ne' p).comp_aestronglyMeasurable hdiff)
  have hF_int0 : Integrable (F 0) μ2 := by
    have hdom : Integrable (fun z : X × X ↦ Mw * ε ^ (p - 2) * (u z.2 - u z.1) ^ 2) μ2 :=
      hu21.integrable_sq.const_mul _
    refine Integrable.mono' hdom (hF_meas 0) (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [F]
    simp only [zero_mul, add_zero]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phiReg_nonneg hε.le hp0 _)]
    calc |w z.1 z.2| * phiReg ε p (u z.2 - u z.1)
        ≤ Mw * (ε ^ (p - 2) * (u z.2 - u z.1) ^ 2) :=
          mul_le_mul (hw_bdd z.1 z.2) (phiReg_le_of_le_two hε hp0 hp2 _)
            (phiReg_nonneg hε.le hp0 _) hMw
      _ = Mw * ε ^ (p - 2) * (u z.2 - u z.1) ^ 2 := by ring
  have hF'_meas : AEStronglyMeasurable (F' 0) μ2 := by
    have hdiff : AEStronglyMeasurable
        (fun z : X × X ↦ (u z.2 + 0 * v z.2) - (u z.1 + 0 * v z.1)) μ2 := by
      simpa using hu21.aestronglyMeasurable
    have hk : AEStronglyMeasurable
        (fun z : X × X ↦ 2 * diffKernel ε p ((u z.2 + 0 * v z.2) - (u z.1 + 0 * v z.1))) μ2 :=
      ((continuous_diffKernel hε.ne' p).comp_aestronglyMeasurable hdiff).const_mul 2
    exact hw_meas.mul (hk.mul hv21.aestronglyMeasurable)
  have hbound_int : Integrable bound μ2 := by
    have hsum : MemLp (fun z : X × X ↦ |u z.2 - u z.1| + |v z.2 - v z.1|) 2 μ2 :=
      hu21.norm.add hv21.norm
    exact (hsum.integrable_mul hv21.norm).const_mul _
  have hderiv_pt : ∀ z : X × X, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F s z) (F' t z) t := fun z t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (u z.2 + s * v z.2) - (u z.1 + s * v z.1))
        (v z.2 - v z.1) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ u z.2 + s * v z.2) (v z.2) t :=
        (((hasDerivAt_id' t).mul_const (v z.2)).const_add (u z.2)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ u z.1 + s * v z.1) (v z.1) t :=
        (((hasDerivAt_id' t).mul_const (v z.1)).const_add (u z.1)).congr_deriv (by ring)
      exact h1.sub h2
    have hcomp :=
      (hasDerivAt_phiReg hε.ne' hp0.ne' ((u z.2 + t * v z.2) - (u z.1 + t * v z.1))).comp t hlin
    exact (hcomp.const_mul (w z.1 z.2)).congr_deriv (by dsimp only [F'])
  have hbound_pt : ∀ z : X × X, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t z‖ ≤ bound z :=
      fun z t ht ↦ by
    have ht1 : |t| ≤ 1 := (mem_ball_zero_iff.mp ht).le
    rw [Real.norm_eq_abs]
    dsimp only [F', bound]
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have hker : |diffKernel ε p ((u z.2 + t * v z.2) - (u z.1 + t * v z.1))| ≤
        ε ^ (p - 2) * (|u z.2 - u z.1| + |v z.2 - v z.1|) := by
      refine (abs_diffKernel_le_of_le_two hε hp2 _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have heq : (u z.2 + t * v z.2) - (u z.1 + t * v z.1) =
          (u z.2 - u z.1) + t * (v z.2 - v z.1) := by ring
      rw [heq]
      calc |(u z.2 - u z.1) + t * (v z.2 - v z.1)|
          ≤ |u z.2 - u z.1| + |t * (v z.2 - v z.1)| := abs_add_le _ _
        _ = |u z.2 - u z.1| + |t| * |v z.2 - v z.1| := by rw [abs_mul]
        _ ≤ |u z.2 - u z.1| + 1 * |v z.2 - v z.1| := by gcongr
        _ = |u z.2 - u z.1| + |v z.2 - v z.1| := by ring
    calc |w z.1 z.2| *
          (2 * |diffKernel ε p ((u z.2 + t * v z.2) - (u z.1 + t * v z.1))| * |v z.2 - v z.1|)
        ≤ Mw * (2 * (ε ^ (p - 2) * (|u z.2 - u z.1| + |v z.2 - v z.1|)) * |v z.2 - v z.1|) := by
          gcongr; exact hw_bdd z.1 z.2
      _ = 2 * Mw * ε ^ (p - 2) * ((|u z.2 - u z.1| + |v z.2 - v z.1|) * |v z.2 - v z.1|) := by ring
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦ hF_meas t) hF_int0 hF'_meas
    (Filter.Eventually.of_forall hbound_pt) hbound_int (Filter.Eventually.of_forall hderiv_pt)
  have hscaled := hderiv_int.const_mul (1 / 4 : ℝ)
  refine hscaled.congr_deriv ?_
  let K0 : X × X → ℝ := fun z ↦ w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * v z.1
  have hint_prod : Integrable K0 μ2 :=
    integrable_prod_diffKernel_mul hw_meas hw_bdd hε hp2 hu hv
  have hswap_eq : (fun z : X × X ↦ w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * v z.2) =
      fun z : X × X ↦ -K0 z.swap := by
    ext ⟨x, y⟩
    simp only [K0, Prod.swap_prod_mk, hw_symm x y, show u y - u x = -(u x - u y) by ring,
      diffKernel_neg]
    ring
  have hint_prod2 : Integrable
      (fun z : X × X ↦ w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * v z.2) μ2 :=
    hswap_eq ▸ hint_prod.swap.neg
  have hI1 : ∫ z : X × X, K0 z ∂μ2 = ∫ x, nonlocalFlux μ w ε p u x * v x ∂μ := by
    rw [integral_prod K0 hint_prod]
    simp only [K0, nonlocalFlux_apply, ← integral_mul_const]
  have hI2 : ∫ z : X × X, w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * v z.2 ∂μ2 =
      -(∫ x, nonlocalFlux μ w ε p u x * v x ∂μ) := by
    rw [hswap_eq, integral_neg, integral_prod_swap, hI1]
  have hF0_eq : (fun z : X × X ↦ F' 0 z) =
      fun z : X × X ↦ 2 * ((w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * v z.2) - K0 z) := by
    ext z
    dsimp only [F', K0]
    simp only [zero_mul, add_zero]
    ring
  rw [hF0_eq, integral_const_mul, integral_sub hint_prod2 hint_prod, hI2, hI1]
  ring

/-- Directional derivative of `fidelityEnergy`:
`d/dt|_{t=0} F(u + t v) = ∫ (u - f) v dμ`. -/
theorem hasDerivAt_fidelityEnergy {μ : Measure X} {f u v : X → ℝ}
    (hfu : MemLp (fun x ↦ u x - f x) 2 μ) (hv : MemLp v 2 μ) :
    HasDerivAt (fun t : ℝ ↦ fidelityEnergy μ f (fun x ↦ u x + t * v x))
      (∫ x, (u x - f x) * v x ∂μ) 0 := by
  have heq : (fun t : ℝ ↦ fidelityEnergy μ f (fun x ↦ u x + t * v x)) =
      fun t : ℝ ↦ fidelityEnergy μ f u + t * (∫ x, (u x - f x) * v x ∂μ) +
        t ^ 2 * ((1 / 2 : ℝ) * ∫ x, v x ^ 2 ∂μ) := by
    ext t
    have h1 : Integrable (fun x ↦ (u x - f x) ^ 2) μ := hfu.integrable_sq
    have h2 : Integrable (fun x ↦ 2 * t * ((u x - f x) * v x)) μ :=
      (hfu.integrable_mul hv).const_mul _
    have h12 : Integrable (fun x ↦ (u x - f x) ^ 2 + 2 * t * ((u x - f x) * v x)) μ :=
      (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h3 : Integrable (fun x ↦ t ^ 2 * v x ^ 2) μ := hv.integrable_sq.const_mul _
    have hexp : (fun x ↦ (u x + t * v x - f x) ^ 2) =
        fun x ↦ ((u x - f x) ^ 2 + 2 * t * ((u x - f x) * v x)) + t ^ 2 * v x ^ 2 := by
      ext x; ring
    rw [fidelityEnergy_def, fidelityEnergy_def, hexp, integral_add h12 h3,
      integral_add h1 h2, integral_const_mul, integral_const_mul]
    ring
  rw [heq]
  have h0 : HasDerivAt (fun t : ℝ ↦ fidelityEnergy μ f u + t * (∫ x, (u x - f x) * v x ∂μ) +
      t ^ 2 * ((1 / 2 : ℝ) * ∫ x, v x ^ 2 ∂μ))
      (0 + 1 * (∫ x, (u x - f x) * v x ∂μ) +
        (↑2 * (0 : ℝ) ^ (2 - 1)) * ((1 / 2 : ℝ) * ∫ x, v x ^ 2 ∂μ)) 0 :=
    ((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
  simpa using h0

/-- Directional derivative of `saliencyConcaveEnergy`:
`d/dt|_{t=0} H(u + t v) = ∫ δ (1 - δ u) v dμ`. -/
theorem hasDerivAt_saliencyConcaveEnergy {μ : Measure X} [IsFiniteMeasure μ]
    (δ : ℝ) {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    HasDerivAt (fun t : ℝ ↦ saliencyConcaveEnergy μ δ (fun x ↦ u x + t * v x))
      (∫ x, (δ - δ ^ 2 * u x) * v x ∂μ) 0 := by
  have h1du : MemLp (fun x ↦ 1 - δ * u x) 2 μ := (memLp_const (1 : ℝ)).sub (hu.const_mul δ)
  have heq : (fun t : ℝ ↦ saliencyConcaveEnergy μ δ (fun x ↦ u x + t * v x)) =
      fun t : ℝ ↦ saliencyConcaveEnergy μ δ u + t * (∫ x, (δ - δ ^ 2 * u x) * v x ∂μ) +
        t ^ 2 * (-(1 / 2 : ℝ) * δ ^ 2 * ∫ x, v x ^ 2 ∂μ) := by
    ext t
    have h1 : Integrable (fun x ↦ -(1 / 2 : ℝ) * (1 - δ * u x) ^ 2) μ :=
      h1du.integrable_sq.const_mul _
    have h2 : Integrable (fun x ↦ t * ((δ - δ ^ 2 * u x) * v x)) μ :=
      (((memLp_const δ).sub (hu.const_mul (δ ^ 2))).integrable_mul hv).const_mul t
    have h12 : Integrable
        (fun x ↦ -(1 / 2 : ℝ) * (1 - δ * u x) ^ 2 + t * ((δ - δ ^ 2 * u x) * v x)) μ :=
      (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h3 : Integrable (fun x ↦ t ^ 2 * (-(1 / 2 : ℝ) * δ ^ 2 * v x ^ 2)) μ :=
      (hv.integrable_sq.const_mul _).const_mul _
    have hexp : (fun x ↦ saliencyConcavePotential δ (u x + t * v x)) =
        fun x ↦ (-(1 / 2 : ℝ) * (1 - δ * u x) ^ 2 + t * ((δ - δ ^ 2 * u x) * v x)) +
          t ^ 2 * (-(1 / 2 : ℝ) * δ ^ 2 * v x ^ 2) := by
      ext x
      rw [saliencyConcavePotential_apply]
      ring
    have hi2 : ∫ x, t * ((δ - δ ^ 2 * u x) * v x) ∂μ = t * ∫ x, (δ - δ ^ 2 * u x) * v x ∂μ :=
      integral_const_mul _ _
    have hi3 : ∫ x, t ^ 2 * (-(1 / 2 : ℝ) * δ ^ 2 * v x ^ 2) ∂μ =
        t ^ 2 * (-(1 / 2 : ℝ) * δ ^ 2 * ∫ x, v x ^ 2 ∂μ) := by
      rw [integral_const_mul, integral_const_mul]
    rw [saliencyConcaveEnergy_def, saliencyConcaveEnergy_def, hexp,
      integral_add h12 h3, integral_add h1 h2, hi2, hi3]
    simp only [saliencyConcavePotential_apply]
  rw [heq]
  have h0 : HasDerivAt (fun t : ℝ ↦ saliencyConcaveEnergy μ δ u +
      t * (∫ x, (δ - δ ^ 2 * u x) * v x ∂μ) +
      t ^ 2 * (-(1 / 2 : ℝ) * δ ^ 2 * ∫ x, v x ^ 2 ∂μ))
      (0 + 1 * (∫ x, (δ - δ ^ 2 * u x) * v x ∂μ) +
        (↑2 * (0 : ℝ) ^ (2 - 1)) * (-(1 / 2 : ℝ) * δ ^ 2 * ∫ x, v x ^ 2 ∂μ)) 0 :=
    ((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
  simpa using h0

/-- Exact Euler–Lagrange reaction-forcing identity:
the directional derivative of `λ F(u) + α⁻¹ H(u)` along `v` equals `-∫ (a u(x) - b(x)) v(x) dμ`,
where `a = δ² / α - λ` and `b(x) = δ / α - λ f(x)`. -/
theorem hasDerivAt_fidelity_add_saliencyConcave {μ : Measure X} [IsFiniteMeasure μ]
    {α : ℝ} (hα : α ≠ 0) (δ lam : ℝ) {f u v : X → ℝ}
    (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    HasDerivAt (fun t : ℝ ↦ lam * fidelityEnergy μ f (fun x ↦ u x + t * v x) +
        α⁻¹ * saliencyConcaveEnergy μ δ (fun x ↦ u x + t * v x))
      (-(∫ x, (saliencyParamA α δ lam * u x - saliencyParamB α δ lam f x) * v x ∂μ)) 0 := by
  have hF := (hasDerivAt_fidelityEnergy (hu.sub hf) hv).const_mul lam
  have hH := (hasDerivAt_saliencyConcaveEnergy δ hu hv).const_mul α⁻¹
  refine (hF.add hH).congr_deriv ?_
  have hint1 : Integrable (fun x ↦ (u x - f x) * v x) μ := (hu.sub hf).integrable_mul hv
  have hint2 : Integrable (fun x ↦ (δ - δ ^ 2 * u x) * v x) μ :=
    ((memLp_const δ).sub (hu.const_mul (δ ^ 2))).integrable_mul hv
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint1.const_mul lam)
    (hint2.const_mul α⁻¹), ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [saliencyParamA_def, saliencyParamB_apply]
  field_simp [hα]
  ring

end Energies

end Papers.arxiv_1805_09408

end
