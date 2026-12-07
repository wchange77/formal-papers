module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roua Rouatbi, Juan-Esteban Suarez Cardona,
   Ivo F. Sbalzarini, "The Push-Forward Transform for Continuous and Robust Comparison of
   Dynamic Shapes", arXiv:2608.02306 (v1), https://arxiv.org/abs/2608.02306. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_02306.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Finite-Dimensional Push-Forward Transform and Polynomial Surrogates

This module formalizes Section 3.3 of Rouatbi, Suarez Cardona, and Sbalzarini, *The Push-Forward
Transform for Continuous and Robust Comparison of Dynamic Shapes* (`arXiv:2608.02306v1`):
$\ell^\infty$-degree multivariate polynomial spaces $\Pi_n$, Fourier and spherical-harmonic
spectral spaces $\mathcal{T}_n$, Gauss–Legendre collocation grids $P_n \subset (-1, 1)^d$ with
exact Lagrange differentiation operators $\mathbb{D}_\nabla$ and $\mathbb{D}_\Delta$, polynomial
surrogates, finite-dimensional boundary deformation maps $\psi_\xi = \mathrm{Id} + \nu_\xi$ with
global minimizer existence, and finite-dimensional radial and harmonic extensions $\Psi_\xi$.

## Main declarations

* `Papers.arxiv_2608_02306.multiIndexBox`, `canonicalMonomial`, `polySpace`, `polySpaceOn`,
  `contDiff_of_mem_polySpace`: multi-index box $A_{n,d}$, polynomial space $\Pi_n$, restriction
  $\Pi_n(U)$, finite-dimensionality, and $C^\infty$ smoothness (`\label{def:pol}`, lines 336–340).
* `Papers.arxiv_2608_02306.fourierModeBox`, `trigMode2D`, `trigSpectralSpace2DAng`,
  `spectralMode2D`, `shModeBox`, `shMode3DAng`, `shSpectralSpace3DAng`, `spectralMode3D`,
  `fdSpectralSpace`, `fdSpectralSpaceOn`, `realBoundarySpectralVecSpace`: spectral spaces
  $\mathcal{T}_n^2$, $\mathcal{T}_n^3$, $\mathcal{T}_n(U)$, and $\mathcal{T}_n(\partial B_r)^d$
  (`main.tex:344-401`).
* `Papers.arxiv_2608_02306.CollocationGrid`, `legendreCollocationGrid`, `diffMatrix1D`,
  `polyDiffPartial`, `polyDiffGrad`, `polyDiffLaplacian`, `polyDiffGrad_eq_gradient`,
  `polyDiffLaplacian_eq_laplacian`, `discreteCollocationResidual`, `IsPolynomialSurrogate`:
  Gauss–Legendre collocation, exact differentiation matrices, and surrogates
  (`\label{rem:poly_surrogate}`, `main.tex:405-409`, `471`, `536`).
* `Papers.arxiv_2608_02306.fdBoundarySampleLoss`, `IsFDBoundaryDisplacement`,
  `fdBoundaryDeformationMap`, `exists_isFDBoundaryDisplacement`: finite-dimensional boundary
  deformation map and global minimizer existence (`main.tex:412-447`).
* `Papers.arxiv_2608_02306.fdRadialExtension`, `vecPolySpace`, `vecPolySpaceOn`,
  `fdHarmonicLaplacianLoss`, `fdHarmonicBoundaryLoss`, `fdHarmonicRegLoss`, `fdHarmonicTotalLoss`,
  `fdHarmonicAdmissibleSet`, `IsFDHarmonicExtension`: radial and harmonic extensions
  (`\label{def:FD_ext}`, `main.tex:451-473`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02306

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped Laplacian Matrix Polynomial

/-! ### Polynomial space of $\ell^\infty$-degree $n$ -/

/-- Multi-index box $A_{n,d} = \{\alpha \in \mathbb{N}^d : \|\alpha\|_\infty \le n\}$. -/
def multiIndexBox (n d : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (n + 1)
theorem multiIndexBox_def (n d : ℕ) :
    multiIndexBox n d = Fintype.piFinset fun _ ↦ Finset.range (n + 1) := by rfl

@[simp, grind =]
theorem mem_multiIndexBox_iff {n d : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexBox n d ↔ ∀ i : Fin d, α i ≤ n := by simp [multiIndexBox, Fintype.mem_piFinset]

/-- The $\ell^\infty$-degree-$n$ multi-index set $A_{n,d}$ has cardinality $(n + 1)^d$. -/
@[simp]
theorem card_multiIndexBox (n d : ℕ) : (multiIndexBox n d).card = (n + 1) ^ d := by
  simp [multiIndexBox, Fintype.card_piFinset]

/-- Canonical multivariate basis monomial $x^\alpha = \prod_{i=1}^d x_i^{\alpha_i}$. -/
def canonicalMonomial {d : ℕ} (α : Fin d → ℕ) (x : Euc d) : ℝ := ∏ i : Fin d, x i ^ α i
theorem canonicalMonomial_def {d : ℕ} (α : Fin d → ℕ) :
    canonicalMonomial α = fun x : Euc d ↦ ∏ i : Fin d, x i ^ α i := by rfl
@[simp, grind =]
theorem canonicalMonomial_apply {d : ℕ} (α : Fin d → ℕ) (x : Euc d) :
    canonicalMonomial α x = ∏ i : Fin d, x i ^ α i := by rfl

/-- Every canonical monomial $x^\alpha$ is $C^\infty$ on $\mathbb{R}^d$. -/
theorem contDiff_canonicalMonomial {d : ℕ} (α : Fin d → ℕ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (canonicalMonomial α) := by
  rw [canonicalMonomial_def]
  refine Finset.cons_induction (by simpa using contDiff_const) (fun i s _ ih ↦ ?_) Finset.univ
  simp_rw [Finset.prod_cons]
  exact (((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff).pow (α i)).mul ih

/-- Multivariate polynomial space $\Pi_n = \mathrm{span}\{x^\alpha\}_{\alpha \in A_{n,d}}$. -/
def polySpace (n d : ℕ) : Submodule ℝ (Euc d → ℝ) :=
  Submodule.span ℝ (canonicalMonomial '' (multiIndexBox n d : Set (Fin d → ℕ)))
theorem polySpace_def (n d : ℕ) : polySpace n d =
    Submodule.span ℝ (canonicalMonomial '' (multiIndexBox n d : Set (Fin d → ℕ))) := by rfl

/-- Every basis monomial $x^\alpha$ with $\alpha \in A_{n,d}$ belongs to $\Pi_n$. -/
theorem canonicalMonomial_mem_polySpace {n d : ℕ} {α : Fin d → ℕ} (hα : α ∈ multiIndexBox n d) :
    canonicalMonomial α ∈ polySpace n d := Submodule.subset_span ⟨α, hα, rfl⟩

/-- Constant scalar functions belong to $\Pi_n$ for every $n, d \in \mathbb{N}$. -/
theorem const_mem_polySpace {n d : ℕ} (c : ℝ) : (fun _ : Euc d ↦ c) ∈ polySpace n d := by
  have heq : (fun _ : Euc d ↦ c) = c • canonicalMonomial 0 := by ext x; simp
  rw [heq]; exact (polySpace n d).smul_mem c (canonicalMonomial_mem_polySpace (by simp))

/-- Coordinate projections $x \mapsto x_i$ belong to $\Pi_n$ whenever $n \ge 1$. -/
theorem coord_mem_polySpace {n d : ℕ} (hn : 1 ≤ n) (i : Fin d) :
    (fun x : Euc d ↦ x i) ∈ polySpace n d := by
  classical
  have hmem : Pi.single i 1 ∈ multiIndexBox n d := mem_multiIndexBox_iff.mpr fun j ↦ by
    rcases eq_or_ne j i with rfl | hij
    · simpa using hn
    · simp [Pi.single_eq_of_ne hij]
  have heq : (fun x : Euc d ↦ x i) = canonicalMonomial (Pi.single i 1) := by
    ext x; rw [canonicalMonomial_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [Finset.prod_eq_one fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]]
    simp
  exact heq ▸ canonicalMonomial_mem_polySpace hmem

/-- Every polynomial $Q \in \Pi_n$ is globally $C^\infty$ on $\mathbb{R}^d$. -/
theorem contDiff_of_mem_polySpace {n d : ℕ} {Q : Euc d → ℝ} (hQ : Q ∈ polySpace n d) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) Q :=
  Submodule.span_induction (by rintro _ ⟨α, _, rfl⟩; exact contDiff_canonicalMonomial α)
    contDiff_const (fun _ _ _ _ hf hg ↦ hf.add hg) (fun _ _ _ hf ↦ contDiff_const.smul hf) hQ

/-- Inclusion $\Pi_n(\Omega) \subseteq C^\infty(\Omega)$ on $\Omega = (-1, 1)^d$. -/
theorem contDiffOn_openHypercube_of_mem_polySpace {n d : ℕ} {Q : Euc d → ℝ}
    (hQ : Q ∈ polySpace n d) : ContDiffOn ℝ (⊤ : WithTop ℕ∞) Q (openHypercube d) :=
  (contDiff_of_mem_polySpace hQ).contDiffOn

/-- Finite-dimensionality of the polynomial space $\Pi_n$. -/
instance instFiniteDimensionalPolySpace (n d : ℕ) : FiniteDimensional ℝ (polySpace n d) :=
  FiniteDimensional.span_of_finite ℝ ((multiIndexBox n d).finite_toSet.image canonicalMonomial)

/-- Restriction $\Pi_n(U) = \{Q|_U : Q \in \Pi_n\}$ of $\Pi_n$ to $U \subseteq \mathbb{R}^d$. -/
def polySpaceOn (n d : ℕ) (U : Set (Euc d)) : Submodule ℝ (U → ℝ) :=
  (polySpace n d).map (LinearMap.funLeft ℝ ℝ (Subtype.val : U → Euc d))
theorem polySpaceOn_def (n d : ℕ) (U : Set (Euc d)) : polySpaceOn n d U =
    (polySpace n d).map (LinearMap.funLeft ℝ ℝ (Subtype.val : U → Euc d)) := by rfl
@[simp, grind =]
theorem mem_polySpaceOn_iff {n d : ℕ} {U : Set (Euc d)} {q : U → ℝ} :
    q ∈ polySpaceOn n d U ↔ ∃ Q ∈ polySpace n d, (fun x : U ↦ Q x.1) = q := by rfl

/-- Finite-dimensionality of the restricted polynomial space $\Pi_n(U)$. -/
instance instFiniteDimensionalPolySpaceOn (n d : ℕ) (U : Set (Euc d)) :
    FiniteDimensional ℝ (polySpaceOn n d U) :=
  Module.Finite.map (polySpace n d) (LinearMap.funLeft ℝ ℝ (Subtype.val : U → Euc d))

/-! ### Finite-dimensional spectral spaces $\mathcal{T}_n^2$, $\mathcal{T}_n^3$, $\mathcal{T}_n$ -/

/-- Two-dimensional Fourier mode index set $A_n = \{k \in \mathbb{Z} : |k| \le n\}$. -/
def fourierModeBox (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n
theorem fourierModeBox_def (n : ℕ) : fourierModeBox n = Finset.Icc (-(n : ℤ)) n := by rfl
@[simp, grind =]
theorem mem_fourierModeBox_iff {n : ℕ} {k : ℤ} : k ∈ fourierModeBox n ↔ |k| ≤ (n : ℤ) := by
  rw [fourierModeBox_def, Finset.mem_Icc, abs_le]

/-- Cardinality $|A_n| = 2n + 1$ of the 2D trigonometric mode box. -/
@[simp]
theorem card_fourierModeBox (n : ℕ) : (fourierModeBox n).card = 2 * n + 1 := by
  rw [fourierModeBox_def, Int.card_Icc]; omega

/-- Angular 2D Fourier basis mode $\theta \mapsto e^{i k \theta}$. -/
noncomputable def trigMode2D (k : ℤ) (θ : ℝ) : ℂ := Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
theorem trigMode2D_def (k : ℤ) (θ : ℝ) :
    trigMode2D k θ = Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by rfl
@[simp]
theorem trigMode2D_zero (θ : ℝ) : trigMode2D 0 θ = 1 := by simp [trigMode2D_def]

/-- Angular trigonometric polynomial space $\mathcal{T}_n^2 = \mathrm{span}\{e^{ik\theta}\}$. -/
noncomputable def trigSpectralSpace2DAng (n : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (trigMode2D '' (fourierModeBox n : Set ℤ))
theorem trigSpectralSpace2DAng_def (n : ℕ) :
    trigSpectralSpace2DAng n = Submodule.span ℂ (trigMode2D '' (fourierModeBox n : Set ℤ)) := by rfl
/-- Finite-dimensionality of the angular trigonometric space $\mathcal{T}_n^2$. -/
instance instFiniteDimensionalTrigSpectralSpace2DAng (n : ℕ) :
    FiniteDimensional ℂ (trigSpectralSpace2DAng n) :=
  FiniteDimensional.span_of_finite ℂ ((fourierModeBox n).finite_toSet.image trigMode2D)

/-- Ambient $\mathbb{R}^2$ Fourier mode $x \mapsto ((x_1 + i x_2) / \|x\|_2)^k$, agreeing without
branch-cut discontinuities with $e^{ik\theta}$ on every circle $r \partial B_1$ ($r > 0$). -/
noncomputable def spectralMode2D (k : ℤ) (x : Euc 2) : ℂ :=
  (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)) ^ k
theorem spectralMode2D_def (k : ℤ) (x : Euc 2) :
    spectralMode2D k x = (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)) ^ k := by rfl
@[simp]
theorem spectralMode2D_zero (x : Euc 2) : spectralMode2D 0 x = 1 := by simp [spectralMode2D_def]

/-- Along any ray $r \cdot (\cos\theta, \sin\theta)$ with $r > 0$, `spectralMode2D k` agrees
everywhere with the angular Fourier mode $e^{ik\theta}$. -/
theorem spectralMode2D_circleParam (k : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    spectralMode2D k (r • SphericalHarmonic.circleParam θ) = trigMode2D k θ := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnorm : ‖r • SphericalHarmonic.circleParam θ‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, SphericalHarmonic.norm_circleParam, mul_one]
  have hdir : (((r • SphericalHarmonic.circleParam θ) 0 : ℂ) +
      Complex.I * ((r • SphericalHarmonic.circleParam θ) 1 : ℂ)) /
      (‖r • SphericalHarmonic.circleParam θ‖ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hnorm]; simp only [PiLp.smul_apply, smul_eq_mul, SphericalHarmonic.circleParam_zero,
      SphericalHarmonic.circleParam_one, Complex.ofReal_mul]
    exact (by field_simp [hrC] : ((r : ℂ) * Real.cos θ + Complex.I * (r * Real.sin θ)) / r =
      Real.cos θ + Real.sin θ * Complex.I).trans
      (by simpa [Complex.ofReal_cos, Complex.ofReal_sin] using (Complex.exp_mul_I (θ : ℂ)).symm)
  rw [spectralMode2D_def, hdir, ← Complex.exp_int_mul, trigMode2D_def]; congr 1; ring

@[simp]
theorem spectralMode2D_circleParam_unit (k : ℤ) (θ : ℝ) :
    spectralMode2D k (SphericalHarmonic.circleParam θ) = trigMode2D k θ := by
  simpa using spectralMode2D_circleParam k zero_lt_one θ

private lemma star_spectralMode2D (k : ℤ) (x : Euc 2) :
    star (spectralMode2D k x) = spectralMode2D (-k) x := by
  set u : ℂ := ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)
  by_cases hx : x = 0
  · subst hx; rcases eq_or_ne k 0 with rfl | hk
    · simp [spectralMode2D_def]
    · simp [spectralMode2D_def, zero_zpow _ hk, zero_zpow _ (neg_ne_zero.mpr hk)]
  · have hnorm_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    have hsq : ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 : ℝ) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hmul_one : u * star u = 1 := by
      simp only [u, RCLike.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      field_simp [hnorm_ne]
      calc ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) * ((x 0 : ℂ) + -(Complex.I * (x 1 : ℂ)))
          = (((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = (‖x‖ : ℂ) ^ 2 := by exact_mod_cast hsq
    rw [spectralMode2D_def, spectralMode2D_def, RCLike.star_def, map_zpow₀]
    change (star u) ^ k = u ^ (-k)
    rw [(inv_eq_of_mul_eq_one_right hmul_one).symm, inv_zpow, zpow_neg]

/-- Three-dimensional spherical-harmonic index set
$\Lambda_n = \{(\ell, m) \in \mathbb{N} \times \mathbb{Z} : 0 \le \ell \le n,\; |m| \le \ell\}$. -/
def shModeBox (n : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.range (n + 1)).biUnion fun ℓ ↦
    (Finset.Icc (-(ℓ : ℤ)) ℓ).map ⟨Prod.mk ℓ, Prod.mk_right_injective ℓ⟩
theorem shModeBox_def (n : ℕ) : shModeBox n = (Finset.range (n + 1)).biUnion fun ℓ ↦
    (Finset.Icc (-(ℓ : ℤ)) ℓ).map ⟨Prod.mk ℓ, Prod.mk_right_injective ℓ⟩ := by rfl

@[simp, grind =]
theorem mem_shModeBox_iff {n : ℕ} {p : ℕ × ℤ} :
    p ∈ shModeBox n ↔ p.1 ≤ n ∧ -(p.1 : ℤ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℤ) := by
  rcases p with ⟨ℓ, m⟩
  simp only [shModeBox_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_Icc]
  refine ⟨?_, fun ⟨hℓ, hm1, hm2⟩ ↦ ⟨ℓ, Nat.lt_succ_of_le hℓ, m, ⟨hm1, hm2⟩, rfl⟩⟩
  rintro ⟨ℓ', hℓ', m', hm', heq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (ℓ', m') = (ℓ, m) from heq)
  exact ⟨Nat.lt_succ_iff.mp hℓ', hm'.1, hm'.2⟩

/-- Cardinality $|\Lambda_n| = (n + 1)^2$ of the spherical-harmonic index set up to degree $n$. -/
@[simp]
theorem card_shModeBox (n : ℕ) : (shModeBox n).card = (n + 1) ^ 2 := by
  rw [shModeBox_def, Finset.card_biUnion]
  · induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.card_map, Int.card_Icc]
      rw [show (((k + 1 : ℕ) : ℤ) + 1 - -((k + 1 : ℕ) : ℤ)).toNat = 2 * (k + 1) + 1 by omega]; ring
  · intro ℓ₁ _ ℓ₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases Finset.mem_map.mp hp₁ with ⟨m₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨m₂, _, heq⟩
    exact hne (Prod.mk.inj (show (ℓ₂, m₂) = (ℓ₁, m₁) from heq)).1.symm

/-- Angular spherical harmonic mode $(\theta, \varphi) \mapsto Y_\ell^m(\theta, \varphi)$. -/
noncomputable def shMode3DAng (p : ℕ × ℤ) (q : ℝ × ℝ) : ℂ :=
  SphericalHarmonic.sphericalHarmonic p.1 p.2 q.2 q.1
theorem shMode3DAng_def (p : ℕ × ℤ) (q : ℝ × ℝ) :
    shMode3DAng p q = SphericalHarmonic.sphericalHarmonic p.1 p.2 q.2 q.1 := by rfl

/-- Angular spherical harmonic space $\mathcal{T}_n^3 = \mathrm{span}\{Y_\ell^m\}$. -/
noncomputable def shSpectralSpace3DAng (n : ℕ) : Submodule ℂ (ℝ × ℝ → ℂ) :=
  Submodule.span ℂ (shMode3DAng '' (shModeBox n : Set (ℕ × ℤ)))
theorem shSpectralSpace3DAng_def (n : ℕ) :
    shSpectralSpace3DAng n = Submodule.span ℂ (shMode3DAng '' (shModeBox n : Set (ℕ × ℤ))) := by rfl
/-- Finite-dimensionality of the angular spherical-harmonic space $\mathcal{T}_n^3$. -/
instance instFiniteDimensionalShSpectralSpace3DAng (n : ℕ) :
    FiniteDimensional ℂ (shSpectralSpace3DAng n) :=
  FiniteDimensional.span_of_finite ℂ ((shModeBox n).finite_toSet.image shMode3DAng)

/-- Ambient $\mathbb{R}^3$ spherical-harmonic mode lifted radially from $\mathbb{S}^2$. -/
noncomputable def spectralMode3D (p : ℕ × ℤ) (x : Euc 3) : ℂ :=
  if hx : x = 0 then
    if p.1 = 0 then
      SphericalHarmonic.sphereHarmonic3D 0 p.2 (SphericalHarmonic.colatSpherePoint 0 0)
    else 0
  else SphericalHarmonic.sphereHarmonic3D p.1 p.2
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
theorem spectralMode3D_def (p : ℕ × ℤ) (x : Euc 3) : spectralMode3D p x =
    if hx : x = 0 then
      if p.1 = 0 then
        SphericalHarmonic.sphereHarmonic3D 0 p.2 (SphericalHarmonic.colatSpherePoint 0 0)
      else 0
    else SphericalHarmonic.sphereHarmonic3D p.1 p.2
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by rfl

/-- On 3D spherical coordinates `polarPoint3D r θ φ` ($r > 0$, $\theta \in [0, \pi]$),
`spectralMode3D` coincides with `shMode3DAng`. -/
theorem spectralMode3D_polarPoint3D (p : ℕ × ℤ) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (φ : ℝ) :
    spectralMode3D p (SphericalHarmonic.polarPoint3D r θ φ) = shMode3DAng p (θ, φ) := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint]
  set u : Euc 3 := (SphericalHarmonic.colatSpherePoint θ φ : Euc 3)
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (SphericalHarmonic.colatSpherePoint θ φ).2
  have hx_ne : r • u ≠ 0 := smul_ne_zero hr.ne' fun h0 ↦ by simp [h0] at hu
  simp only [spectralMode3D_def, hx_ne, ↓reduceDIte]
  have hunit : (⟨‖r • u‖⁻¹ • (r • u), mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx_ne)⟩ :
      Metric.sphere (0 : Euc 3) 1) = SphericalHarmonic.colatSpherePoint θ φ :=
    Subtype.ext <| by
      change ‖r • u‖⁻¹ • (r • u) = u
      rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one, inv_smul_smul₀ hr.ne']
  rw [hunit, SphericalHarmonic.sphereHarmonic3D_colatSpherePoint p.1 p.2 hθ φ, shMode3DAng_def]

private lemma star_spectralMode3D (p : ℕ × ℤ) (x : Euc 3) :
    star (spectralMode3D p x) = (-1 : ℂ) ^ p.2 * spectralMode3D (p.1, -p.2) x := by
  rcases p with ⟨ℓ, m⟩; by_cases hx : x = 0
  · subst hx; by_cases hℓ : ℓ = 0 <;> simp [spectralMode3D_def, hℓ,
      SphericalHarmonic.star_sphereHarmonic3D]
  · simp [spectralMode3D_def, hx, SphericalHarmonic.star_sphereHarmonic3D]

/-- Unified ambient finite-dimensional spectral space $\mathcal{T}_n$ on $\mathbb{R}^d$. -/
noncomputable def fdSpectralSpace : (d : ℕ) → (n : ℕ) → Submodule ℂ (Euc d → ℂ)
  | 2, n => Submodule.span ℂ (spectralMode2D '' (fourierModeBox n : Set ℤ))
  | 3, n => Submodule.span ℂ (spectralMode3D '' (shModeBox n : Set (ℕ × ℤ)))
  | d, _ => Submodule.span ℂ (∅ : Set (Euc d → ℂ))
@[simp]
theorem fdSpectralSpace_two (n : ℕ) :
    fdSpectralSpace 2 n = Submodule.span ℂ (spectralMode2D '' (fourierModeBox n : Set ℤ)) := by rfl
@[simp]
theorem fdSpectralSpace_three (n : ℕ) :
    fdSpectralSpace 3 n = Submodule.span ℂ (spectralMode3D '' (shModeBox n : Set (ℕ × ℤ))) := by rfl

/-- Finite-dimensionality of $\mathcal{T}_n$ over $\mathbb{C}$. -/
instance instFiniteDimensionalFdSpectralSpace (d n : ℕ) :
    FiniteDimensional ℂ (fdSpectralSpace d n) := by
  match d with
  | 2 => exact FiniteDimensional.span_of_finite ℂ ((fourierModeBox n).finite_toSet.image _)
  | 3 => exact FiniteDimensional.span_of_finite ℂ ((shModeBox n).finite_toSet.image _)
  | 0 | 1 | _ + 4 => exact FiniteDimensional.span_of_finite ℂ Set.finite_empty

/-- Restriction $\mathcal{T}_n(U) = \{f|_U : f \in \mathcal{T}_n\}$ to $U$. -/
noncomputable def fdSpectralSpaceOn (d n : ℕ) (U : Set (Euc d)) : Submodule ℂ (U → ℂ) :=
  (fdSpectralSpace d n).map (LinearMap.funLeft ℂ ℂ (Subtype.val : U → Euc d))
theorem fdSpectralSpaceOn_def (d n : ℕ) (U : Set (Euc d)) : fdSpectralSpaceOn d n U =
    (fdSpectralSpace d n).map (LinearMap.funLeft ℂ ℂ (Subtype.val : U → Euc d)) := by rfl
@[simp, grind =]
theorem mem_fdSpectralSpaceOn_iff {d n : ℕ} {U : Set (Euc d)} {g : U → ℂ} :
    g ∈ fdSpectralSpaceOn d n U ↔ ∃ f ∈ fdSpectralSpace d n, (fun x : U ↦ f x.1) = g := by rfl
/-- Finite-dimensionality of the restricted spectral space $\mathcal{T}_n(U)$. -/
instance instFiniteDimensionalFdSpectralSpaceOn (d n : ℕ) (U : Set (Euc d)) :
    FiniteDimensional ℂ (fdSpectralSpaceOn d n U) :=
  Module.Finite.map (fdSpectralSpace d n) (LinearMap.funLeft ℂ ℂ (Subtype.val : U → Euc d))

/-- Restriction $\mathcal{T}_n^2(U)$ of the 2D Fourier space to $U \subseteq \mathbb{R}^2$. -/
noncomputable def trigSpectralSpace2DOn (n : ℕ) (U : Set (Euc 2)) : Submodule ℂ (U → ℂ) :=
  fdSpectralSpaceOn 2 n U
theorem trigSpectralSpace2DOn_def (n : ℕ) (U : Set (Euc 2)) :
    trigSpectralSpace2DOn n U = fdSpectralSpaceOn 2 n U := by rfl

/-- Restriction $\mathcal{T}_n^3(U)$ of the 3D spherical-harmonic space to $U$. -/
noncomputable def shSpectralSpace3DOn (n : ℕ) (U : Set (Euc 3)) : Submodule ℂ (U → ℂ) :=
  fdSpectralSpaceOn 3 n U
theorem shSpectralSpace3DOn_def (n : ℕ) (U : Set (Euc 3)) :
    shSpectralSpace3DOn n U = fdSpectralSpaceOn 3 n U := by rfl

private lemma star_mem_span_of_generators {d : ℕ} {S : Set (Euc d → ℂ)}
    (hgen : ∀ g ∈ S, (fun x ↦ star (g x)) ∈ Submodule.span ℂ S) {f : Euc d → ℂ}
    (hf : f ∈ Submodule.span ℂ S) : (fun x ↦ star (f x)) ∈ Submodule.span ℂ S := by
  refine Submodule.span_induction hgen ?_ (fun g₁ g₂ _ _ h₁ h₂ ↦ ?_) (fun c g _ hg ↦ ?_) hf
  · exact (show (fun x : Euc d ↦ star ((0 : Euc d → ℂ) x)) = 0 by ext; simp).symm ▸
      (Submodule.span ℂ S).zero_mem
  · exact (show (fun x ↦ star ((g₁ + g₂) x)) =
      (fun x ↦ star (g₁ x)) + fun x ↦ star (g₂ x) by ext; simp).symm ▸
      (Submodule.span ℂ S).add_mem h₁ h₂
  · exact (show (fun x ↦ star ((c • g) x)) = star c • fun x ↦ star (g x) by ext; simp).symm ▸
      (Submodule.span ℂ S).smul_mem (star c) hg

private lemma star_mem_fdSpectralSpace {d n : ℕ} {f : Euc d → ℂ} (hf : f ∈ fdSpectralSpace d n) :
    (fun x ↦ star (f x)) ∈ fdSpectralSpace d n := by
  match d with
  | 2 =>
    refine star_mem_span_of_generators ?_ hf; rintro _ ⟨k, hk, rfl⟩
    rw [funext (star_spectralMode2D k)]
    exact Submodule.subset_span ⟨-k, by simpa using mem_fourierModeBox_iff.mp hk, rfl⟩
  | 3 =>
    refine star_mem_span_of_generators ?_ hf; rintro _ ⟨p, hp, rfl⟩
    rcases mem_shModeBox_iff.mp hp with ⟨hℓ, hm1, hm2⟩
    rw [show (fun x : Euc 3 ↦ star (spectralMode3D p x)) =
      ((-1 : ℂ) ^ p.2) • spectralMode3D (p.1, -p.2) from funext (star_spectralMode3D p)]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(p.1, -p.2), mem_shModeBox_iff.mpr ⟨hℓ, by omega, by omega⟩, rfl⟩)
  | 0 | 1 | _ + 4 => exact star_mem_span_of_generators (fun _ hg ↦ False.elim hg) hf

private lemma re_ofReal_mem_fdSpectralSpace {d n : ℕ} {f : Euc d → ℂ}
    (hf : f ∈ fdSpectralSpace d n) : (fun x ↦ ((f x).re : ℂ)) ∈ fdSpectralSpace d n := by
  have heq : (fun x ↦ ((f x).re : ℂ)) = ((2 : ℂ)⁻¹) • (f + fun x ↦ star (f x)) := by
    ext x; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RCLike.star_def, Complex.add_conj]
    push_cast; ring
  exact heq ▸ (fdSpectralSpace d n).smul_mem _
    ((fdSpectralSpace d n).add_mem hf (star_mem_fdSpectralSpace hf))

/-- Real-valued vector spectral space $\mathcal{T}_n^d$ of maps $\nu : \mathbb{R}^d \to
\mathbb{R}^d$ whose complexified coordinate components belong to $\mathcal{T}_n$. -/
noncomputable def realBoundarySpectralVecSpace (d n : ℕ) : Submodule ℝ (Euc d → Euc d) where
  carrier := {ν | ∀ i : Fin d, (fun x ↦ (ν x i : ℂ)) ∈ fdSpectralSpace d n}
  add_mem' {ν₁ ν₂} h₁ h₂ i :=
    (show (fun x ↦ ((ν₁ + ν₂) x i : ℂ)) = (fun x ↦ (ν₁ x i : ℂ)) + fun x ↦ (ν₂ x i : ℂ) by
      ext; simp).symm ▸ (fdSpectralSpace d n).add_mem (h₁ i) (h₂ i)
  zero_mem' i :=
    (show (fun x ↦ ((0 : Euc d → Euc d) x i : ℂ)) = 0 by ext; simp).symm ▸
      (fdSpectralSpace d n).zero_mem
  smul_mem' c {ν} h i :=
    (show (fun x ↦ ((c • ν) x i : ℂ)) = (c : ℂ) • fun x ↦ (ν x i : ℂ) by ext; simp).symm ▸
      (fdSpectralSpace d n).smul_mem (c : ℂ) (h i)

theorem realBoundarySpectralVecSpace_def (d n : ℕ) :
    (realBoundarySpectralVecSpace d n : Set (Euc d → Euc d)) =
      {ν | ∀ i : Fin d, (fun x ↦ (ν x i : ℂ)) ∈ fdSpectralSpace d n} := by rfl
@[simp, grind =]
theorem mem_realBoundarySpectralVecSpace_iff {d n : ℕ} {ν : Euc d → Euc d} :
    ν ∈ realBoundarySpectralVecSpace d n ↔
      ∀ i : Fin d, (fun x ↦ (ν x i : ℂ)) ∈ fdSpectralSpace d n := by rfl

/-- Finite-dimensionality of `realBoundarySpectralVecSpace d n` over $\mathbb{R}$. -/
instance instFiniteDimensionalRealBoundarySpectralVecSpace (d n : ℕ) :
    FiniteDimensional ℝ (realBoundarySpectralVecSpace d n) := by
  let W := (fdSpectralSpace d n).restrictScalars ℝ
  have : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ (fdSpectralSpace d n)
  let embed : realBoundarySpectralVecSpace d n →ₗ[ℝ] (Fin d → W) :=
    { toFun := fun ν i ↦ ⟨fun x ↦ (ν.1 x i : ℂ), ν.2 i⟩
      map_add' := fun _ _ ↦ by ext i x; simp
      map_smul' := fun _ _ ↦ by ext i x; simp }
  exact FiniteDimensional.of_injective embed fun _ _ h ↦ by
    ext x i; exact Complex.ofReal_injective (congrFun (congrArg Subtype.val (congrFun h i)) x)

/-- Real vector maps on $\partial B_r$ whose complexified components lie in
$\mathcal{T}_n(\partial B_r)$ coincide with restrictions of `realBoundarySpectralVecSpace`. -/
theorem mem_image_realBoundarySpectralVecSpace_refSphere_iff {d n : ℕ} {w : refSphere d → Euc d} :
    (∃ ν ∈ realBoundarySpectralVecSpace d n, (fun u : refSphere d ↦ ν u.1) = w) ↔
      ∀ i : Fin d, (fun u : refSphere d ↦ (w u i : ℂ)) ∈ fdSpectralSpaceOn d n (refSphere d) := by
  refine ⟨fun ⟨ν, hν, h⟩ i ↦ h ▸ ⟨fun x ↦ (ν x i : ℂ), hν i, rfl⟩, fun hw ↦ ?_⟩
  choose f hf_mem hf_eq using hw
  refine ⟨fun x ↦ WithLp.toLp 2 fun i ↦ (f i x).re,
    fun i ↦ by simpa using re_ofReal_mem_fdSpectralSpace (hf_mem i), ?_⟩
  ext u i; simpa using congrArg Complex.re (congrFun (hf_eq i) u)

/-! ### Collocation grids, Gauss–Legendre cubature, and differentiation matrices -/

/-- A tensor-product collocation grid $P_n \subset (-1, 1)^d$ of order $n$ equipped with strictly
positive 1D quadrature weights. -/
structure CollocationGrid (n d : ℕ) where
  /-- One-dimensional collocation nodes in $(-1, 1)$. -/
  nodes1D : Fin (n + 1) → ℝ
  /-- Pairwise distinctness of the one-dimensional collocation nodes. -/
  injective_nodes1D : Function.Injective nodes1D
  /-- Every one-dimensional collocation node lies strictly in $(-1, 1)$. -/
  nodes1D_mem_Ioo : ∀ j : Fin (n + 1), nodes1D j ∈ Set.Ioo (-1 : ℝ) 1
  /-- One-dimensional quadrature weights associated with `nodes1D`. -/
  weights1D : Fin (n + 1) → ℝ
  /-- Strict positivity of every one-dimensional quadrature weight. -/
  weights1D_pos : ∀ j : Fin (n + 1), 0 < weights1D j

/-- Tensor-product collocation point $P_\alpha = (\xi_{\alpha_1}, \dots, \xi_{\alpha_d})$. -/
noncomputable def CollocationGrid.gridPt {n d : ℕ} (g : CollocationGrid n d)
    (α : Fin d → Fin (n + 1)) : Euc d := WithLp.toLp 2 fun i ↦ g.nodes1D (α i)
theorem CollocationGrid.gridPt_def {n d : ℕ} (g : CollocationGrid n d) (α : Fin d → Fin (n + 1)) :
    g.gridPt α = WithLp.toLp 2 fun i ↦ g.nodes1D (α i) := by rfl
@[simp, grind =]
theorem CollocationGrid.gridPt_apply {n d : ℕ} (g : CollocationGrid n d)
    (α : Fin d → Fin (n + 1)) (i : Fin d) : g.gridPt α i = g.nodes1D (α i) := by rfl

/-- Distinct tensor-product multi-indices map to distinct collocation points in $(-1, 1)^d$. -/
theorem CollocationGrid.injective_gridPt {n d : ℕ} (g : CollocationGrid n d) :
    Function.Injective g.gridPt := fun _ _ h ↦
  funext fun i ↦ g.injective_nodes1D (by simpa using congrArg (fun x : Euc d ↦ x i) h)

/-- Every collocation point $P_\alpha$ belongs to the open hypercube $\Omega = (-1, 1)^d$. -/
theorem CollocationGrid.gridPt_mem_openHypercube {n d : ℕ} (g : CollocationGrid n d)
    (α : Fin d → Fin (n + 1)) : g.gridPt α ∈ openHypercube d :=
  mem_openHypercube_iff.mpr fun i ↦ by simpa using g.nodes1D_mem_Ioo (α i)

/-- Tensor-product cubature weight $\omega_\alpha = \prod_{i=1}^d w_{\alpha_i}$. -/
def CollocationGrid.gridWeight {n d : ℕ} (g : CollocationGrid n d) (α : Fin d → Fin (n + 1)) : ℝ :=
  ∏ i : Fin d, g.weights1D (α i)
theorem CollocationGrid.gridWeight_def {n d : ℕ} (g : CollocationGrid n d)
    (α : Fin d → Fin (n + 1)) : g.gridWeight α = ∏ i : Fin d, g.weights1D (α i) := by rfl

/-- Every tensor-product cubature weight $\omega_\alpha$ is strictly positive. -/
theorem CollocationGrid.gridWeight_pos {n d : ℕ} (g : CollocationGrid n d)
    (α : Fin d → Fin (n + 1)) : 0 < g.gridWeight α :=
  Finset.prod_pos fun i _ ↦ g.weights1D_pos (α i)

/-- Canonical $(n + 1)^d$-point Gauss–Legendre collocation grid on $(-1, 1)^d$, obtained by
affinely mapping the $(n + 1)$-point Gauss–Legendre nodes and weights from $(0, 1)$ to $(-1, 1)$. -/
noncomputable def legendreCollocationGrid (n d : ℕ) : CollocationGrid n d where
  nodes1D j := 2 * Quadrature.gaussLegendreUnitNodes n j - 1
  injective_nodes1D _ _ h := Quadrature.injective_gaussLegendreUnitNodes n (by linarith)
  nodes1D_mem_Ioo j := ⟨by linarith [(Quadrature.gaussLegendreUnitNodes_mem_Ioo n j).1],
    by linarith [(Quadrature.gaussLegendreUnitNodes_mem_Ioo n j).2]⟩
  weights1D j := 2 * (Quadrature.gaussLegendreUnitRule n).weights j
  weights1D_pos j := by linarith [Quadrature.isPositive_gaussLegendreUnitRule n j]

/-- Canonical `Inhabited` instance on `CollocationGrid n d` via `legendreCollocationGrid`. -/
noncomputable instance instInhabitedCollocationGrid (n d : ℕ) : Inhabited (CollocationGrid n d) :=
  ⟨legendreCollocationGrid n d⟩

/-- Every 1D node of `legendreCollocationGrid n d` is a root of $P_{n+1} \in \mathbb{R}[X]$. -/
theorem eval_legendre_legendreCollocationGrid_nodes1D (n d : ℕ) (j : Fin (n + 1)) :
    (Polynomial.legendre (n + 1)).eval ((legendreCollocationGrid n d).nodes1D j) = 0 := by
  change (Polynomial.legendre (n + 1)).eval (2 * Quadrature.gaussLegendreUnitNodes n j - 1) = 0
  rw [Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two,
    show (2 * Quadrature.gaussLegendreUnitNodes n j - 1 + 1) / 2 =
      Quadrature.gaussLegendreUnitNodes n j by ring,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  change (-1 : ℝ) ^ (n + 1) *
      (Quadrature.shiftedLegendreReal (n + 1)).eval (Quadrature.gaussLegendreUnitNodes n j) = 0
  rw [Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes, mul_zero]

/-- Exactness of degree $2n + 1$ on $[-1, 1]$ for the 1D Gauss–Legendre nodes and weights of
`legendreCollocationGrid`. -/
theorem sum_legendreCollocationGrid_weights1D_mul_eval (n d : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * n + 1) :
    ∑ j : Fin (n + 1), (legendreCollocationGrid n d).weights1D j *
        p.eval ((legendreCollocationGrid n d).nodes1D j) = ∫ t in (-1 : ℝ)..1, p.eval t := by
  have hexact :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule n).evalInterval_poly (-1 : ℝ) 2 hp
  rw [Quadrature.UnitRule.evalInterval_apply] at hexact
  simp only [Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul, Finset.mul_sum,
    show (-1 : ℝ) + 2 = 1 by ring] at hexact
  rw [← hexact]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change 2 * (Quadrature.gaussLegendreUnitRule n).weights j *
      p.eval (2 * Quadrature.gaussLegendreUnitNodes n j - 1) =
    2 * ((Quadrature.gaussLegendreUnitRule n).weights j *
      p.eval (-1 + 2 * Quadrature.gaussLegendreUnitNodes n j))
  rw [show 2 * Quadrature.gaussLegendreUnitNodes n j - 1 =
      -1 + 2 * Quadrature.gaussLegendreUnitNodes n j by ring]; ring

/-- One-dimensional Lagrange polynomial differentiation matrix $D_{ij} = \ell_j'(x_i)$. -/
noncomputable def diffMatrix1D {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ (Polynomial.derivative (Lagrange.basis Finset.univ x j)).eval (x i)
theorem diffMatrix1D_def {n : ℕ} (x : Fin (n + 1) → ℝ) : diffMatrix1D x =
    Matrix.of fun i j ↦ (Polynomial.derivative (Lagrange.basis Finset.univ x j)).eval (x i) := by
  rfl
@[simp, grind =]
theorem diffMatrix1D_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    diffMatrix1D x i j =
      (Polynomial.derivative (Lagrange.basis Finset.univ x j)).eval (x i) := by rfl

/-- Exactness of `diffMatrix1D` on every univariate polynomial of degree at most $n$. -/
theorem diffMatrix1D_mulVec_eval {n : ℕ} {x : Fin (n + 1) → ℝ} (hinj : Function.Injective x)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (i : Fin (n + 1)) :
    (diffMatrix1D x *ᵥ fun j ↦ p.eval (x j)) i = p.derivative.eval (x i) := by
  have hrec : Lagrange.nodalReconstruct x (fun j ↦ p.eval (x j)) = fun t ↦ p.eval t :=
    funext (Lagrange.nodalReconstruct_eval_poly hinj hp)
  have hd₁ := Lagrange.hasDerivAt_nodalReconstruct x (fun j ↦ p.eval (x j)) (x i)
  rw [hrec] at hd₁
  simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hd₁.unique (p.hasDerivAt (x i))

/-- Nodal partial differentiation operator along coordinate $k$ on a collocation grid. -/
noncomputable def polyDiffPartial {n d : ℕ} (g : CollocationGrid n d) (k : Fin d)
    (u : (Fin d → Fin (n + 1)) → ℝ) (α : Fin d → Fin (n + 1)) : ℝ :=
  ∑ j : Fin (n + 1), diffMatrix1D g.nodes1D (α k) j * u (Function.update α k j)
theorem polyDiffPartial_def {n d : ℕ} (g : CollocationGrid n d) (k : Fin d)
    (u : (Fin d → Fin (n + 1)) → ℝ) (α : Fin d → Fin (n + 1)) :
    polyDiffPartial g k u α =
      ∑ j : Fin (n + 1), diffMatrix1D g.nodes1D (α k) j * u (Function.update α k j) := by rfl

/-- Nodal gradient differentiation operator $\mathbb{D}_\nabla$ on a collocation grid. -/
noncomputable def polyDiffGrad {n d : ℕ} (g : CollocationGrid n d)
    (u : (Fin d → Fin (n + 1)) → ℝ) (α : Fin d → Fin (n + 1)) : Euc d :=
  WithLp.toLp 2 fun k ↦ polyDiffPartial g k u α
theorem polyDiffGrad_def {n d : ℕ} (g : CollocationGrid n d)
    (u : (Fin d → Fin (n + 1)) → ℝ) (α : Fin d → Fin (n + 1)) :
    polyDiffGrad g u α = WithLp.toLp 2 fun k ↦ polyDiffPartial g k u α := by rfl
@[simp, grind =]
theorem polyDiffGrad_apply_coord {n d : ℕ} (g : CollocationGrid n d)
    (u : (Fin d → Fin (n + 1)) → ℝ) (α : Fin d → Fin (n + 1)) (k : Fin d) :
    polyDiffGrad g u α k = polyDiffPartial g k u α := by rfl

/-- Nodal Laplace differentiation operator $\mathbb{D}_\Delta$ on a collocation grid. -/
noncomputable def polyDiffLaplacian {n d : ℕ} (g : CollocationGrid n d)
    (u : (Fin d → Fin (n + 1)) → ℝ) (α : Fin d → Fin (n + 1)) : ℝ :=
  ∑ k : Fin d, polyDiffPartial g k (polyDiffPartial g k u) α
theorem polyDiffLaplacian_def {n d : ℕ} (g : CollocationGrid n d)
    (u : (Fin d → Fin (n + 1)) → ℝ) (α : Fin d → Fin (n + 1)) :
    polyDiffLaplacian g u α = ∑ k : Fin d, polyDiffPartial g k (polyDiffPartial g k u) α := by rfl

private noncomputable def coordSlice {d : ℕ} (x : Euc d) (k : Fin d) (t : ℝ) : Euc d :=
  WithLp.toLp 2 (Function.update x.ofLp k t)

private lemma coordSlice_self {d : ℕ} (x : Euc d) (k : Fin d) : coordSlice x k (x k) = x := by
  ext i; simp [coordSlice]

private lemma coordSlice_gridPt {n d : ℕ} (g : CollocationGrid n d) (α : Fin d → Fin (n + 1))
    (k : Fin d) (j : Fin (n + 1)) :
    coordSlice (g.gridPt α) k (g.nodes1D j) = g.gridPt (Function.update α k j) := by
  ext i; by_cases hik : i = k <;> simp [coordSlice, hik]

private lemma hasDerivAt_coordSlice {d : ℕ} (x : Euc d) (k : Fin d) (t : ℝ) :
    HasDerivAt (coordSlice x k) (EuclideanSpace.basisFun (Fin d) ℝ k) t := by
  have hpi : HasDerivAt (fun s : ℝ ↦ Function.update x.ofLp k s) (Pi.single k 1) t := by
    rw [show (fun s : ℝ ↦ Function.update x.ofLp k s) =
      fun s ↦ x.ofLp + (s - x k) • Pi.single k (1 : ℝ) by ext s i; by_cases h : i = k <;> simp [h]]
    simpa [one_smul] using ((hasDerivAt_id t).sub_const (x k)).smul_const (Pi.single k 1)
  rw [← show (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single k 1) =
    EuclideanSpace.basisFun (Fin d) ℝ k by ext i; simp [EuclideanSpace.basisFun_apply]]
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
    t hpi

private lemma canonicalMonomial_coordSlice {d : ℕ} (β : Fin d → ℕ) (x : Euc d) (k : Fin d)
    (t : ℝ) : canonicalMonomial β (coordSlice x k t) =
      (∏ i ∈ Finset.univ.erase k, x i ^ β i) * t ^ β k := by
  rw [canonicalMonomial_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by
      simp [coordSlice, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · simp [coordSlice]

private lemma exists_poly_coordSlice_of_mem_polySpace {n d : ℕ} {Q : Euc d → ℝ}
    (hQ : Q ∈ polySpace n d) (x : Euc d) (k : Fin d) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t : ℝ, Q (coordSlice x k t) = p.eval t := by
  refine Submodule.span_induction ?_ ⟨0, by simp, fun _ ↦ by simp⟩ ?_ ?_ hQ
  · rintro _ ⟨β, hβ, rfl⟩
    let c : ℝ := ∏ i ∈ Finset.univ.erase k, x i ^ β i
    refine ⟨Polynomial.C c * Polynomial.X ^ β k, (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_pow]; exact mem_multiIndexBox_iff.mp hβ k), fun t ↦ ?_⟩
    rw [canonicalMonomial_coordSlice]
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  · rintro f₁ f₂ _ _ ⟨p₁, hp₁, hf₁⟩ ⟨p₂, hp₂, hf₂⟩
    exact ⟨p₁ + p₂, (Polynomial.natDegree_add_le p₁ p₂).trans (max_le hp₁ hp₂),
      fun t ↦ by simp [hf₁ t, hf₂ t]⟩
  · rintro a f _ ⟨p, hp, hf⟩
    exact ⟨Polynomial.C a * p, (Polynomial.natDegree_C_mul_le a p).trans hp,
      fun t ↦ by simp [hf t]⟩

private lemma polyDiffPartial_eq_fderiv {n d : ℕ} (g : CollocationGrid n d) (k : Fin d)
    {Q : Euc d → ℝ} (hQ : Q ∈ polySpace n d) (α : Fin d → Fin (n + 1)) :
    polyDiffPartial g k (fun β ↦ Q (g.gridPt β)) α =
      fderiv ℝ Q (g.gridPt α) (EuclideanSpace.basisFun (Fin d) ℝ k) := by
  obtain ⟨p, hp, hpeval⟩ := exists_poly_coordSlice_of_mem_polySpace hQ (g.gridPt α) k
  have hAt : HasFDerivAt Q (fderiv ℝ Q (g.gridPt α))
      (coordSlice (g.gridPt α) k (g.nodes1D (α k))) := by
    rw [← CollocationGrid.gridPt_apply g α k, coordSlice_self]
    exact ((contDiff_of_mem_polySpace hQ).differentiable (by simp) _).hasFDerivAt
  have hd_fderiv := hAt.comp_hasDerivAt (g.nodes1D (α k)) (hasDerivAt_coordSlice (g.gridPt α) k _)
  have hd_poly : HasDerivAt (fun t ↦ Q (coordSlice (g.gridPt α) k t))
      (p.derivative.eval (g.nodes1D (α k))) (g.nodes1D (α k)) := by
    simpa only [funext hpeval] using p.hasDerivAt (g.nodes1D (α k))
  rw [← hd_poly.unique hd_fderiv, ← diffMatrix1D_mulVec_eval g.injective_nodes1D hp (α k),
    polyDiffPartial_def]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← coordSlice_gridPt g α k j, hpeval]

private lemma partialDeriv_canonicalMonomial {d : ℕ} (β : Fin d → ℕ) (k : Fin d) :
    (fun x : Euc d ↦ fderiv ℝ (canonicalMonomial β) x (EuclideanSpace.basisFun (Fin d) ℝ k)) =
      if β k = 0 then 0
      else (β k : ℝ) • canonicalMonomial (Function.update β k (β k - 1)) := by
  ext x
  have hAt : HasFDerivAt (canonicalMonomial β) (fderiv ℝ (canonicalMonomial β) x)
      (coordSlice x k (x k)) := by
    rw [coordSlice_self]
    exact ((contDiff_canonicalMonomial β).differentiable (by simp) x).hasFDerivAt
  have hd₁ : HasDerivAt (fun t ↦ canonicalMonomial β (coordSlice x k t))
      (fderiv ℝ (canonicalMonomial β) x (EuclideanSpace.basisFun (Fin d) ℝ k)) (x k) :=
    hAt.comp_hasDerivAt (x k) (hasDerivAt_coordSlice x k (x k))
  let c : ℝ := ∏ i ∈ Finset.univ.erase k, x i ^ β i
  rw [funext (canonicalMonomial_coordSlice β x k)] at hd₁
  rcases eq_or_ne (β k) 0 with h0 | hne
  · simp only [h0, pow_zero, mul_one, ↓reduceIte, Pi.zero_apply] at hd₁ ⊢
    exact hd₁.unique (hasDerivAt_const (x k) c)
  · simp only [hne, ↓reduceIte, Pi.smul_apply, smul_eq_mul, canonicalMonomial_apply]
    rw [hd₁.unique ((hasDerivAt_pow (β k) (x k)).const_mul c),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    ring

private lemma partialDeriv_mem_polySpace {n d : ℕ} (k : Fin d) {Q : Euc d → ℝ}
    (hQ : Q ∈ polySpace n d) :
    (fun x : Euc d ↦ fderiv ℝ Q x (EuclideanSpace.basisFun (Fin d) ℝ k)) ∈ polySpace n d := by
  refine Submodule.span_induction ?_ ?_ (fun f₁ f₂ hf₁ hf₂ h₁ h₂ ↦ ?_) (fun c f hf ih ↦ ?_) hQ
  · rintro _ ⟨β, hβ, rfl⟩; rw [partialDeriv_canonicalMonomial]; split_ifs with h0
    · exact (polySpace n d).zero_mem
    · refine (polySpace n d).smul_mem _ (canonicalMonomial_mem_polySpace (mem_multiIndexBox_iff.mpr
        fun i ↦ ?_))
      rcases eq_or_ne i k with rfl | hik
      · rw [Function.update_self]; exact (Nat.sub_le _ 1).trans (mem_multiIndexBox_iff.mp hβ i)
      · rw [Function.update_of_ne hik]; exact mem_multiIndexBox_iff.mp hβ i
  · exact (show (fun x : Euc d ↦ fderiv ℝ (0 : Euc d → ℝ) x
      (EuclideanSpace.basisFun (Fin d) ℝ k)) = 0 by ext; simp).symm ▸ (polySpace n d).zero_mem
  · have hd₁ := (contDiff_of_mem_polySpace hf₁).differentiable (by simp)
    have hd₂ := (contDiff_of_mem_polySpace hf₂).differentiable (by simp)
    exact (show (fun x ↦ fderiv ℝ (f₁ + f₂) x (EuclideanSpace.basisFun (Fin d) ℝ k)) =
      (fun x ↦ fderiv ℝ f₁ x (EuclideanSpace.basisFun (Fin d) ℝ k)) +
        fun x ↦ fderiv ℝ f₂ x (EuclideanSpace.basisFun (Fin d) ℝ k) by
      ext x; simp [fderiv_add (hd₁ x) (hd₂ x)]).symm ▸ (polySpace n d).add_mem h₁ h₂
  · have hdf := (contDiff_of_mem_polySpace hf).differentiable (by simp)
    exact (show (fun x ↦ fderiv ℝ (c • f) x (EuclideanSpace.basisFun (Fin d) ℝ k)) =
      c • fun x ↦ fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ k) by
      ext x; simp [fderiv_const_smul (hdf x)]).symm ▸ (polySpace n d).smul_mem c ih

/-- Exactness of $\mathbb{D}_\nabla$ on $\Pi_n$: evaluating `polyDiffGrad` on nodal values
$(Q(P_\beta))_\beta$ recovers $\nabla Q(P_\alpha)$ without truncation error. -/
theorem polyDiffGrad_eq_gradient {n d : ℕ} (g : CollocationGrid n d) {Q : Euc d → ℝ}
    (hQ : Q ∈ polySpace n d) (α : Fin d → Fin (n + 1)) :
    polyDiffGrad g (fun β ↦ Q (g.gridPt β)) α = gradient Q (g.gridPt α) := by
  ext k; rw [polyDiffGrad_apply_coord, polyDiffPartial_eq_fderiv g k hQ α, ← inner_gradient_left,
    EuclideanSpace.basisFun_apply]
  simpa using EuclideanSpace.inner_single_right k (1 : ℝ) (gradient Q (g.gridPt α))

/-- Exactness of $\mathbb{D}_\Delta$ on $\Pi_n$: evaluating `polyDiffLaplacian` on nodal values
$(Q(P_\beta))_\beta$ recovers $\Delta Q(P_\alpha)$ without truncation error. -/
theorem polyDiffLaplacian_eq_laplacian {n d : ℕ} (g : CollocationGrid n d) {Q : Euc d → ℝ}
    (hQ : Q ∈ polySpace n d) (α : Fin d → Fin (n + 1)) :
    polyDiffLaplacian g (fun β ↦ Q (g.gridPt β)) α = Δ Q (g.gridPt α) := by
  have hC2 : ContDiffAt ℝ 2 Q (g.gridPt α) :=
    ((contDiff_of_mem_polySpace hQ).of_le le_top : ContDiff ℝ 2 Q).contDiffAt
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ Q) (g.gridPt α) :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
      hfderiv_diff, polyDiffLaplacian_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [funext (polyDiffPartial_eq_fderiv g k hQ)]
  exact polyDiffPartial_eq_fderiv g k (partialDeriv_mem_polySpace k hQ) α

/-! ### Discrete collocation residuals and polynomial surrogates -/

/-- Quadrature-weighted discrete collocation residual $\sum_\alpha \|R(f_\xi)(P_\alpha)\|_2^2\,
\omega_\alpha$ of an equation operator $R$ over a collocation grid. -/
noncomputable def discreteCollocationResidual {n d k m : ℕ} (g : CollocationGrid n d)
    (R : (Euc d → Euc k) → Euc d → Euc m) (fξ : Euc d → Euc k) : ℝ :=
  ∑ α : Fin d → Fin (n + 1), ‖R fξ (g.gridPt α)‖ ^ 2 * g.gridWeight α
theorem discreteCollocationResidual_def {n d k m : ℕ} (g : CollocationGrid n d)
    (R : (Euc d → Euc k) → Euc d → Euc m) (fξ : Euc d → Euc k) :
    discreteCollocationResidual g R fξ =
      ∑ α : Fin d → Fin (n + 1), ‖R fξ (g.gridPt α)‖ ^ 2 * g.gridWeight α := by rfl

/-- Nonnegativity of `discreteCollocationResidual`. -/
theorem discreteCollocationResidual_nonneg {n d k m : ℕ} (g : CollocationGrid n d)
    (R : (Euc d → Euc k) → Euc d → Euc m) (fξ : Euc d → Euc k) :
    0 ≤ discreteCollocationResidual g R fξ :=
  Finset.sum_nonneg fun α _ ↦ mul_nonneg (sq_nonneg _) (g.gridWeight_pos α).le

/-- Because every collocation weight $\omega_\alpha$ is strictly positive, the discrete collocation
residual vanishes iff $R(f_\xi)(P_\alpha) = 0$ at every collocation point $P_\alpha$. -/
@[simp]
theorem discreteCollocationResidual_eq_zero_iff {n d k m : ℕ} (g : CollocationGrid n d)
    (R : (Euc d → Euc k) → Euc d → Euc m) (fξ : Euc d → Euc k) :
    discreteCollocationResidual g R fξ = 0 ↔
      ∀ α : Fin d → Fin (n + 1), R fξ (g.gridPt α) = 0 := by
  rw [discreteCollocationResidual_def,
    Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦ mul_nonneg (sq_nonneg _) (g.gridWeight_pos α).le]
  exact ⟨fun h α ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (h α (Finset.mem_univ α))).resolve_right (g.gridWeight_pos α).ne')),
    fun h α _ ↦ by simp [h α]⟩

/-- Polynomial surrogate predicate minimizing `discreteCollocationResidual g R` over $V$. -/
def IsPolynomialSurrogate {n d k m : ℕ} (V : Submodule ℝ (Euc d → Euc k))
    (g : CollocationGrid n d) (R : (Euc d → Euc k) → Euc d → Euc m) (fξ : Euc d → Euc k) : Prop :=
  fξ ∈ V ∧ ∀ h ∈ V, discreteCollocationResidual g R fξ ≤ discreteCollocationResidual g R h
theorem isPolynomialSurrogate_def {n d k m : ℕ} (V : Submodule ℝ (Euc d → Euc k))
    (g : CollocationGrid n d) (R : (Euc d → Euc k) → Euc d → Euc m) (fξ : Euc d → Euc k) :
    IsPolynomialSurrogate V g R fξ = (fξ ∈ V ∧ ∀ h ∈ V,
      discreteCollocationResidual g R fξ ≤ discreteCollocationResidual g R h) := by rfl
@[simp, grind =]
theorem isPolynomialSurrogate_iff {n d k m : ℕ} {V : Submodule ℝ (Euc d → Euc k)}
    {g : CollocationGrid n d} {R : (Euc d → Euc k) → Euc d → Euc m} {fξ : Euc d → Euc k} :
    IsPolynomialSurrogate V g R fξ ↔ fξ ∈ V ∧ ∀ h ∈ V,
      discreteCollocationResidual g R fξ ≤ discreteCollocationResidual g R h := by rfl

/-! ### Finite-dimensional boundary deformation map (`main.tex:412-447`) -/

/-- Empirical boundary loss $\frac{1}{N_S} \sum_{i=1}^{N_S} \|x_i + \nu(x_i) - x_S(x_i)\|_2^2$. -/
noncomputable def fdBoundarySampleLoss {d NS : ℕ} (xSample xTarget : Fin NS → Euc d)
    (ν : Euc d → Euc d) : ℝ :=
  (1 / (NS : ℝ)) * ∑ i : Fin NS, ‖xSample i + ν (xSample i) - xTarget i‖ ^ 2
theorem fdBoundarySampleLoss_def {d NS : ℕ} (xSample xTarget : Fin NS → Euc d)
    (ν : Euc d → Euc d) : fdBoundarySampleLoss xSample xTarget ν =
      (1 / (NS : ℝ)) * ∑ i : Fin NS, ‖xSample i + ν (xSample i) - xTarget i‖ ^ 2 := by rfl

/-- Nonnegativity of `fdBoundarySampleLoss`. -/
theorem fdBoundarySampleLoss_nonneg {d NS : ℕ} (xSample xTarget : Fin NS → Euc d)
    (ν : Euc d → Euc d) : 0 ≤ fdBoundarySampleLoss xSample xTarget ν :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Optimal spectral boundary displacement $\nu_\xi \in \mathcal{T}_n^d$ minimizing
`fdBoundarySampleLoss`. -/
def IsFDBoundaryDisplacement (d n : ℕ) {NS : ℕ} (xSample xTarget : Fin NS → Euc d)
    (νξ : Euc d → Euc d) : Prop :=
  νξ ∈ realBoundarySpectralVecSpace d n ∧ ∀ ν ∈ realBoundarySpectralVecSpace d n,
    fdBoundarySampleLoss xSample xTarget νξ ≤ fdBoundarySampleLoss xSample xTarget ν
theorem isFDBoundaryDisplacement_def (d n : ℕ) {NS : ℕ} (xSample xTarget : Fin NS → Euc d)
    (νξ : Euc d → Euc d) : IsFDBoundaryDisplacement d n xSample xTarget νξ =
      (νξ ∈ realBoundarySpectralVecSpace d n ∧ ∀ ν ∈ realBoundarySpectralVecSpace d n,
        fdBoundarySampleLoss xSample xTarget νξ ≤ fdBoundarySampleLoss xSample xTarget ν) := by rfl
@[simp, grind =]
theorem isFDBoundaryDisplacement_iff {d n NS : ℕ} {xSample xTarget : Fin NS → Euc d}
    {νξ : Euc d → Euc d} : IsFDBoundaryDisplacement d n xSample xTarget νξ ↔
      νξ ∈ realBoundarySpectralVecSpace d n ∧ ∀ ν ∈ realBoundarySpectralVecSpace d n,
        fdBoundarySampleLoss xSample xTarget νξ ≤ fdBoundarySampleLoss xSample xTarget ν := by rfl

/-- Finite-dimensional boundary deformation map $\psi_\xi = \mathrm{Id} + \nu_\xi$. -/
def fdBoundaryDeformationMap {d : ℕ} (ν : Euc d → Euc d) (x : Euc d) : Euc d := x + ν x
theorem fdBoundaryDeformationMap_def {d : ℕ} (ν : Euc d → Euc d) :
    fdBoundaryDeformationMap ν = fun x ↦ x + ν x := by rfl
@[simp, grind =]
theorem fdBoundaryDeformationMap_apply {d : ℕ} (ν : Euc d → Euc d) (x : Euc d) :
    fdBoundaryDeformationMap ν x = x + ν x := by rfl

/-- Existence of a global spectral minimizer $\nu_\xi \in \mathcal{T}_n^d$ solving the
finite-dimensional boundary deformation least-squares problem. -/
theorem exists_isFDBoundaryDisplacement (d n : ℕ) {NS : ℕ} (xSample xTarget : Fin NS → Euc d) :
    ∃ νξ : Euc d → Euc d, IsFDBoundaryDisplacement d n xSample xTarget νξ := by
  rcases Nat.eq_zero_or_pos NS with rfl | hNS
  · exact ⟨0, (realBoundarySpectralVecSpace d n).zero_mem,
      fun _ _ ↦ by simp [fdBoundarySampleLoss_def]⟩
  · let H := EuclideanSpace ℝ (Fin NS × Fin d)
    let ev : (Euc d → Euc d) →ₗ[ℝ] H :=
      { toFun := fun ν ↦ WithLp.toLp 2 fun p : Fin NS × Fin d ↦ ν (xSample p.1) p.2
        map_add' := fun _ _ ↦ by ext p; rfl
        map_smul' := fun _ _ ↦ by ext p; rfl }
    let y : H := WithLp.toLp 2 fun p : Fin NS × Fin d ↦ (xTarget p.1 - xSample p.1) p.2
    have hnorm_sq : ∀ ν : Euc d → Euc d,
        ∑ i : Fin NS, ‖xSample i + ν (xSample i) - xTarget i‖ ^ 2 = ‖ev ν - y‖ ^ 2 := fun ν ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      change (xSample i j + ν (xSample i) j - xTarget i j) ^ 2 =
        (ν (xSample i) j - (xTarget i j - xSample i j)) ^ 2; ring
    let W : Submodule ℝ H := (realBoundarySpectralVecSpace d n).map ev
    obtain ⟨_, ⟨νξ, hνξ_mem, rfl⟩, hw₀_min⟩ :=
      W.isClosed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, W.zero_mem⟩ y
    refine ⟨νξ, hνξ_mem, fun ν hν ↦ ?_⟩
    rw [fdBoundarySampleLoss_def, fdBoundarySampleLoss_def, hnorm_sq νξ, hnorm_sq ν]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdist : dist y (ev νξ) ≤ dist y (ev ν) :=
      hw₀_min ▸ Metric.infDist_le_dist_of_mem ⟨ν, hν, rfl⟩
    rw [dist_comm y (ev νξ), dist_comm y (ev ν), dist_eq_norm, dist_eq_norm] at hdist
    exact sq_le_sq' (by linarith [norm_nonneg (ev νξ - y)]) hdist

/-! ### Finite-dimensional radial and harmonic extensions -/

/-- Finite-dimensional radial extension $\Psi_\xi(r, \theta) = r\,\psi_\xi(\theta)$, realized on
$\mathbb{R}^d$ as $0 \mapsto 0$ and $x \mapsto \|x\|_2\,\psi_\xi(x / \|x\|_2)$. -/
noncomputable def fdRadialExtension {d : ℕ} (ψξ : Euc d → Euc d) (x : Euc d) : Euc d :=
  if x = 0 then 0 else ‖x‖ • ψξ (‖x‖⁻¹ • x)
theorem fdRadialExtension_def {d : ℕ} (ψξ : Euc d → Euc d) (x : Euc d) :
    fdRadialExtension ψξ x = if x = 0 then 0 else ‖x‖ • ψξ (‖x‖⁻¹ • x) := by rfl
@[simp, grind =]
theorem fdRadialExtension_zero {d : ℕ} (ψξ : Euc d → Euc d) :
    fdRadialExtension ψξ (0 : Euc d) = 0 := by simp [fdRadialExtension]
theorem fdRadialExtension_of_ne_zero {d : ℕ} (ψξ : Euc d → Euc d) {x : Euc d} (hx : x ≠ 0) :
    fdRadialExtension ψξ x = ‖x‖ • ψξ (‖x‖⁻¹ • x) := by simp [fdRadialExtension, hx]

/-- Along any ray $r \cdot \omega$ ($r \ge 0$, $\omega \in \partial B_r$),
`fdRadialExtension ψξ (r • ω) = r • ψξ ω`. -/
@[simp, grind =]
theorem fdRadialExtension_smul_unit {d : ℕ} (ψξ : Euc d → Euc d) {r : ℝ} (hr : 0 ≤ r)
    {ω : Euc d} (hω : ω ∈ refSphere d) : fdRadialExtension ψξ (r • ω) = r • ψξ ω := by
  have hnorm : ‖ω‖ = 1 := mem_refSphere_iff.mp hω
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hne : r • ω ≠ 0 := smul_ne_zero hr_pos.ne' fun h0 ↦ by simp [h0] at hnorm
    rw [fdRadialExtension_of_ne_zero ψξ hne, norm_smul, Real.norm_of_nonneg hr, hnorm, mul_one,
      inv_smul_smul₀ hr_pos.ne']

/-- On the reference sphere $\partial B_r$, `fdRadialExtension ψξ` coincides with `ψξ`. -/
@[simp]
theorem fdRadialExtension_of_mem_refSphere {d : ℕ} (ψξ : Euc d → Euc d) {ω : Euc d}
    (hω : ω ∈ refSphere d) : fdRadialExtension ψξ ω = ψξ ω := by
  simpa using fdRadialExtension_smul_unit ψξ zero_le_one hω

/-- Consistency with `radialExtension` for a purely radial boundary map $\psi(\omega) =
\nu(\omega)\,\omega$. -/
theorem fdRadialExtension_radialBoundaryMap {d : ℕ} (ν : Euc d → ℝ) :
    fdRadialExtension (radialBoundaryMap ν) = radialExtension ν := by
  ext x i; by_cases hx : x = 0
  · subst hx; simp
  · rw [fdRadialExtension_of_ne_zero _ hx, radialExtension_of_ne_zero _ hx, radialBoundaryMap_apply,
      smul_smul, smul_smul, mul_comm ‖x‖ (ν _), mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

/-- Vector polynomial space $(\Pi_n)^d$ of maps $\Psi : \mathbb{R}^d \to \mathbb{R}^d$. -/
def vecPolySpace (n d : ℕ) : Submodule ℝ (Euc d → Euc d) where
  carrier := {Ψ | ∀ i : Fin d, (fun x ↦ Ψ x i) ∈ polySpace n d}
  add_mem' h₁ h₂ i := (polySpace n d).add_mem (h₁ i) (h₂ i)
  zero_mem' _ := (polySpace n d).zero_mem
  smul_mem' c _ h i := (polySpace n d).smul_mem c (h i)
theorem vecPolySpace_def (n d : ℕ) : (vecPolySpace n d : Set (Euc d → Euc d)) =
    {Ψ | ∀ i : Fin d, (fun x ↦ Ψ x i) ∈ polySpace n d} := by rfl
@[simp, grind =]
theorem mem_vecPolySpace_iff {n d : ℕ} {Ψ : Euc d → Euc d} :
    Ψ ∈ vecPolySpace n d ↔ ∀ i : Fin d, (fun x ↦ Ψ x i) ∈ polySpace n d := by rfl

/-- Finite-dimensionality of $(\Pi_n)^d$. -/
instance instFiniteDimensionalVecPolySpace (n d : ℕ) :
    FiniteDimensional ℝ (vecPolySpace n d) := by
  let embed : vecPolySpace n d →ₗ[ℝ] (Fin d → polySpace n d) :=
    { toFun := fun Ψ i ↦ ⟨fun x ↦ Ψ.1 x i, Ψ.2 i⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective embed fun _ _ h ↦ by
    ext x i; exact congrFun (congrArg Subtype.val (congrFun h i)) x

/-- Every vector polynomial map $\Psi \in (\Pi_n)^d$ is globally $C^\infty$. -/
theorem contDiff_of_mem_vecPolySpace {n d : ℕ} {Ψ : Euc d → Euc d} (hΨ : Ψ ∈ vecPolySpace n d) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) Ψ :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ contDiff_of_mem_polySpace (hΨ i))

/-- Restricted vector polynomial space $(\Pi_n(U))^d$ on $U \subseteq \mathbb{R}^d$. -/
def vecPolySpaceOn (n d : ℕ) (U : Set (Euc d)) : Submodule ℝ (U → Euc d) :=
  (vecPolySpace n d).map (LinearMap.funLeft ℝ (Euc d) (Subtype.val : U → Euc d))
theorem vecPolySpaceOn_def (n d : ℕ) (U : Set (Euc d)) : vecPolySpaceOn n d U =
    (vecPolySpace n d).map (LinearMap.funLeft ℝ (Euc d) (Subtype.val : U → Euc d)) := by rfl
@[simp, grind =]
theorem mem_vecPolySpaceOn_iff {n d : ℕ} {U : Set (Euc d)} {Φ : U → Euc d} :
    Φ ∈ vecPolySpaceOn n d U ↔ ∃ Ψ ∈ vecPolySpace n d, (fun x : U ↦ Ψ x.1) = Φ := by rfl

/-- For degree $n \ge 1$, the identity map $\mathrm{Id} : \mathbb{R}^d \to \mathbb{R}^d$ belongs
to $(\Pi_n)^d$. -/
theorem id_mem_vecPolySpace {n d : ℕ} (hn : 1 ≤ n) : (id : Euc d → Euc d) ∈ vecPolySpace n d :=
  mem_vecPolySpace_iff.mpr (coord_mem_polySpace hn)

/-- Collocation Laplacian residual loss
$\mathcal{L}^n_\Delta[\xi] = \sum_{\alpha \in A_{n,d}} \bigl(\sum_{i=1}^d (\Delta
\Psi_{\xi,i}(P_\alpha))^2\bigr)\,\omega_\alpha$. -/
noncomputable def fdHarmonicLaplacianLoss {n d : ℕ} (g : CollocationGrid n d)
    (Ψ : Euc d → Euc d) : ℝ :=
  ∑ α : Fin d → Fin (n + 1), (∑ i : Fin d, (Δ (fun x ↦ Ψ x i) (g.gridPt α)) ^ 2) * g.gridWeight α
theorem fdHarmonicLaplacianLoss_def {n d : ℕ} (g : CollocationGrid n d) (Ψ : Euc d → Euc d) :
    fdHarmonicLaplacianLoss g Ψ = ∑ α : Fin d → Fin (n + 1),
      (∑ i : Fin d, (Δ (fun x ↦ Ψ x i) (g.gridPt α)) ^ 2) * g.gridWeight α := by rfl

/-- Exact differentiation-matrix representation of `fdHarmonicLaplacianLoss` for $\Psi \in
(\Pi_n)^d$ via `polyDiffLaplacian` ($\mathbb{D}_\Delta$). -/
theorem fdHarmonicLaplacianLoss_eq_polyDiffLaplacian {n d : ℕ} (g : CollocationGrid n d)
    {Ψ : Euc d → Euc d} (hΨ : Ψ ∈ vecPolySpace n d) :
    fdHarmonicLaplacianLoss g Ψ = ∑ α : Fin d → Fin (n + 1),
      (∑ i : Fin d, (polyDiffLaplacian g (fun β ↦ Ψ (g.gridPt β) i) α) ^ 2) * g.gridWeight α := by
  rw [fdHarmonicLaplacianLoss_def]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [polyDiffLaplacian_eq_laplacian g (hΨ i) α]

/-- Nonnegativity of `fdHarmonicLaplacianLoss`. -/
theorem fdHarmonicLaplacianLoss_nonneg {n d : ℕ} (g : CollocationGrid n d) (Ψ : Euc d → Euc d) :
    0 ≤ fdHarmonicLaplacianLoss g Ψ :=
  Finset.sum_nonneg fun α _ ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (g.gridWeight_pos α).le

/-- Sampled Dirichlet boundary-matching loss $\mathcal{L}^n_b[\xi]$. -/
noncomputable def fdHarmonicBoundaryLoss {d NS : ℕ} (xSample : Fin NS → Euc d)
    (ψξ Ψ : Euc d → Euc d) : ℝ :=
  (1 / (NS : ℝ)) * ∑ k : Fin NS, ∑ j : Fin d, (Ψ (xSample k) j - ψξ (xSample k) j) ^ 2
theorem fdHarmonicBoundaryLoss_def {d NS : ℕ} (xSample : Fin NS → Euc d)
    (ψξ Ψ : Euc d → Euc d) : fdHarmonicBoundaryLoss xSample ψξ Ψ =
      (1 / (NS : ℝ)) * ∑ k : Fin NS, ∑ j : Fin d, (Ψ (xSample k) j - ψξ (xSample k) j) ^ 2 := by rfl

/-- Euclidean squared-norm form of `fdHarmonicBoundaryLoss`. -/
theorem fdHarmonicBoundaryLoss_eq_norm_sq {d NS : ℕ} (xSample : Fin NS → Euc d)
    (ψξ Ψ : Euc d → Euc d) : fdHarmonicBoundaryLoss xSample ψξ Ψ =
      (1 / (NS : ℝ)) * ∑ k : Fin NS, ‖Ψ (xSample k) - ψξ (xSample k)‖ ^ 2 := by
  rw [fdHarmonicBoundaryLoss_def]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `fdHarmonicBoundaryLoss`. -/
theorem fdHarmonicBoundaryLoss_nonneg {d NS : ℕ} (xSample : Fin NS → Euc d)
    (ψξ Ψ : Euc d → Euc d) : 0 ≤ fdHarmonicBoundaryLoss xSample ψξ Ψ :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Vanishing of `fdHarmonicLaplacianLoss` and `fdHarmonicBoundaryLoss` for $\Psi \in (\Pi_n)^d$ is
equivalent to collocation harmonicity $\Delta \Psi(P_\alpha) = 0$ and boundary interpolation
$\Psi(x_k) = \psi_\xi(x_k)$. -/
theorem fdHarmonicLaplacianLoss_and_boundaryLoss_eq_zero_iff {n d NS : ℕ}
    (g : CollocationGrid n d) (xSample : Fin NS → Euc d) (ψξ : Euc d → Euc d)
    {Ψ : Euc d → Euc d} (hΨ : Ψ ∈ vecPolySpace n d) :
    (fdHarmonicLaplacianLoss g Ψ = 0 ∧ fdHarmonicBoundaryLoss xSample ψξ Ψ = 0) ↔
      (∀ α : Fin d → Fin (n + 1), Δ Ψ (g.gridPt α) = 0) ∧
        ∀ k : Fin NS, Ψ (xSample k) = ψξ (xSample k) := by
  have hΨ_c2 : ∀ x, ContDiffAt ℝ 2 Ψ x := fun x ↦
    ((contDiff_of_mem_vecPolySpace hΨ).of_le le_top : ContDiff ℝ 2 Ψ).contDiffAt
  constructor
  · rintro ⟨hΔ0, hb0⟩; refine ⟨fun α ↦ ?_, fun k ↦ ?_⟩
    · rw [fdHarmonicLaplacianLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (g.gridWeight_pos β).le] at hΔ0
      have hα := (mul_eq_zero.mp (hΔ0 α (Finset.mem_univ α))).resolve_right (g.gridWeight_pos α).ne'
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hα
      ext i; rw [laplacian_euclidean_apply (hΨ_c2 (g.gridPt α)) i, PiLp.zero_apply]
      exact sq_eq_zero_iff.mp (hα i (Finset.mem_univ i))
    · rcases Nat.eq_zero_or_pos NS with rfl | hNS
      · exact Fin.elim0 k
      · rw [fdHarmonicBoundaryLoss_eq_norm_sq] at hb0
        have hsum := (mul_eq_zero.mp hb0).resolve_left
          (one_div_ne_zero (Nat.cast_ne_zero.mpr hNS.ne'))
        rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum k (Finset.mem_univ k))))
  · rintro ⟨hΔ, hb⟩; refine ⟨?_, ?_⟩
    · rw [fdHarmonicLaplacianLoss_def]; refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [← laplacian_euclidean_apply (hΨ_c2 (g.gridPt α)) i, hΔ α, PiLp.zero_apply, sq,
          zero_mul], zero_mul]
    · rw [fdHarmonicBoundaryLoss_eq_norm_sq, Finset.sum_eq_zero fun k _ ↦ by simp [hb k], mul_zero]

/-- Log-determinant Jacobian barrier regularization term $\mathcal{L}^n_r[\xi]$. -/
noncomputable def fdHarmonicRegLoss {d NS : ℕ} (lam : ℝ) (xSample : Fin NS → Euc d)
    (Ψ : Euc d → Euc d) : ℝ :=
  -(lam / (NS : ℝ)) * ∑ k : Fin NS, Real.log (LinearMap.det (fderiv ℝ Ψ (xSample k)).toLinearMap)
theorem fdHarmonicRegLoss_def {d NS : ℕ} (lam : ℝ) (xSample : Fin NS → Euc d)
    (Ψ : Euc d → Euc d) : fdHarmonicRegLoss lam xSample Ψ = -(lam / (NS : ℝ)) *
      ∑ k : Fin NS, Real.log (LinearMap.det (fderiv ℝ Ψ (xSample k)).toLinearMap) := by rfl

/-- Total finite-dimensional harmonic extension objective
$\mathcal{L}^n_\Delta[\xi] + \mathcal{L}^n_b[\xi] + \mathcal{L}^n_r[\xi]$. -/
noncomputable def fdHarmonicTotalLoss {n d NS : ℕ} (g : CollocationGrid n d) (lam : ℝ)
    (xSample : Fin NS → Euc d) (ψξ Ψ : Euc d → Euc d) : ℝ :=
  fdHarmonicLaplacianLoss g Ψ + fdHarmonicBoundaryLoss xSample ψξ Ψ +
    fdHarmonicRegLoss lam xSample Ψ
theorem fdHarmonicTotalLoss_def {n d NS : ℕ} (g : CollocationGrid n d) (lam : ℝ)
    (xSample : Fin NS → Euc d) (ψξ Ψ : Euc d → Euc d) : fdHarmonicTotalLoss g lam xSample ψξ Ψ =
      fdHarmonicLaplacianLoss g Ψ + fdHarmonicBoundaryLoss xSample ψξ Ψ +
        fdHarmonicRegLoss lam xSample Ψ := by rfl

/-- Orientation-preserving polynomial trial set
$\{\Psi \in (\Pi_n)^d : \forall k,\; \det D\Psi(x_k) > 0\}$ guarding `Real.log` on $(0, \infty)$. -/
def fdHarmonicAdmissibleSet (n d : ℕ) {NS : ℕ} (xSample : Fin NS → Euc d) :
    Set (Euc d → Euc d) :=
  {Ψ | Ψ ∈ vecPolySpace n d ∧ ∀ k : Fin NS, 0 < LinearMap.det (fderiv ℝ Ψ (xSample k)).toLinearMap}
theorem fdHarmonicAdmissibleSet_def (n d : ℕ) {NS : ℕ} (xSample : Fin NS → Euc d) :
    fdHarmonicAdmissibleSet n d xSample = {Ψ | Ψ ∈ vecPolySpace n d ∧
      ∀ k : Fin NS, 0 < LinearMap.det (fderiv ℝ Ψ (xSample k)).toLinearMap} := by rfl
@[simp, grind =]
theorem mem_fdHarmonicAdmissibleSet_iff {n d NS : ℕ} {xSample : Fin NS → Euc d}
    {Ψ : Euc d → Euc d} : Ψ ∈ fdHarmonicAdmissibleSet n d xSample ↔
      Ψ ∈ vecPolySpace n d ∧
        ∀ k : Fin NS, 0 < LinearMap.det (fderiv ℝ Ψ (xSample k)).toLinearMap := by rfl

/-- A polynomial map $\Psi_\xi \in (\Pi_n)^d$ is a finite-dimensional harmonic extension of
$\psi_\xi$ with regularization parameter $\lambda > 0$ if it minimizes `fdHarmonicTotalLoss`
over `fdHarmonicAdmissibleSet`. -/
def IsFDHarmonicExtension {n d NS : ℕ} (g : CollocationGrid n d) (lam : ℝ)
    (xSample : Fin NS → Euc d) (ψξ Ψξ : Euc d → Euc d) : Prop :=
  0 < lam ∧ Ψξ ∈ fdHarmonicAdmissibleSet n d xSample ∧
    ∀ Ψ ∈ fdHarmonicAdmissibleSet n d xSample,
      fdHarmonicTotalLoss g lam xSample ψξ Ψξ ≤ fdHarmonicTotalLoss g lam xSample ψξ Ψ
theorem isFDHarmonicExtension_def {n d NS : ℕ} (g : CollocationGrid n d) (lam : ℝ)
    (xSample : Fin NS → Euc d) (ψξ Ψξ : Euc d → Euc d) :
    IsFDHarmonicExtension g lam xSample ψξ Ψξ =
      (0 < lam ∧ Ψξ ∈ fdHarmonicAdmissibleSet n d xSample ∧
        ∀ Ψ ∈ fdHarmonicAdmissibleSet n d xSample,
          fdHarmonicTotalLoss g lam xSample ψξ Ψξ ≤ fdHarmonicTotalLoss g lam xSample ψξ Ψ) :=
  by rfl
@[simp, grind =]
theorem isFDHarmonicExtension_iff {n d NS : ℕ} {g : CollocationGrid n d} {lam : ℝ}
    {xSample : Fin NS → Euc d} {ψξ Ψξ : Euc d → Euc d} :
    IsFDHarmonicExtension g lam xSample ψξ Ψξ ↔
      0 < lam ∧ Ψξ ∈ fdHarmonicAdmissibleSet n d xSample ∧
        ∀ Ψ ∈ fdHarmonicAdmissibleSet n d xSample,
          fdHarmonicTotalLoss g lam xSample ψξ Ψξ ≤ fdHarmonicTotalLoss g lam xSample ψξ Ψ :=
  by rfl

private lemma polySpace_degree_one_euc2_bilinear {Q : Euc 2 → ℝ} (hQ : Q ∈ polySpace 1 2) :
    ∃ a b₀ b₁ c : ℝ, ∀ x : Euc 2, Q x = a + b₀ * x 0 + b₁ * x 1 + c * (x 0 * x 1) := by
  have hQ' : Q ∈ Submodule.span ℝ (canonicalMonomial '' (multiIndexBox 1 2 : Set (Fin 2 → ℕ))) :=
    hQ
  refine Submodule.span_induction (p := fun Q _ ↦ ∃ a b₀ b₁ c : ℝ,
    ∀ x : Euc 2, Q x = a + b₀ * x 0 + b₁ * x 1 + c * (x 0 * x 1)) ?_
    ⟨0, 0, 0, 0, fun _ ↦ by simp⟩
    (fun _ _ _ _ ⟨a, b₀, b₁, c, hf⟩ ⟨a', b₀', b₁', c', hg⟩ ↦
      ⟨a + a', b₀ + b₀', b₁ + b₁', c + c', fun x ↦ by simp [hf x, hg x]; ring⟩)
    (fun t _ _ ⟨a, b₀, b₁, c, hf⟩ ↦
      ⟨t * a, t * b₀, t * b₁, t * c, fun x ↦ by simp [hf x]; ring⟩) hQ'
  rintro _ ⟨α, hα, rfl⟩
  have h0 : α 0 = 0 ∨ α 0 = 1 := by have := mem_multiIndexBox_iff.mp hα 0; omega
  have h1 : α 1 = 0 ∨ α 1 = 1 := by have := mem_multiIndexBox_iff.mp hα 1; omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact ⟨1, 0, 0, 0, fun x ↦ by simp [Fin.prod_univ_two, h0, h1]⟩
  · exact ⟨0, 0, 1, 0, fun x ↦ by simp [Fin.prod_univ_two, h0, h1]⟩
  · exact ⟨0, 1, 0, 0, fun x ↦ by simp [Fin.prod_univ_two, h0, h1]⟩
  · exact ⟨0, 0, 0, 1, fun x ↦ by simp [Fin.prod_univ_two, h0, h1]⟩

private lemma fderiv_euc2_bilinear_apply {Ψ : Euc 2 → Euc 2}
    {a₀ b₀₀ b₀₁ c₀ a₁ b₁₀ b₁₁ c₁ : ℝ}
    (h0 : ∀ x : Euc 2, Ψ x 0 = a₀ + b₀₀ * x 0 + b₀₁ * x 1 + c₀ * (x 0 * x 1))
    (h1 : ∀ x : Euc 2, Ψ x 1 = a₁ + b₁₀ * x 0 + b₁₁ * x 1 + c₁ * (x 0 * x 1)) (x v : Euc 2) :
    fderiv ℝ Ψ x v = WithLp.toLp 2
      ![(b₀₀ + c₀ * x 1) * v 0 + (b₀₁ + c₀ * x 0) * v 1,
        (b₁₀ + c₁ * x 1) * v 0 + (b₁₁ + c₁ * x 0) * v 1] := by
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hderiv_coord (a bA bB c : ℝ) (g : Euc 2 → ℝ)
      (hg : ∀ y : Euc 2, g y = a + bA * y 0 + bB * y 1 + c * (y 0 * y 1)) :
      HasFDerivAt g ((bA + c * x 1) • p0 + (bB + c * x 0) • p1) x := by
    have h0' : HasFDerivAt (fun y : Euc 2 ↦ a + bA * y 0 + bB * y 1) (bA • p0 + bB • p1) x := by
      have hlin : HasFDerivAt (fun y : Euc 2 ↦ bA * p0 y + bB * p1 y) (bA • p0 + bB • p1) x :=
        ((p0.hasFDerivAt (x := x)).const_smul bA).add ((p1.hasFDerivAt (x := x)).const_smul bB)
      exact (hlin.const_add a).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [p0, p1, add_assoc])
    have hmul : HasFDerivAt (fun y : Euc 2 ↦ c * (y 0 * y 1))
        ((c * x 1) • p0 + (c * x 0) • p1) x := by
      have hp := ((p0.hasFDerivAt (x := x)).mul (p1.hasFDerivAt (x := x))).const_smul c
      refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [p0, p1])).congr_fderiv
        ?_
      ext y; simp [p0, p1]; ring
    have hsum : HasFDerivAt (fun y : Euc 2 ↦ (a + bA * y 0 + bB * y 1) + c * (y 0 * y 1))
        ((bA • p0 + bB • p1) + ((c * x 1) • p0 + (c * x 0) • p1)) x :=
      h0'.add hmul
    have hL : (bA • p0 + bB • p1) + ((c * x 1) • p0 + (c * x 0) • p1) =
        (bA + c * x 1) • p0 + (bB + c * x 0) • p1 := by
      ext y; simp; ring
    exact (hL ▸ hsum).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hg y)
  have hd0 := hderiv_coord a₀ b₀₀ b₀₁ c₀ (fun y ↦ Ψ y 0) h0
  have hd1 := hderiv_coord a₁ b₁₀ b₁₁ c₁ (fun y ↦ Ψ y 1) h1
  let e : (Fin 2 → ℝ) ≃L[ℝ] Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let L : Euc 2 →L[ℝ] Euc 2 := e.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(b₀₀ + c₀ * x 1) • p0 + (b₀₁ + c₀ * x 0) • p1,
      (b₁₀ + c₁ * x 1) • p0 + (b₁₁ + c₁ * x 0) • p1])
  have hΨ : HasFDerivAt Ψ L x := by
    have heq : ∀ y : Euc 2, Ψ y = (⇑e ∘ fun z ↦ ![Ψ z 0, Ψ z 1]) y := fun y ↦ by
      ext i; fin_cases i <;> rfl
    have hpi : HasFDerivAt (fun z ↦ ![Ψ z 0, Ψ z 1])
        (ContinuousLinearMap.pi ![(b₀₀ + c₀ * x 1) • p0 + (b₀₁ + c₀ * x 0) • p1,
          (b₁₀ + c₁ * x 1) • p0 + (b₁₁ + c₁ * x 0) • p1]) x :=
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [hd0, hd1]
    exact (e.hasFDerivAt.comp x hpi).congr_of_eventuallyEq (Eventually.of_forall heq)
  rw [hΨ.fderiv]; ext i; fin_cases i <;>
    simp [L, e, p0, p1, smul_eq_mul]

private lemma det_fderiv_euc2_bilinear {Ψ : Euc 2 → Euc 2}
    {a₀ b₀₀ b₀₁ c₀ a₁ b₁₀ b₁₁ c₁ : ℝ}
    (h0 : ∀ x : Euc 2, Ψ x 0 = a₀ + b₀₀ * x 0 + b₀₁ * x 1 + c₀ * (x 0 * x 1))
    (h1 : ∀ x : Euc 2, Ψ x 1 = a₁ + b₁₀ * x 0 + b₁₁ * x 1 + c₁ * (x 0 * x 1)) (x : Euc 2) :
    LinearMap.det (fderiv ℝ Ψ x).toLinearMap =
      (b₀₀ + c₀ * x 1) * (b₁₁ + c₁ * x 0) - (b₀₁ + c₀ * x 0) * (b₁₀ + c₁ * x 1) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b (fderiv ℝ Ψ x).toLinearMap =
      Matrix.of ![![b₀₀ + c₀ * x 1, b₀₁ + c₀ * x 0],
        ![b₁₀ + c₁ * x 1, b₁₁ + c₁ * x 0]] := by
    ext i j
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      fderiv_euc2_bilinear_apply h0 h1 x (b j)]
    fin_cases i <;> fin_cases j <;> simp [b, EuclideanSpace.basisFun_apply]
  rw [hm, Matrix.det_fin_two]; rfl

/-- Canonical 4-point compass sample `{(1,0), (-1,0), (0,1), (0,-1)} ⊆ ∂B_r` in $\mathbb{R}^2$. -/
def compassSample2D : Fin 4 → Euc 2 :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
theorem compassSample2D_def : compassSample2D =
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
      WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]] := by rfl

/-- Non-degenerate 2D intended-domain witness with active $\lambda = 2 > 0$ Jacobian barrier:
on `compassSample2D` with $\psi_\xi = \mathrm{Id}$, degree $n = 1$, and $\lambda = 2$,
$\Psi_\xi = 2 \cdot \mathrm{Id}$ uniquely balances boundary-matching and log-determinant
regularization (`fdHarmonicRegLoss < 0`) to solve `IsFDHarmonicExtension`. -/
theorem isFDHarmonicExtension_compass_witness (g : CollocationGrid 1 2) :
    IsFDHarmonicExtension g 2 compassSample2D id (fun x ↦ (2 : ℝ) • x) ∧
      fdHarmonicRegLoss 2 compassSample2D (fun x ↦ (2 : ℝ) • x) = -(2 * Real.log 4) := by
  let Ψstar : Euc 2 → Euc 2 := fun x ↦ (2 : ℝ) • x
  have hΨstar_mem : Ψstar ∈ vecPolySpace 1 2 :=
    mem_vecPolySpace_iff.mpr fun i ↦
      show (2 : ℝ) • (fun x : Euc 2 ↦ x i) ∈ polySpace 1 2 from
        (polySpace 1 2).smul_mem 2 (coord_mem_polySpace le_rfl i)
  have hΨstar_fd (x : Euc 2) : fderiv ℝ Ψstar x = (2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2) :=
    ((hasFDerivAt_id x).const_smul (2 : ℝ)).fderiv
  have hΨstar_det (x : Euc 2) :
      LinearMap.det (fderiv ℝ Ψstar x).toLinearMap = (4 : ℝ) := by
    rw [hΨstar_fd x, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hreg_star : fdHarmonicRegLoss 2 compassSample2D Ψstar = -(2 * Real.log 4) := by
    rw [fdHarmonicRegLoss_def]
    simp_rw [hΨstar_det, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num; ring
  refine ⟨⟨by norm_num, ⟨hΨstar_mem, fun k ↦ by rw [hΨstar_det]; norm_num⟩, fun Ψ hΨadm ↦ ?_⟩,
    hreg_star⟩
  have hlap_star : fdHarmonicLaplacianLoss g Ψstar = 0 := by
    rw [fdHarmonicLaplacianLoss_def]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hcoord (i : Fin 2) : Δ (fun y ↦ Ψstar y i) (g.gridPt α) = 0 := by
      have hfd (y : Euc 2) :
          fderiv ℝ (fun z : Euc 2 ↦ Ψstar z i) y =
            (2 : ℝ) • (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ) := by
        exact ((EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).hasFDerivAt.const_smul 2).fderiv
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
        (by rw [funext hfd]; exact differentiableAt_const _)]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hfd]
    simp [hcoord]
  have hbd_star : fdHarmonicBoundaryLoss compassSample2D id Ψstar = 1 := by
    rw [fdHarmonicBoundaryLoss_eq_norm_sq, Fin.sum_univ_four]
    simp only [Ψstar, id_eq, compassSample2D, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hns (u : Euc 2) : ‖(2 : ℝ) • u - u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [show (2 : ℝ) • u - u = u by module, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hns]
    norm_num
  have hlap_le : fdHarmonicLaplacianLoss g Ψstar ≤ fdHarmonicLaplacianLoss g Ψ := by
    rw [hlap_star]; exact fdHarmonicLaplacianLoss_nonneg g Ψ
  obtain ⟨a₀, b₀₀, b₀₁, c₀, h0⟩ := polySpace_degree_one_euc2_bilinear (hΨadm.1 0)
  obtain ⟨a₁, b₁₀, b₁₁, c₁, h1⟩ := polySpace_degree_one_euc2_bilinear (hΨadm.1 1)
  have hbd_Ψ : fdHarmonicBoundaryLoss compassSample2D id Ψ =
      a₀ ^ 2 + a₁ ^ 2 +
        (1 / 2 : ℝ) * ((b₀₀ - 1) ^ 2 + (b₁₁ - 1) ^ 2 + b₀₁ ^ 2 + b₁₀ ^ 2) := by
    rw [fdHarmonicBoundaryLoss_def, Fin.sum_univ_four]
    simp only [id_eq, Fin.sum_univ_two, h0, h1, compassSample2D, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, PiLp.toLp_apply]
    norm_num; ring
  let D : ℝ := b₀₀ * b₁₁ - b₀₁ * b₁₀
  let u : ℝ := b₀₀ * c₁ - b₁₀ * c₀
  let v : ℝ := c₀ * b₁₁ - c₁ * b₀₁
  have hd0 : LinearMap.det (fderiv ℝ Ψ (compassSample2D 0)).toLinearMap = D + u := by
    rw [det_fderiv_euc2_bilinear h0 h1]
    simp [compassSample2D, D, u]; ring
  have hd1 : LinearMap.det (fderiv ℝ Ψ (compassSample2D 1)).toLinearMap = D - u := by
    rw [det_fderiv_euc2_bilinear h0 h1]
    simp [compassSample2D, D, u]; ring
  have hd2 : LinearMap.det (fderiv ℝ Ψ (compassSample2D 2)).toLinearMap = D + v := by
    rw [det_fderiv_euc2_bilinear h0 h1]
    simp [compassSample2D, D, v]; ring
  have hd3 : LinearMap.det (fderiv ℝ Ψ (compassSample2D 3)).toLinearMap = D - v := by
    rw [det_fderiv_euc2_bilinear h0 h1]
    simp [compassSample2D, D, v]; ring
  have hp0 : 0 < D + u := hd0 ▸ hΨadm.2 0
  have hp1 : 0 < D - u := hd1 ▸ hΨadm.2 1
  have hp2 : 0 < D + v := hd2 ▸ hΨadm.2 2
  have hp3 : 0 < D - v := hd3 ▸ hΨadm.2 3
  have hD_pos : 0 < D := by linarith
  have hdu_pos : 0 < (D + u) * (D - u) := mul_pos hp0 hp1
  have hdv_pos : 0 < (D + v) * (D - v) := mul_pos hp2 hp3
  have hlog_sum :
      ∑ k : Fin 4, Real.log (LinearMap.det (fderiv ℝ Ψ (compassSample2D k)).toLinearMap) ≤
        4 * Real.log D := by
    rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3, ← Real.log_mul hp0.ne' hp1.ne', add_assoc,
      ← Real.log_mul hp2.ne' hp3.ne', ← Real.log_mul hdu_pos.ne' hdv_pos.ne']
    have hprod_le : (D + u) * (D - u) * ((D + v) * (D - v)) ≤ D ^ 4 := by
      have h1' : (D + u) * (D - u) ≤ D ^ 2 := by nlinarith [sq_nonneg u]
      have h2' : (D + v) * (D - v) ≤ D ^ 2 := by nlinarith [sq_nonneg v]
      calc (D + u) * (D - u) * ((D + v) * (D - v))
          ≤ D ^ 2 * D ^ 2 := mul_le_mul h1' h2' hdv_pos.le (sq_nonneg D)
        _ = D ^ 4 := by ring
    calc Real.log ((D + u) * (D - u) * ((D + v) * (D - v)))
        ≤ Real.log (D ^ 4) := Real.log_le_log (mul_pos hdu_pos hdv_pos) hprod_le
      _ = 4 * Real.log D := by rw [Real.log_pow]; norm_num
  have hlog_tan : Real.log D ≤ Real.log 4 + (D / 4 - 1) := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hD_pos (by norm_num : (0 : ℝ) < 4))
    rw [Real.log_div hD_pos.ne' (by norm_num)] at hle
    linarith
  have hreg_Ψ : -(2 * Real.log 4) - (D / 2 - 2) ≤ fdHarmonicRegLoss 2 compassSample2D Ψ := by
    rw [fdHarmonicRegLoss_def]; norm_num; linarith
  have hsos : 1 ≤ a₀ ^ 2 + a₁ ^ 2 +
      (1 / 2 : ℝ) * ((b₀₀ - 1) ^ 2 + (b₁₁ - 1) ^ 2 + b₀₁ ^ 2 + b₁₀ ^ 2) - (D / 2 - 2) := by
    dsimp [D]
    nlinarith [sq_nonneg a₀, sq_nonneg a₁, sq_nonneg (b₀₀ - b₁₁), sq_nonneg (b₀₀ - 2),
      sq_nonneg (b₁₁ - 2), sq_nonneg (b₀₁ + b₁₀), sq_nonneg b₀₁, sq_nonneg b₁₀]
  rw [fdHarmonicTotalLoss_def, fdHarmonicTotalLoss_def, hbd_star, hreg_star, hbd_Ψ]
  linarith

end Papers.arxiv_2608_02306
