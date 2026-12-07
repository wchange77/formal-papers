module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2608_05839.DiscreteFourier

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.Monomial

/-!
# Spectral Convolutional Layers, ReLU Band-Limit Failure, and Conversion Formulas

Formalization of Subsection 3.1.2 (`\eqref{aa_eq:spectralConvolution}`–`\eqref{aa_eq:fnoconvlayer}`)
and the spectral-spatial conversion / identity obstruction results of Subsection 3.1.3
(`\label{aa_cor:conversion}` and lines 416–420) of Auras, Burger, Kabri, Moeller, and
Schopf-Kuester (`arXiv:2608.05839v1`):

1. **Spectral convolutional layer (`\eqref{aa_eq:spectralConvolution}`)**: `spectralConv` with
   periodicity (`spectralConv_periodic`), linearity, and excess-mode truncation for `m > n`
   (`spectralConv_eq_spectralConv_min`).
2. **Exact trigonometric-polynomial convolution**:
   `sampleTorusGrid_torusConv_trigPoly2D_eq_spectralConv`,
   `trigInterp_spectralConv_trigPoly2D_eq_torusConv`,
   `trigInterp_spectralConv_equivariant`, and an explicit `m = 1, n = 2` counterexample
   refuting the literal misprint `\mathcal{F}^{-1}(\hat{\kappa} \mathrm{\hat{\ast}} u^n)`
   at `main.tex` line 366.
3. **Multi-channel spectral convolutional blocks (`\eqref{aa_eq:fnoconvlayer}`) and ReLU
   band-limit failure**: `multiChannelSpectralConv`, `spectralConvBlock`,
   `spectralConvBlockReal`, non-differentiability of `NeuralNetwork.relu ∘ cos` at `(1/4, 0)`
   (showing `NeuralNetwork.relu` does not preserve trigonometric polynomials), and failure of
   `trigInterp 3` vs `trigInterp 4` equivariance after `NeuralNetwork.relu`.
4. **Spatial-to-spectral and spectral-to-spatial conversion**:
   `discConvCirc_eq_spectralConv_dft2D` and `spectralConv_eq_discConvCirc_idft2D` (with
   zero-padding `zeroPadGrid m κHat` off `[m]^2`, plus an `m = 1, n = 2` counterexample refuting
   the unpadded misprint at `main.tex` line 396).
5. **Identity-approximation obstruction**: `spectralConv_ones_self` and
   `exists_not_spectralConv_eq_circPadGrid_of_lt` for `m < n`.

## Formalization Notes

* In Corollary `\label{aa_cor:exacttrigoconv}` (`main.tex` line 366), the display formula writes
  $(\kappa * u)^n = \mathcal{F}^{-1}(\hat{\kappa} \mathrm{\hat{\ast}} u^n)$ with a redundant
  outer $\mathcal{F}^{-1}$ even though $\hat{\kappa} \mathrm{\hat{\ast}} u^n$ already applies
  $\mathcal{F}^{-1}$ in `\eqref{aa_eq:spectralConvolution}`; for $m = 1, n = 2$ and constant
  polynomials $1$, the misprinted right-hand side evaluates to $4 \neq 1$.
* In Corollary `\label{aa_cor:conversion}` (`main.tex` line 396), the zero-padding definition
  for $\hat{\kappa}^n$ writes $\hat{\kappa}_k^n := \hat{\kappa}_k$ for $k \in [n]^2 \setminus
  [m]^2$ instead of $0$; for $m = 1, n = 2$ and $\hat{\kappa} \equiv 1$, omitting the
  zero-padding outside $[m]^2$ yields $0 \neq 1/4$ at $j = (-1, 0)$.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2608_05839

/-! ### 1. Spectral Convolutional Layer (`\eqref{aa_eq:spectralConvolution}`) -/

section SpectralConvolution

/-- Spectral convolutional layer (`\eqref{aa_eq:spectralConvolution}`): for a spectral kernel
`κHat` on `[m]^2` and an input `u` on `[n]^2`, zero-pads `κHat` outside `[m]^2`, multiplies
pointwise against `dft2D n u` on `[n]^2`, and applies `idft2D n`. -/
noncomputable def spectralConv (m n : ℕ) (κHat u : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) : ℂ :=
  idft2D n (fun k ↦ zeroPadGrid m κHat k * dft2D n u k) j

theorem spectralConv_def (m n : ℕ) (κHat u : (ℤ × ℤ) → ℂ) :
    spectralConv m n κHat u =
      fun j ↦ idft2D n (fun k ↦ zeroPadGrid m κHat k * dft2D n u k) j := by rfl

@[simp, grind =] theorem spectralConv_apply (m n : ℕ) (κHat u : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) :
    spectralConv m n κHat u j =
      idft2D n (fun k ↦ zeroPadGrid m κHat k * dft2D n u k) j := by rfl

/-- `(n, n)`-periodicity of `spectralConv`. -/
theorem spectralConv_periodic {m n : ℕ} (hn : n ≠ 0) (κHat u : (ℤ × ℤ) → ℂ) (j a : ℤ × ℤ) :
    spectralConv m n κHat u (j.1 + a.1 * n, j.2 + a.2 * n) = spectralConv m n κHat u j := by
  rw [spectralConv_apply, spectralConv_apply, idft2D_periodic hn]

@[simp] theorem spectralConv_zero_left (m n : ℕ) (u : (ℤ × ℤ) → ℂ) :
    spectralConv m n 0 u = 0 := by ext j; simp [spectralConv_apply]

@[simp] theorem spectralConv_zero_right (m n : ℕ) (κHat : (ℤ × ℤ) → ℂ) :
    spectralConv m n κHat 0 = 0 := by ext j; simp [spectralConv_apply]

@[simp] theorem spectralConv_zero_kernel (n : ℕ) (κHat u : (ℤ × ℤ) → ℂ) :
    spectralConv 0 n κHat u = 0 := by ext j; simp [spectralConv_apply]

theorem spectralConv_add_left (m n : ℕ) (κHat₁ κHat₂ u : (ℤ × ℤ) → ℂ) :
    spectralConv m n (κHat₁ + κHat₂) u =
      spectralConv m n κHat₁ u + spectralConv m n κHat₂ u := by
  ext j
  simp only [Pi.add_apply, spectralConv_apply, idft2D_apply, zeroPadGrid_add, add_mul,
    Finset.sum_add_distrib]

theorem spectralConv_add_right (m n : ℕ) (κHat u₁ u₂ : (ℤ × ℤ) → ℂ) :
    spectralConv m n κHat (u₁ + u₂) =
      spectralConv m n κHat u₁ + spectralConv m n κHat u₂ := by
  ext j
  simp only [Pi.add_apply, spectralConv_apply, idft2D_apply, dft2D_apply, Finset.mul_sum,
    add_mul, Finset.sum_add_distrib, mul_add]

theorem spectralConv_smul_left (m n : ℕ) (c : ℂ) (κHat u : (ℤ × ℤ) → ℂ) :
    spectralConv m n (c • κHat) u = c • spectralConv m n κHat u := by
  ext j
  simp only [Pi.smul_apply, spectralConv_apply, idft2D_apply, zeroPadGrid_smul, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]

theorem spectralConv_smul_right (m n : ℕ) (c : ℂ) (κHat u : (ℤ × ℤ) → ℂ) :
    spectralConv m n κHat (c • u) = c • spectralConv m n κHat u := by
  ext j
  simp only [Pi.smul_apply, spectralConv_apply, idft2D_apply, dft2D_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ i ∈ centeredBoxFinset n,
      zeroPadGrid m κHat k * (1 / (n : ℂ) ^ 2 * (c * u i *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((i.1 : ℂ) / n) * k.1 + ((i.2 : ℂ) / n) * k.2)))) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) =
      c * (zeroPadGrid m κHat k * (1 / (n : ℂ) ^ 2 * (u i *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((i.1 : ℂ) / n) * k.1 + ((i.2 : ℂ) / n) * k.2)))) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2))) :=
    fun i _ ↦ by ring
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- When `m > n`, excess modes of `κHat` outside `[n]^2` are ignored, so `spectralConv m n`
agrees with `spectralConv (min m n) n`. -/
theorem spectralConv_eq_spectralConv_min (m n : ℕ) (κHat u : (ℤ × ℤ) → ℂ) :
    spectralConv m n κHat u = spectralConv (min m n) n κHat u := by
  ext j
  rw [spectralConv_apply, spectralConv_apply, idft2D_apply, idft2D_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := (mem_centeredBoxFinset n k).mp hk
  rw [mem_centeredIndexFinset, mem_centeredIndexFinset] at hk'
  have hiff : k ∈ centeredBoxFinset (min m n) ↔ k ∈ centeredBoxFinset m := by
    rw [mem_centeredBoxFinset, mem_centeredBoxFinset, mem_centeredIndexFinset,
      mem_centeredIndexFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    omega
  by_cases hkm : k ∈ centeredBoxFinset m
  · rw [zeroPadGrid_of_mem m κHat hkm, zeroPadGrid_of_mem (min m n) κHat (hiff.mpr hkm)]
  · rw [zeroPadGrid_of_notMem m κHat hkm,
      zeroPadGrid_of_notMem (min m n) κHat (mt hiff.mp hkm)]

/-- Discrete Fourier transform of `spectralConv m n κHat u` on `[n]^2`. -/
theorem dft2D_spectralConv_of_mem {m n : ℕ} (hn : 0 < n) (κHat u : (ℤ × ℤ) → ℂ)
    {k : ℤ × ℤ} (hk : k ∈ centeredBoxFinset n) :
    dft2D n (spectralConv m n κHat u) k = zeroPadGrid m κHat k * dft2D n u k := by
  rw [spectralConv_def, dft2D_idft2D_of_mem hn _ hk]

end SpectralConvolution

/-! ### 2. Exact Trigonometric-Polynomial Convolution -/

section ExactTrigConv

/-- Spectral convolution of a degree-`m` trigonometric polynomial (`m ≤ n`) evaluates on the
grid to the degree-`m` trigonometric polynomial with product coefficients `κHat * uHat`. -/
theorem spectralConv_sampleTorusGrid_trigPoly2D {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n)
    (κHat uHat : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) :
    spectralConv m n κHat (sampleTorusGrid (trigPoly2D m uHat) n) j =
      trigPoly2D m (fun k ↦ κHat k * uHat k) (gridTorusPoint n j) := by
  rw [spectralConv_apply, idft2D_apply, trigPoly2D_gridTorusPoint,
    ← Finset.sum_subset (centeredBoxFinset_mono hmn)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ∈ centeredBoxFinset n := centeredBoxFinset_mono hmn hk
    rw [zeroPadGrid_of_mem m κHat hk, exact_dft_trigPoly2D hmn hn uHat hkn,
      ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  · intro k _ hkm
    rw [zeroPadGrid_of_notMem m κHat hkm]; simp

/-- Repaired Corollary `\label{aa_cor:exacttrigoconv}` (grid-point form): for `m ≤ n`, `0 < n`,
and trigonometric polynomials `κ = trigPoly2D m κHat`, `u = trigPoly2D m uHat`, sampling the
continuous torus convolution `torusConv κ u` on the resolution-`n` grid equals
`spectralConv m n κHat (sampleTorusGrid u n)`. -/
theorem sampleTorusGrid_torusConv_trigPoly2D_eq_spectralConv {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n)
    (κHat uHat : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) :
    sampleTorusGrid (torusConv (trigPoly2D m κHat) (trigPoly2D m uHat)) n j =
      spectralConv m n κHat (sampleTorusGrid (trigPoly2D m uHat) n) j := by
  rw [sampleTorusGrid_apply, torusConv_trigPoly2D,
    spectralConv_sampleTorusGrid_trigPoly2D hmn hn κHat uHat j]

/-- Function-level form of `sampleTorusGrid_torusConv_trigPoly2D_eq_spectralConv`. -/
theorem sampleTorusGrid_torusConv_trigPoly2D_eq_spectralConv_fn {m n : ℕ} (hmn : m ≤ n)
    (hn : 0 < n) (κHat uHat : (ℤ × ℤ) → ℂ) :
    sampleTorusGrid (torusConv (trigPoly2D m κHat) (trigPoly2D m uHat)) n =
      spectralConv m n κHat (sampleTorusGrid (trigPoly2D m uHat) n) :=
  funext (sampleTorusGrid_torusConv_trigPoly2D_eq_spectralConv hmn hn κHat uHat)

/-- Trigonometric interpolation of `spectralConv m n κHat (sampleTorusGrid (trigPoly2D m uHat) n)`
recovers the continuous torus convolution `torusConv (trigPoly2D m κHat) (trigPoly2D m uHat)`
for every resolution `n ≥ m`. -/
theorem trigInterp_spectralConv_trigPoly2D_eq_torusConv {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n)
    (κHat uHat : (ℤ × ℤ) → ℂ) (x : UnitAddTorus (Fin 2)) :
    trigInterp n (spectralConv m n κHat (sampleTorusGrid (trigPoly2D m uHat) n)) x =
      torusConv (trigPoly2D m κHat) (trigPoly2D m uHat) x := by
  rw [← sampleTorusGrid_torusConv_trigPoly2D_eq_spectralConv_fn hmn hn κHat uHat]
  have hconv : torusConv (trigPoly2D m κHat) (trigPoly2D m uHat) =
      trigPoly2D m (fun k ↦ κHat k * uHat k) :=
    funext (torusConv_trigPoly2D m κHat uHat)
  rw [hconv, trigInterp_trigPoly2D_eq hmn hn]

/-- Resolution equivariance of `spectralConv` with respect to trigonometric interpolation across
any two grids of resolution `n₁, n₂ ≥ m`. -/
theorem trigInterp_spectralConv_equivariant {m n₁ n₂ : ℕ} (hmn₁ : m ≤ n₁) (hn₁ : 0 < n₁)
    (hmn₂ : m ≤ n₂) (hn₂ : 0 < n₂) (κHat uHat : (ℤ × ℤ) → ℂ) (x : UnitAddTorus (Fin 2)) :
    trigInterp n₁ (spectralConv m n₁ κHat (sampleTorusGrid (trigPoly2D m uHat) n₁)) x =
      trigInterp n₂ (spectralConv m n₂ κHat (sampleTorusGrid (trigPoly2D m uHat) n₂)) x := by
  rw [trigInterp_spectralConv_trigPoly2D_eq_torusConv hmn₁ hn₁,
    trigInterp_spectralConv_trigPoly2D_eq_torusConv hmn₂ hn₂]

/-- Counterexample refuting the literal misprint
`(\kappa * u)^n = \mathcal{F}^{-1}(\hat{\kappa} \mathrm{\hat{\ast}} u^n)` in `main.tex`
line 366: for `m = 1, n = 2` and constant trigonometric polynomials `1`, the extra outer
`idft2D 2` evaluates at `(0, 0)` to `4`, whereas `(κ * u)^2 (0, 0) = 1`. -/
theorem exacttrigoconv_misprint_counterexample :
    let κHat : (ℤ × ℤ) → ℂ := fun _ ↦ 1
    let uHat : (ℤ × ℤ) → ℂ := fun _ ↦ 1
    idft2D 2 (spectralConv 1 2 κHat (sampleTorusGrid (trigPoly2D 1 uHat) 2)) (0, 0) = 4 ∧
      sampleTorusGrid (torusConv (trigPoly2D 1 κHat) (trigPoly2D 1 uHat)) 2 (0, 0) = 1 ∧
      (4 : ℂ) ≠ 1 := by
  dsimp only
  have hbox1 : centeredBoxFinset 1 = {((0 : ℤ), (0 : ℤ))} := by
    ext j; rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset,
      Finset.mem_singleton, Prod.ext_iff]; omega
  have hsc : spectralConv 1 2 (fun _ ↦ 1)
      (sampleTorusGrid (trigPoly2D 1 (fun _ ↦ 1)) 2) = fun _ ↦ 1 := by
    ext j
    rw [spectralConv_sampleTorusGrid_trigPoly2D (by omega) (by norm_num),
      trigPoly2D_apply, hbox1, Finset.sum_singleton, mFourier_torusMode_gridTorusPoint]
    simp
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hsc, idft2D_apply]; simp [card_centeredBoxFinset]
  · rw [sampleTorusGrid_torusConv_trigPoly2D_eq_spectralConv (by omega) (by norm_num), hsc]

end ExactTrigConv

/-! ### 3. Multi-Channel Spectral Blocks (`\eqref{aa_eq:fnoconvlayer}`) & ReLU Failure -/

section MultiChannelAndReLU

/-- Multi-channel spectral convolutional layer (`\eqref{aa_eq:fnoconvlayer}`):
`((κHat \hat{*} u)_c)_j = ∑ d : Fin cIn, spectralConv m n (κHat c d) (u d) j`. -/
noncomputable def multiChannelSpectralConv {cOut cIn : ℕ} (m n : ℕ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    Fin cOut → (ℤ × ℤ) → ℂ :=
  fun c j ↦ ∑ d : Fin cIn, spectralConv m n (κHat c d) (u d) j

theorem multiChannelSpectralConv_def {cOut cIn : ℕ} (m n : ℕ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    multiChannelSpectralConv m n κHat u =
      fun c j ↦ ∑ d : Fin cIn, spectralConv m n (κHat c d) (u d) j := by rfl

@[simp, grind =] theorem multiChannelSpectralConv_apply {cOut cIn : ℕ} (m n : ℕ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ)
    (c : Fin cOut) (j : ℤ × ℤ) :
    multiChannelSpectralConv m n κHat u c j =
      ∑ d : Fin cIn, spectralConv m n (κHat c d) (u d) j := by rfl

theorem multiChannelSpectralConv_periodic {cOut cIn : ℕ} {m n : ℕ} (hn : n ≠ 0)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ)
    (c : Fin cOut) (j a : ℤ × ℤ) :
    multiChannelSpectralConv m n κHat u c (j.1 + a.1 * n, j.2 + a.2 * n) =
      multiChannelSpectralConv m n κHat u c j := by
  simp only [multiChannelSpectralConv_apply, spectralConv_periodic hn]

@[simp] theorem multiChannelSpectralConv_zero_left {cOut cIn : ℕ} (m n : ℕ)
    (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    multiChannelSpectralConv (cOut := cOut) m n 0 u = 0 := by ext c j; simp

@[simp] theorem multiChannelSpectralConv_zero_right {cOut cIn : ℕ} (m n : ℕ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) :
    multiChannelSpectralConv m n κHat 0 = 0 := by ext c j; simp

theorem multiChannelSpectralConv_add_left {cOut cIn : ℕ} (m n : ℕ)
    (κHat₁ κHat₂ : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    multiChannelSpectralConv m n (κHat₁ + κHat₂) u =
      multiChannelSpectralConv m n κHat₁ u + multiChannelSpectralConv m n κHat₂ u := by
  ext c j
  simp only [Pi.add_apply, multiChannelSpectralConv_apply, spectralConv_add_left,
    Finset.sum_add_distrib]

theorem multiChannelSpectralConv_add_right {cOut cIn : ℕ} (m n : ℕ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u₁ u₂ : Fin cIn → (ℤ × ℤ) → ℂ) :
    multiChannelSpectralConv m n κHat (u₁ + u₂) =
      multiChannelSpectralConv m n κHat u₁ + multiChannelSpectralConv m n κHat u₂ := by
  ext c j
  simp only [Pi.add_apply, multiChannelSpectralConv_apply, spectralConv_add_right,
    Finset.sum_add_distrib]

theorem multiChannelSpectralConv_smul_left {cOut cIn : ℕ} (m n : ℕ) (r : ℂ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    multiChannelSpectralConv m n (r • κHat) u = r • multiChannelSpectralConv m n κHat u := by
  ext c j
  simp only [Pi.smul_apply, multiChannelSpectralConv_apply, spectralConv_smul_left,
    Finset.smul_sum]

theorem multiChannelSpectralConv_smul_right {cOut cIn : ℕ} (m n : ℕ) (r : ℂ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    multiChannelSpectralConv m n κHat (r • u) = r • multiChannelSpectralConv m n κHat u := by
  ext c j
  simp only [Pi.smul_apply, multiChannelSpectralConv_apply, spectralConv_smul_right,
    Finset.smul_sum]

/-- Multi-channel spectral convolutional block
`S_{\hat{\kappa}}(u) = \sigma(\hat{\kappa} \hat{*} u)` (`\eqref{aa_eq:fnoconvlayer}`) with
complex activation `σ : ℂ → ℂ`. -/
noncomputable def spectralConvBlock {cOut cIn : ℕ} (m n : ℕ) (σ : ℂ → ℂ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    Fin cOut → (ℤ × ℤ) → ℂ :=
  fun c j ↦ σ (multiChannelSpectralConv m n κHat u c j)

theorem spectralConvBlock_def {cOut cIn : ℕ} (m n : ℕ) (σ : ℂ → ℂ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    spectralConvBlock m n σ κHat u =
      fun c j ↦ σ (multiChannelSpectralConv m n κHat u c j) := by rfl

@[simp, grind =] theorem spectralConvBlock_apply {cOut cIn : ℕ} (m n : ℕ) (σ : ℂ → ℂ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ)
    (c : Fin cOut) (j : ℤ × ℤ) :
    spectralConvBlock m n σ κHat u c j = σ (multiChannelSpectralConv m n κHat u c j) := by rfl

theorem spectralConvBlock_periodic {cOut cIn : ℕ} {m n : ℕ} (hn : n ≠ 0) (σ : ℂ → ℂ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ)
    (c : Fin cOut) (j a : ℤ × ℤ) :
    spectralConvBlock m n σ κHat u c (j.1 + a.1 * n, j.2 + a.2 * n) =
      spectralConvBlock m n σ κHat u c j := by
  simp only [spectralConvBlock_apply, multiChannelSpectralConv_periodic hn]

@[simp] theorem spectralConvBlock_id {cOut cIn : ℕ} (m n : ℕ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    spectralConvBlock m n id κHat u = multiChannelSpectralConv m n κHat u := by rfl

/-- Multi-channel spectral convolutional block with real activation `σ : ℝ → ℝ` applied to the
real part of the spectral convolution (`\eqref{aa_eq:fnoconvlayer}`, line 370). -/
noncomputable def spectralConvBlockReal {cOut cIn : ℕ} (m n : ℕ) (σ : ℝ → ℝ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    Fin cOut → (ℤ × ℤ) → ℝ :=
  fun c j ↦ σ (multiChannelSpectralConv m n κHat u c j).re

theorem spectralConvBlockReal_def {cOut cIn : ℕ} (m n : ℕ) (σ : ℝ → ℝ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ) :
    spectralConvBlockReal m n σ κHat u =
      fun c j ↦ σ (multiChannelSpectralConv m n κHat u c j).re := by rfl

@[simp, grind =] theorem spectralConvBlockReal_apply {cOut cIn : ℕ} (m n : ℕ) (σ : ℝ → ℝ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ)
    (c : Fin cOut) (j : ℤ × ℤ) :
    spectralConvBlockReal m n σ κHat u c j =
      σ (multiChannelSpectralConv m n κHat u c j).re := by rfl

theorem spectralConvBlockReal_periodic {cOut cIn : ℕ} {m n : ℕ} (hn : n ≠ 0) (σ : ℝ → ℝ)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (u : Fin cIn → (ℤ × ℤ) → ℂ)
    (c : Fin cOut) (j a : ℤ × ℤ) :
    spectralConvBlockReal m n σ κHat u c (j.1 + a.1 * n, j.2 + a.2 * n) =
      spectralConvBlockReal m n σ κHat u c j := by
  simp only [spectralConvBlockReal_apply, multiChannelSpectralConv_periodic hn]

/-- Spectral coefficients of the fundamental cosine mode `cos(2π x₀)` on `[3]^2`. -/
noncomputable def cosModeCoeff : (ℤ × ℤ) → ℂ :=
  fun k ↦ if k = (1, 0) ∨ k = (-1, 0) then (1 / 2 : ℂ) else 0

private lemma mFourier_torusMode_toTorus2D (k : ℤ × ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    UnitAddTorus.mFourier (torusMode k) (toTorus2D x) =
      Complex.exp (2 * Real.pi * Complex.I * ((x 0 : ℂ) * k.1 + (x 1 : ℂ) * k.2)) := by
  rw [toTorus2D_def, TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1; simp [Fin.sum_univ_two]; ring

private lemma half_exp_neg_add_exp_re (t : ℝ) :
    ((1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * t) +
      (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)).re =
      Real.cos (2 * Real.pi * t) := by
  have h1 : Complex.exp (2 * Real.pi * Complex.I * t) =
      Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by congr 1; push_cast; ring
  have h2 : Complex.exp (-2 * Real.pi * Complex.I * t) =
      Complex.exp ((-(2 * Real.pi * t) : ℝ) * Complex.I) := by congr 1; push_cast; ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg]
  simp only [one_div, Complex.add_re, Complex.mul_re, Complex.inv_re, Complex.re_ofNat,
    Complex.normSq_ofNat, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, zero_mul]
  ring

/-- The degree-`3` trigonometric polynomial with coefficients `cosModeCoeff` has real part
`cos(2π x₀)`. -/
theorem trigPoly2D_three_cosModeCoeff_toTorus2D_re (x : EuclideanSpace ℝ (Fin 2)) :
    (trigPoly2D 3 cosModeCoeff (toTorus2D x)).re = Real.cos (2 * Real.pi * x 0) := by
  rw [trigPoly2D_apply]
  have hsub : ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)) ⊆ centeredBoxFinset 3 := by
    intro k hk
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by decide), mFourier_torusMode_toTorus2D, mFourier_torusMode_toTorus2D]
    have hc1 : cosModeCoeff (1, 0) = 1 / 2 := by simp [cosModeCoeff]
    have hcm1 : cosModeCoeff (-1, 0) = 1 / 2 := by simp [cosModeCoeff]
    rw [hc1, hcm1]
    have hclean : (1 / 2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((x 0 : ℂ) * (1 : ℤ) + (x 1 : ℂ) * (0 : ℤ))) +
        (1 / 2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((x 0 : ℂ) * (-1 : ℤ) + (x 1 : ℂ) * (0 : ℤ))) =
        (1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x 0 : ℝ)) +
          (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x 0 : ℝ)) := by
      rw [add_comm]; congr 2 <;> congr 1 <;> push_cast <;> ring
    rw [hclean, half_exp_neg_add_exp_re]
  · intro k _ hk
    have h0 : cosModeCoeff k = 0 := by
      simp only [cosModeCoeff]; rw [Finset.mem_insert, Finset.mem_singleton] at hk
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hk)
    rw [h0, zero_mul]

/-- Every trigonometric polynomial `x ↦ (trigPoly2D M d (toTorus2D x)).re` is differentiable
everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiable_trigPoly2D_toTorus2D_re (M : ℕ) (d : (ℤ × ℤ) → ℂ) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (trigPoly2D M d (toTorus2D x)).re) := by
  have hcoord : ∀ i : Fin 2, Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i : ℂ)) :=
    fun i ↦ Complex.ofRealCLM.differentiable.comp
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).differentiable)
  have hmode : ∀ k : ℤ × ℤ, Differentiable ℝ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (d k * UnitAddTorus.mFourier (torusMode k) (toTorus2D x)).re) := by
    intro k
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        d k * UnitAddTorus.mFourier (torusMode k) (toTorus2D x)) =
        fun x ↦ d k * Complex.exp (2 * Real.pi * Complex.I *
          ((x 0 : ℂ) * (k.1 : ℂ) + (x 1 : ℂ) * (k.2 : ℂ))) := by
      ext x; rw [mFourier_torusMode_toTorus2D]
    have hdiffC : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        d k * UnitAddTorus.mFourier (torusMode k) (toTorus2D x)) := by
      rw [heq]
      refine ((differentiable_const _).mul (Complex.differentiable_exp.comp ?_))
      exact (differentiable_const _).mul
        (((hcoord 0).mul (differentiable_const _)).add ((hcoord 1).mul (differentiable_const _)))
    exact Complex.reCLM.differentiable.comp hdiffC
  have hsum : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (trigPoly2D M d (toTorus2D x)).re) =
      fun x ↦ ∑ k ∈ centeredBoxFinset M,
        (d k * UnitAddTorus.mFourier (torusMode k) (toTorus2D x)).re := by
    ext x; rw [trigPoly2D_apply, Complex.re_sum]
  rw [hsum]
  exact Differentiable.fun_sum fun k _ ↦ hmode k

/-- Pointwise `NeuralNetwork.relu` applied to `u(x) = cos(2π x₀)` is not differentiable at
`x₀ = (1/4, 0)`, so `NeuralNetwork.relu` does not preserve trigonometric polynomials. -/
theorem not_differentiableAt_relu_cos_quarter :
    ¬ DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        NeuralNetwork.relu (trigPoly2D 3 cosModeCoeff (toTorus2D x)).re)
      (WithLp.toLp 2 ![(1 / 4 : ℝ), 0]) := by
  intro hdiff
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![(1 / 4 : ℝ) + t, 0]
  have hγ : DifferentiableAt ℝ γ 0 := by
    have h0 : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 4 : ℝ) + t) 0 :=
      (differentiableAt_const _).add differentiableAt_id
    have h1 : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0 := differentiableAt_const _
    have hpi : DifferentiableAt ℝ (fun t : ℝ ↦ ![(1 / 4 : ℝ) + t, 0]) 0 :=
      differentiableAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp
      0 hpi
  have hγ0 : γ 0 = WithLp.toLp 2 ![(1 / 4 : ℝ), 0] := by simp [γ]
  have hg_diff : DifferentiableAt ℝ
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦
        NeuralNetwork.relu (trigPoly2D 3 cosModeCoeff (toTorus2D x)).re) ∘ γ) 0 :=
    (hγ0 ▸ hdiff).comp 0 hγ
  let g : ℝ → ℝ := fun t ↦ NeuralNetwork.relu (-Real.sin (2 * Real.pi * t))
  have hg_fn : ((fun x : EuclideanSpace ℝ (Fin 2) ↦
      NeuralNetwork.relu (trigPoly2D 3 cosModeCoeff (toTorus2D x)).re) ∘ γ) = g := by
    ext t
    simp only [Function.comp_apply, g, trigPoly2D_three_cosModeCoeff_toTorus2D_re]
    have hx : γ t 0 = 1 / 4 + t := rfl
    rw [hx, show 2 * Real.pi * (1 / 4 + t) = Real.pi / 2 + 2 * Real.pi * t by ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring_nf
  have hd : HasDerivAt g (deriv g 0) 0 := by rw [← hg_fn]; exact hg_diff.hasDerivAt
  have hg0 : g 0 = 0 := by simp [g, NeuralNetwork.relu_zero]
  let seqPos : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
  have hseqPos_pos : ∀ k : ℕ, 0 < seqPos k := fun k ↦ by positivity
  have hseqPos_lt : ∀ k : ℕ, seqPos k < 1 / 2 := fun k ↦ by
    dsimp [seqPos]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hseqPos_ne : ∀ k : ℕ, seqPos k ≠ 0 := fun k ↦ (hseqPos_pos k).ne'
  have hseqPos_lim : Filter.Tendsto seqPos Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 4 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 4)
    simpa [seqPos, Nat.cast_add] using hcomp
  have hright : deriv g 0 = 0 := by
    have hslope : Filter.Tendsto (fun k : ℕ ↦ slope g 0 (seqPos k))
        Filter.atTop (nhds (deriv g 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseqPos_lim
          (Filter.Eventually.of_forall hseqPos_ne))
    have hzero : (fun k : ℕ ↦ slope g 0 (seqPos k)) = fun _ ↦ 0 := by
      ext k
      have hpos : 0 < Real.sin (2 * Real.pi * seqPos k) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hseqPos_pos k])
          (by nlinarith [Real.pi_pos, hseqPos_lt k])
      have hgk : g (seqPos k) = 0 := NeuralNetwork.relu_eq_zero_of_nonpos (by linarith)
      simp [slope, hg0, hgk]
    rw [hzero] at hslope
    exact tendsto_nhds_unique hslope tendsto_const_nhds
  let seqNeg : ℕ → ℝ := fun k ↦ -seqPos k
  have hseqNeg_ne : ∀ k : ℕ, seqNeg k ≠ 0 := fun k ↦ neg_ne_zero.mpr (hseqPos_ne k)
  have hseqNeg_lim : Filter.Tendsto seqNeg Filter.atTop (nhds 0) := by
    simpa [seqNeg] using hseqPos_lim.neg
  have hleft : deriv g 0 = -2 * Real.pi := by
    have hslope : Filter.Tendsto (fun k : ℕ ↦ slope g 0 (seqNeg k))
        Filter.atTop (nhds (deriv g 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseqNeg_lim
          (Filter.Eventually.of_forall hseqNeg_ne))
    have hsin_d : HasDerivAt (fun t : ℝ ↦ -Real.sin (2 * Real.pi * t)) (-2 * Real.pi) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
      have hcomp := ((Real.hasDerivAt_sin (2 * Real.pi * 0)).comp (0 : ℝ) hlin).fun_neg
      simpa using hcomp
    have hsin_slope : Filter.Tendsto
        (fun k : ℕ ↦ slope (fun t : ℝ ↦ -Real.sin (2 * Real.pi * t)) 0 (seqNeg k))
        Filter.atTop (nhds (-2 * Real.pi)) :=
      (hasDerivAt_iff_tendsto_slope.mp hsin_d).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseqNeg_lim
          (Filter.Eventually.of_forall hseqNeg_ne))
    have heq_slope : (fun k : ℕ ↦ slope g 0 (seqNeg k)) =
        fun k : ℕ ↦ slope (fun t : ℝ ↦ -Real.sin (2 * Real.pi * t)) 0 (seqNeg k) := by
      ext k
      have hpos : 0 < Real.sin (2 * Real.pi * seqPos k) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hseqPos_pos k])
          (by nlinarith [Real.pi_pos, hseqPos_lt k])
      have hsin_neg : Real.sin (2 * Real.pi * seqNeg k) = -Real.sin (2 * Real.pi * seqPos k) := by
        dsimp [seqNeg]; rw [show 2 * Real.pi * -seqPos k = -(2 * Real.pi * seqPos k) by ring,
          Real.sin_neg]
      have hgk : g (seqNeg k) = -Real.sin (2 * Real.pi * seqNeg k) :=
        NeuralNetwork.relu_eq_self_of_nonneg (by linarith)
      simp [slope, hg0, hgk]
    rw [heq_slope] at hslope
    exact tendsto_nhds_unique hslope hsin_slope
  exact Real.pi_ne_zero (by linarith [hright.symm.trans hleft])

/-- Corollary: `NeuralNetwork.relu (cos(2π x₀))` is not equal to any 2D trigonometric polynomial
`trigPoly2D M d` of any degree `M`. -/
theorem relu_cos_not_trigPoly2D (M : ℕ) (d : (ℤ × ℤ) → ℂ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      NeuralNetwork.relu (trigPoly2D 3 cosModeCoeff (toTorus2D x)).re) ≠
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (trigPoly2D M d (toTorus2D x)).re := by
  intro heq
  apply not_differentiableAt_relu_cos_quarter
  rw [heq]
  exact (differentiable_trigPoly2D_toTorus2D_re M d).differentiableAt

private lemma sum_exp_centeredIndexFinset_eq_ite {n : ℕ} (hn : 0 < n) {k₂ : ℤ}
    (hk₂ : k₂ ∈ centeredIndexFinset n) :
    (∑ j₂ ∈ centeredIndexFinset n,
      Complex.exp (-2 * Real.pi * Complex.I * (((j₂ : ℂ) / n) * k₂))) =
      if k₂ = 0 then (n : ℂ) else 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have horth := sum_exp_centeredBoxFinset_sub_eq_ite n (0, 0) (0, k₂)
  rw [centeredBoxFinset_def, Finset.sum_product] at horth
  have hlhs : (∑ x ∈ centeredIndexFinset n, ∑ y ∈ centeredIndexFinset n,
      Complex.exp (2 * Real.pi * Complex.I *
        (((x : ℂ) / n) * ((0 : ℤ) - (0 : ℤ)) + ((y : ℂ) / n) * ((0 : ℤ) - k₂)))) =
      (n : ℂ) * ∑ j₂ ∈ centeredIndexFinset n,
        Complex.exp (-2 * Real.pi * Complex.I * (((j₂ : ℂ) / n) * k₂)) := by
    simp only [Int.cast_zero, sub_self, mul_zero, zero_add, zero_sub, Finset.sum_const,
      card_centeredIndexFinset, nsmul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_; congr 1; ring
  have hmod : (((0 : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n) ∧ ((0 : ℤ) : ZMod n) = (k₂ : ZMod n)) ↔
      k₂ = 0 := by
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    have h0 := congrArg (fun z : ZMod n ↦ ((centeredEquivZMod n).symm z).1) h.symm
    have hzero_mem : (0 : ℤ) ∈ centeredIndexFinset n := zero_mem_centeredIndexFinset hn
    simpa [centeredEquivZMod_symm_intCast_eq_self hk₂,
      centeredEquivZMod_symm_intCast_eq_self hzero_mem] using h0
  rw [hlhs] at horth
  by_cases h : k₂ = 0
  · subst h
    have horth' : (n : ℂ) * ∑ j₂ ∈ centeredIndexFinset n,
        Complex.exp (-2 * Real.pi * Complex.I * (((j₂ : ℂ) / n) * (0 : ℤ))) = (n : ℂ) ^ 2 := by
      simpa [hmod.mpr rfl] using horth
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]
    exact mul_left_cancel₀ hnC (horth'.trans (by ring))
  · have horth' : (n : ℂ) * ∑ j₂ ∈ centeredIndexFinset n,
        Complex.exp (-2 * Real.pi * Complex.I * (((j₂ : ℂ) / n) * k₂)) = 0 := by
      rw [ite_eq_right_iff.mpr (fun hm ↦ absurd (hmod.mp hm) h)] at horth
      exact horth
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    exact (mul_eq_zero.mp horth').resolve_left hnC

private lemma exp_quarter_sum_three :
    Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (-1 : ℤ))) +
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (0 : ℤ))) +
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (1 : ℤ))) = 1 := by
  have hneg : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (-1 : ℤ))) = -Complex.I := by
    rw [show 2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (-1 : ℤ)) =
      (-(Real.pi / 2) : ℝ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg]
  have hpos : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (1 : ℤ))) = Complex.I := by
    rw [show 2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (1 : ℤ)) =
      ((Real.pi / 2 : ℝ) * Complex.I) by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp
  rw [hneg, hpos]; simp

private lemma exp_quarter_sum_four :
    Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (-2 : ℤ))) +
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (-1 : ℤ))) +
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (0 : ℤ))) +
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (1 : ℤ))) = 0 := by
  have hm2 : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (-2 : ℤ))) = -1 := by
    rw [show 2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (-2 : ℤ)) =
      (-(Real.pi) : ℝ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg]
  have hm1 : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (-1 : ℤ))) = -Complex.I := by
    rw [show 2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (-1 : ℤ)) =
      (-(Real.pi / 2) : ℝ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg]
  have hp1 : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (1 : ℤ))) = Complex.I := by
    rw [show 2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * (1 : ℤ)) =
      ((Real.pi / 2 : ℝ) * Complex.I) by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp
  rw [hm2, hm1, hp1]; simp

/-- Failure of trigonometric-interpolation equivariance across resolutions `n₁ = 3` and `n₂ = 4`
after applying `NeuralNetwork.relu` to `cos(2π x₀)` (lines 374–378): at `x₀ = (1/4, 0)`,
`trigInterp 3` evaluates to `1 / 3` whereas `trigInterp 4` evaluates to `0`. -/
theorem relu_not_trigInterp_equivariant :
    let uReLU : UnitAddTorus (Fin 2) → ℂ :=
      fun z ↦ (NeuralNetwork.relu (trigPoly2D 3 cosModeCoeff z).re : ℂ)
    let x₀ : UnitAddTorus (Fin 2) := toTorus2D (WithLp.toLp 2 ![(1 / 4 : ℝ), 0])
    trigInterp 3 (sampleTorusGrid uReLU 3) x₀ = 1 / 3 ∧
      trigInterp 4 (sampleTorusGrid uReLU 4) x₀ = 0 ∧
      trigInterp 3 (sampleTorusGrid uReLU 3) x₀ ≠ trigInterp 4 (sampleTorusGrid uReLU 4) x₀ := by
  dsimp only
  let uReLU : UnitAddTorus (Fin 2) → ℂ :=
    fun z ↦ (NeuralNetwork.relu (trigPoly2D 3 cosModeCoeff z).re : ℂ)
  let x₀ : UnitAddTorus (Fin 2) := toTorus2D (WithLp.toLp 2 ![(1 / 4 : ℝ), 0])
  have hu_grid : ∀ (n : ℕ) (j : ℤ × ℤ), sampleTorusGrid uReLU n j =
      (NeuralNetwork.relu (Real.cos (2 * Real.pi * ((j.1 : ℝ) / n))) : ℂ) := by
    intro n j; rw [sampleTorusGrid_apply]
    simp only [uReLU, gridTorusPoint_def, trigPoly2D_three_cosModeCoeff_toTorus2D_re,
      gridPoint_apply_zero]
  have hcos_23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hidx3 : centeredIndexFinset 3 = {-1, 0, 1} := centeredIndexFinset_three
  have hidx4 : centeredIndexFinset 4 = {-2, -1, 0, 1} := by
    ext a; rw [mem_centeredIndexFinset]; simp; omega
  have hpoly_x0 : ∀ (n : ℕ) (hn : 0 < n) (c : ℂ),
      trigPoly2D n (fun k ↦ if k.2 = 0 then c else 0) x₀ =
        c * ∑ k₁ ∈ centeredIndexFinset n,
          Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * k₁)) := by
    intro n hn c
    rw [trigPoly2D_apply, centeredBoxFinset_def, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    have hterm : ∀ k₂ ∈ centeredIndexFinset n,
        (if (k₁, k₂).2 = 0 then c else 0) * UnitAddTorus.mFourier (torusMode (k₁, k₂)) x₀ =
          if k₂ = 0 then
            c * Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℂ) * k₁)) else 0 := by
      intro k₂ _; by_cases hk₂ : k₂ = 0
      · subst hk₂; simp only [↓reduceIte]
        rw [mFourier_torusMode_toTorus2D]
        dsimp only [x₀]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        congr 2; push_cast; ring
      · simp [hk₂]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (zero_mem_centeredIndexFinset hn) h)]
  have hdft_row0 : ∀ (n : ℕ) (hn : 0 < n),
      (∀ j ∈ centeredBoxFinset n, sampleTorusGrid uReLU n j = if j.1 = 0 then 1 else 0) →
      ∀ k ∈ centeredBoxFinset n, dft2D n (sampleTorusGrid uReLU n) k =
        if k.2 = 0 then (1 / (n : ℂ)) else 0 := by
    intro n hn hrow k hk
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [dft2D_apply, centeredBoxFinset_def, Finset.sum_product]
    have houter : ∀ j₁ ∈ centeredIndexFinset n,
        (∑ j₂ ∈ centeredIndexFinset n, sampleTorusGrid uReLU n (j₁, j₂) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ((((j₁, j₂).1 : ℂ) / n) * k.1 + (((j₁, j₂).2 : ℂ) / n) * k.2))) =
          if j₁ = 0 then ∑ j₂ ∈ centeredIndexFinset n,
            Complex.exp (-2 * Real.pi * Complex.I * (((j₂ : ℂ) / n) * k.2)) else 0 := by
      intro j₁ hj₁
      by_cases hj₁0 : j₁ = 0
      · subst hj₁0; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
        have hmem : ((0 : ℤ), j₂) ∈ centeredBoxFinset n :=
          (mem_centeredBoxFinset n _).mpr ⟨hj₁, hj₂⟩
        rw [hrow _ hmem]; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj₁0)]
        refine Finset.sum_eq_zero fun j₂ hj₂ ↦ ?_
        have hmem : (j₁, j₂) ∈ centeredBoxFinset n :=
          (mem_centeredBoxFinset n _).mpr ⟨hj₁, hj₂⟩
        rw [hrow _ hmem, ite_eq_right_iff.mpr (fun h ↦ absurd h hj₁0), zero_mul]
    rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (zero_mem_centeredIndexFinset hn) h),
      sum_exp_centeredIndexFinset_eq_ite hn ((mem_centeredBoxFinset n k).mp hk).2]
    split_ifs with hk2
    · rw [one_div, one_div, sq, mul_inv, mul_comm (n : ℂ)⁻¹ _, mul_assoc, inv_mul_cancel₀ hnC,
        mul_one]
    · simp
  have hdft3 : ∀ k ∈ centeredBoxFinset 3,
      dft2D 3 (sampleTorusGrid uReLU 3) k = if k.2 = 0 then (1 / 3 : ℂ) else 0 := by
    simpa using hdft_row0 3 (by norm_num) fun j hj ↦ by
      have hj1 : j.1 ∈ ({-1, 0, 1} : Finset ℤ) := by
        rw [← hidx3]; exact ((mem_centeredBoxFinset 3 j).mp hj).1
      rw [hu_grid]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
      rcases hj1 with h | h | h <;> rw [h]
      · rw [show 2 * Real.pi * (((-1 : ℤ) : ℝ) / (3 : ℕ)) = -(2 * Real.pi / 3) by
            push_cast; ring, Real.cos_neg, hcos_23,
          NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num)]
        simp
      · simp [NeuralNetwork.relu_eq_self_of_nonneg]
      · rw [show 2 * Real.pi * (((1 : ℤ) : ℝ) / (3 : ℕ)) = 2 * Real.pi / 3 by
          push_cast; ring, hcos_23, NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num)]
        simp
  have hdft4 : ∀ k ∈ centeredBoxFinset 4,
      dft2D 4 (sampleTorusGrid uReLU 4) k = if k.2 = 0 then (1 / 4 : ℂ) else 0 := by
    simpa using hdft_row0 4 (by norm_num) fun j hj ↦ by
      have hj1 : j.1 ∈ ({-2, -1, 0, 1} : Finset ℤ) := by
        rw [← hidx4]; exact ((mem_centeredBoxFinset 4 j).mp hj).1
      rw [hu_grid]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
      rcases hj1 with h | h | h | h <;> rw [h]
      · rw [show 2 * Real.pi * (((-2 : ℤ) : ℝ) / (4 : ℕ)) = -Real.pi by push_cast; ring,
          Real.cos_neg, Real.cos_pi, NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num)]
        simp
      · rw [show 2 * Real.pi * (((-1 : ℤ) : ℝ) / (4 : ℕ)) = -(Real.pi / 2) by
          push_cast; ring, Real.cos_neg, Real.cos_pi_div_two]
        simp [NeuralNetwork.relu_zero]
      · simp [NeuralNetwork.relu_eq_self_of_nonneg]
      · rw [show 2 * Real.pi * (((1 : ℤ) : ℝ) / (4 : ℕ)) = Real.pi / 2 by push_cast; ring,
          Real.cos_pi_div_two]
        simp [NeuralNetwork.relu_zero]
  have h3 : trigInterp 3 (sampleTorusGrid uReLU 3) x₀ = 1 / 3 := by
    rw [trigInterp_eq_trigPoly2D_dft2D, trigPoly2D_apply]
    have hsum : (∑ k ∈ centeredBoxFinset 3,
        dft2D 3 (sampleTorusGrid uReLU 3) k * UnitAddTorus.mFourier (torusMode k) x₀) =
        trigPoly2D 3 (fun k ↦ if k.2 = 0 then (1 / 3 : ℂ) else 0) x₀ := by
      rw [trigPoly2D_apply]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hdft3 k hk]
    rw [hsum, hpoly_x0 3 (by norm_num), hidx3,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      ← add_assoc, exp_quarter_sum_three, mul_one]
  have h4 : trigInterp 4 (sampleTorusGrid uReLU 4) x₀ = 0 := by
    rw [trigInterp_eq_trigPoly2D_dft2D, trigPoly2D_apply]
    have hsum : (∑ k ∈ centeredBoxFinset 4,
        dft2D 4 (sampleTorusGrid uReLU 4) k * UnitAddTorus.mFourier (torusMode k) x₀) =
        trigPoly2D 4 (fun k ↦ if k.2 = 0 then (1 / 4 : ℂ) else 0) x₀ := by
      rw [trigPoly2D_apply]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hdft4 k hk]
    rw [hsum, hpoly_x0 4 (by norm_num), hidx4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      ← add_assoc, ← add_assoc, exp_quarter_sum_four, mul_zero]
  refine ⟨h3, h4, ?_⟩
  rw [h3, h4]; norm_num

end MultiChannelAndReLU

/-! ### 4. Spatial-to-Spectral and Spectral-to-Spatial Conversion -/

section ConversionCorollary

/-- Zero-padding an `m × m` spatial kernel to `[n]^2` (`m ≤ n`) preserves `discConvCirc`. -/
theorem discConvCirc_eq_discConvCirc_zeroPadGrid {R : Type*} [NonUnitalNonAssocSemiring R]
    {m n : ℕ} (hmn : m ≤ n) [NeZero n] (κ u : (ℤ × ℤ) → R) :
    discConvCirc m n κ u = discConvCirc n n (zeroPadGrid m κ) u := by
  ext i
  rw [discConvCirc_apply, discConvCirc_apply, ← Finset.sum_subset (centeredBoxFinset_mono hmn)]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [zeroPadGrid_of_mem m κ hj]
  · intro j _ hjm; rw [zeroPadGrid_of_notMem m κ hjm, zero_mul]

/-- Corollary `\label{aa_cor:conversion}`, Part 1 (spatial-to-spectral conversion):
for `m ≤ n`, `discConvCirc m n κ u = n^2 • spectralConv n n (dft2D n (zeroPadGrid m κ)) u`. -/
theorem discConvCirc_eq_spectralConv_dft2D {m n : ℕ} (hmn : m ≤ n) [NeZero n]
    (κ u : (ℤ × ℤ) → ℂ) :
    discConvCirc m n κ u = (n : ℂ) ^ 2 • spectralConv n n (dft2D n (zeroPadGrid m κ)) u := by
  have hn : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [discConvCirc_eq_discConvCirc_zeroPadGrid hmn]
  have hconv := discConvCirc_eq_idft2D_mul_dft2D n (zeroPadGrid m κ) u
  ext j
  have hj := congrArg ((n : ℂ) ^ 2 * ·) (congrFun hconv j)
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_one_div_cancel hn, one_mul] at hj ⊢
  have hspec : spectralConv n n (dft2D n (zeroPadGrid m κ)) u j =
      idft2D n (fun k ↦ dft2D n (zeroPadGrid m κ) k * dft2D n u k) j := by
    rw [spectralConv_apply, idft2D_apply, idft2D_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [zeroPadGrid_of_mem n _ hk]
  rw [hspec, ← hj]

/-- Corollary `\label{aa_cor:conversion}`, Part 2 (spectral-to-spatial conversion): unconditionally
for all `m n : ℕ` with `[NeZero n]`,
`spectralConv m n κHat u = (1 / n^2) • discConvCirc n n (idft2D n (zeroPadGrid m κHat)) u`. -/
theorem spectralConv_eq_discConvCirc_idft2D (m n : ℕ) [NeZero n]
    (κHat u : (ℤ × ℤ) → ℂ) :
    spectralConv m n κHat u =
      (1 / (n : ℂ) ^ 2) • discConvCirc n n (idft2D n (zeroPadGrid m κHat)) u := by
  rw [discConvCirc_eq_idft2D_mul_dft2D]
  ext j
  rw [spectralConv_apply, idft2D_apply, idft2D_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [dft2D_idft2D, circPadGrid_of_mem n _ hk]

/-- Counterexample refuting the misprint at `main.tex` line 396 (where `\hat{\kappa}^n` is not
zero-padded on `[n]^2 \setminus [m]^2`): for `m = 1, n = 2`, `κHat ≡ 1`, and a unit impulse `u`
at `(0, 0)`, `spectralConv 1 2 κHat u (-1, 0) = 1 / 4`, whereas omitting zero-padding on `κHat`
yields `0`. -/
theorem conversion_unpadded_misprint_counterexample :
    let κHat : (ℤ × ℤ) → ℂ := fun _ ↦ 1
    let u : (ℤ × ℤ) → ℂ := fun j ↦ if j = (0, 0) then 1 else 0
    spectralConv 1 2 κHat u (-1, 0) = 1 / 4 ∧
      ((1 / ((2 : ℕ) : ℂ) ^ 2) • discConvCirc 2 2 (idft2D 2 κHat) u) (-1, 0) = 0 ∧
      (1 / 4 : ℂ) ≠ 0 := by
  dsimp only
  let u : (ℤ × ℤ) → ℂ := fun j ↦ if j = (0, 0) then 1 else 0
  have hbox1 : centeredBoxFinset 1 = {((0 : ℤ), (0 : ℤ))} := by
    ext j; rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset,
      Finset.mem_singleton, Prod.ext_iff]; omega
  have hdft0 : dft2D 2 u (0, 0) = 1 / 4 := by
    rw [dft2D_apply]
    have h0 : ((0 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 2 := zero_mem_centeredBoxFinset (by norm_num)
    have hsum : (∑ j ∈ centeredBoxFinset 2, u j *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((j.1 : ℂ) / (2 : ℕ)) * (0 : ℤ) + ((j.2 : ℂ) / (2 : ℕ)) * (0 : ℤ)))) = 1 := by
      simp only [u, Int.cast_zero, mul_zero, add_zero, Complex.exp_zero, mul_one,
        Finset.sum_ite_eq', h0, ↓reduceIte]
    rw [hsum]; norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · rw [spectralConv_apply, idft2D_apply,
      ← Finset.sum_subset (centeredBoxFinset_mono (by omega : 1 ≤ 2))]
    · rw [hbox1, Finset.sum_singleton, zeroPadGrid_of_mem 1 _ (by simp [hbox1]), hdft0]
      simp
    · intro k _ hk1
      rw [zeroPadGrid_of_notMem 1 _ hk1]; simp
  · simp only [Pi.smul_apply, smul_eq_mul, discConvCirc_apply, idft2D_apply]
    have hsum_k : ∀ j ∈ centeredBoxFinset 2,
        (∑ k ∈ centeredBoxFinset 2, (1 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((j.1 : ℂ) / (2 : ℕ)) * k.1 + ((j.2 : ℂ) / (2 : ℕ)) * k.2))) =
          if j = (0, 0) then (4 : ℂ) else 0 := by
      intro j hj
      have horth := sum_exp_centeredBoxFinset_eq_ite 2 j (0, 0) hj
        (zero_mem_centeredBoxFinset (by norm_num))
      simp only [Int.cast_zero, sub_zero] at horth
      have heq : (∑ k ∈ centeredBoxFinset 2, (1 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((j.1 : ℂ) / (2 : ℕ)) * k.1 + ((j.2 : ℂ) / (2 : ℕ)) * k.2))) =
          ∑ k ∈ centeredBoxFinset 2, Complex.exp (2 * Real.pi * Complex.I *
            (((k.1 : ℂ) / (2 : ℕ)) * j.1 + ((k.2 : ℂ) / (2 : ℕ)) * j.2)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [one_mul]; congr 2; ring
      rw [heq, horth]; split_ifs <;> norm_num
    have h0 : ((0 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 2 := zero_mem_centeredBoxFinset (by norm_num)
    have hm1 : ((-1 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 2 := by
      rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
    have hconv : (∑ j ∈ centeredBoxFinset 2,
        (∑ k ∈ centeredBoxFinset 2, (1 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((j.1 : ℂ) / (2 : ℕ)) * k.1 + ((j.2 : ℂ) / (2 : ℕ)) * k.2))) *
          circPadGrid 2 u ((-1, 0) - j)) = 0 := by
      have hite : ∀ j ∈ centeredBoxFinset 2,
          (∑ k ∈ centeredBoxFinset 2, (1 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((j.1 : ℂ) / (2 : ℕ)) * k.1 + ((j.2 : ℂ) / (2 : ℕ)) * k.2))) *
            circPadGrid 2 u ((-1, 0) - j) =
            if j = (0, 0) then (4 : ℂ) * circPadGrid 2 u ((-1, 0) - (0, 0)) else 0 := by
        intro j hj; rw [hsum_k j hj]; split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
        show ((-1 : ℤ), (0 : ℤ)) - (0, 0) = (-1, 0) by ext <;> simp,
        circPadGrid_of_mem 2 u hm1]
      simp [u]
    rw [hconv, mul_zero]

end ConversionCorollary

/-! ### 5. Identity-Approximation Obstruction (Lines 416–420) -/

section IdentityObstruction

/-- On equal grids `[n]^2`, `spectralConv n n (fun _ ↦ 1) u` reproduces `circPadGrid n u`
(lines 416–418). -/
theorem spectralConv_ones_self (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → ℂ) :
    spectralConv n n (fun _ ↦ 1) u = circPadGrid n u := by
  ext j
  rw [spectralConv_apply, ← idft2D_dft2D n u j, idft2D_apply, idft2D_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [zeroPadGrid_of_mem n _ hk, one_mul]

/-- Whenever `m < n`, there exists a frequency mode `k₀ ∈ [n]^2 \ [m]^2`. -/
theorem exists_mem_centeredBoxFinset_notMem_of_lt {m n : ℕ} (hmn : m < n) :
    ∃ k₀ ∈ centeredBoxFinset n, k₀ ∉ centeredBoxFinset m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨(0, 0), zero_mem_centeredBoxFinset hmn, by simp⟩
  · by_cases hlo : -((n / 2 : ℕ) : ℤ) < -((m / 2 : ℕ) : ℤ)
    · refine ⟨(-((n / 2 : ℕ) : ℤ), 0), ?_, ?_⟩
      · rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
      · rw [mem_centeredBoxFinset, mem_centeredIndexFinset]; omega
    · refine ⟨((((n + 1) / 2 : ℕ) : ℤ) - 1, 0), ?_, ?_⟩
      · rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
      · rw [mem_centeredBoxFinset, mem_centeredIndexFinset]; omega

/-- Identity-approximation obstruction (lines 418–420): when `m < n` and `[NeZero n]`, no
`m × m` spectral kernel `κHat` can realize the identity operator `circPadGrid n` on `[n]^2`. -/
theorem exists_not_spectralConv_eq_circPadGrid_of_lt {m n : ℕ} [NeZero n] (hmn : m < n) :
    ∃ u : (ℤ × ℤ) → ℂ, ∀ κHat : (ℤ × ℤ) → ℂ, spectralConv m n κHat u ≠ circPadGrid n u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨k₀, hk₀_n, hk₀_m⟩ := exists_mem_centeredBoxFinset_notMem_of_lt hmn
  let u : (ℤ × ℤ) → ℂ := idft2D n (fun k ↦ if k = k₀ then 1 else 0)
  refine ⟨u, fun κHat heq ↦ ?_⟩
  have hlhs : dft2D n (spectralConv m n κHat u) k₀ = 0 := by
    rw [dft2D_spectralConv_of_mem hn κHat u hk₀_n, zeroPadGrid_of_notMem m κHat hk₀_m, zero_mul]
  have hrhs : dft2D n (circPadGrid n u) k₀ = 1 := by
    have hdft_circ : dft2D n (circPadGrid n u) = dft2D n u := by
      ext k; rw [dft2D_apply, dft2D_apply]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [circPadGrid_of_mem n u hj]
    rw [hdft_circ, dft2D_idft2D_of_mem hn _ hk₀_n, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hcongr : dft2D n (spectralConv m n κHat u) k₀ = dft2D n (circPadGrid n u) k₀ :=
    congrFun (congrArg (dft2D n) heq) k₀
  rw [hlhs, hrhs] at hcongr
  exact zero_ne_one hcongr

end IdentityObstruction

end Papers.arxiv_2608_05839
