module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Donati, Etienne Corman, Maks
   Ovsjanikov, "Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape
   Matching", arXiv:2204.13453 (v1), https://arxiv.org/abs/2204.13453. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13453.SpectralSymmetry
public import PaperLib.Geometry.Riemannian.FlatTorus
public import TauCeti.Geometry.Manifold.Orientation.Torus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Orientation.Sign
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Flat 2-Torus Orientation-Reversing Symmetry and Verified Laplace–Beltrami Eigenbases

This module constructs the orientation-reversing coordinate-swap self-isometry `torusSwap` and
verified `L²`-orthonormal Laplace–Beltrami `SpectralEigenbasis` structures (`k = 1` and `k = 5`) on
the compact boundaryless flat Riemannian 2-torus `UnitAddTorus (Fin 2)` for Donati, Corman, and
Ovsjanikov (*Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape Matching*,
`arXiv:2204.13453v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13453.torusModel`, `Papers.arxiv_2204_13453.torusSpace`,
  `Papers.arxiv_2204_13453.torusSwap`, `Papers.arxiv_2204_13453.torusSwap_apply`,
  `Papers.arxiv_2204_13453.isOrientationReversingSymmetry_torusSwap`: coordinate-swap
  reflection `(θ₀, θ₁) ↦ (θ₁, θ₀)` as an orientation-reversing Riemannian self-isometry of
  `UnitAddTorus (Fin 2)`.
* `Papers.arxiv_2204_13453.torusGroundEigenbasis`,
  `Papers.arxiv_2204_13453.torusGroundEigenbasis_eigval`,
  `Papers.arxiv_2204_13453.torusGroundEigenbasis_eigfun_apply`,
  `Papers.arxiv_2204_13453.torusFiveEigenbasis`,
  `Papers.arxiv_2204_13453.torusFiveEigenbasis_eigfun_one_zero`,
  `Papers.arxiv_2204_13453.torusFiveEigenbasis_eigfun_one_ne_comp_swap`: verified
  `L²`-orthonormal Laplace–Beltrami eigenbases of sizes `k = 1` (`λ₀ = 0`) and `k = 5`
  (`0, 4π², 4π², 4π², 4π²`) on `UnitAddTorus (Fin 2)` with complete eigenspace-span proofs via
  Fourier expansion.

## Source correspondence

* `2backg.tex` (Section 3.1, Theorem `\ref{thm:main}`) and
  `7sup_theorems.tex` (Appendix A): concrete Riemannian manifold
  and Laplace–Beltrami eigenbasis setup on `UnitAddTorus (Fin 2)`.
* `8sup_ablation.tex` (Appendix B.1, WKS descriptors): spectral
  basis realizing positive Laplace–Beltrami eigenvalues on `UnitAddTorus (Fin 2)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13453

open Bundle MeasureTheory Set TauCeti TauCeti.Manifold UnitAddTorus
open scoped ContDiff FlatTorus InnerProductSpace Laplacian Manifold Matrix Real Topology

/-! ### 1. Orientation-Reversing Coordinate Reflection on `UnitAddTorus (Fin 2)` -/

/-- Model space `ℝ²` for the flat 2-torus `UnitAddTorus (Fin 2)`. -/
abbrev torusModel := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)

/-- Underlying manifold `UnitAddTorus (Fin 2)` for concrete spectral witnesses. -/
abbrev torusSpace := UnitAddTorus (Fin 2)

/-- Orientation-reversing isometric reflection `(θ₀, θ₁) ↦ (θ₁, θ₀)` of the flat
2-torus `UnitAddTorus (Fin 2)`. -/
def torusSwap : TauCeti.RiemannianIsometry torusModel torusModel torusSpace torusSpace where
  toEquiv :=
    { toFun := fun x j ↦ x (Equiv.swap 0 1 j)
      invFun := fun x j ↦ x (Equiv.swap 0 1 j)
      left_inv := fun x ↦ funext fun j ↦ by simp
      right_inv := fun x ↦ funext fun j ↦ by simp }
  contMDiff_toFun := contMDiff_pi_iff.2 fun j ↦ contMDiff_apply (i := Equiv.swap 0 1 j)
  contMDiff_invFun := contMDiff_pi_iff.2 fun j ↦ contMDiff_apply (i := Equiv.swap 0 1 j)
  inner_mfderiv' := by
    intro x v w
    have hmf : mfderiv torusModel torusModel
        (fun x : torusSpace ↦ fun j : Fin 2 ↦ x (Equiv.swap 0 1 j)) x =
        ContinuousLinearMap.pi fun j : Fin 2 ↦
          ContinuousLinearMap.proj (R := ℝ) (Equiv.swap 0 1 j) :=
      (TauCeti.hasMFDerivAt_pi fun j ↦
        TauCeti.hasMFDerivAt_apply (Equiv.swap 0 1 j) x).mfderiv
    change inner ℝ
        (mfderiv torusModel torusModel
          (fun x : torusSpace ↦ fun j : Fin 2 ↦ x (Equiv.swap 0 1 j)) x v)
        (mfderiv torusModel torusModel
          (fun x : torusSpace ↦ fun j : Fin 2 ↦ x (Equiv.swap 0 1 j)) x w) =
      inner ℝ v w
    rw [hmf, UnitAddTorus.inner_flatTorus, UnitAddTorus.inner_flatTorus]
    exact Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1) (fun j ↦ v j * w j)

/-- Coordinatewise evaluation of `torusSwap`. -/
@[simp]
theorem torusSwap_apply (x : torusSpace) (j : Fin 2) :
    torusSwap x j = x (Equiv.swap 0 1 j) := by
  rfl

/-- `torusSwap` is an orientation-reversing isometric self-symmetry of `UnitAddTorus (Fin 2)`. -/
theorem isOrientationReversingSymmetry_torusSwap :
    IsOrientationReversingSymmetry
      (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))) torusSwap := by
  rw [isOrientationReversingSymmetry_iff]
  intro x
  have hsign : (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))).orientationSign
      (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))) torusSwap x = -1 := by
    have h := TauCeti.orientationSign_torusOrientation_reindex
      (fun _ : Fin 2 ↦ (1 : ℝ)) (Equiv.swap (0 : Fin 2) 1) x
    have hperm : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤˣ) : ℤ) = -1 := by decide
    rw [hperm] at h
    exact h
  exact (TauCeti.Manifold.Orientation.orientationSign_eq_neg_one_iff).mp hsign

/-! ### 2. Verified Laplace–Beltrami Eigenbases on `UnitAddTorus (Fin 2)` -/

/-- Ground-state (`k = 1`) Laplace–Beltrami eigenbasis on `UnitAddTorus (Fin 2)` given by the
unit constant mode `φ₀ = 1` with eigenvalue `λ₀ = 0`. -/
def torusGroundEigenbasis : SpectralEigenbasis torusModel torusSpace 1 where
  eigval := fun _ ↦ 0
  eigval_nonneg := fun _ ↦ le_rfl
  eigfun := fun _ ↦ ⟨fun _ ↦ 1, contMDiff_const⟩
  isEigenfunction := fun _ _ ↦ by simp [TauCeti.Manifold.laplaceBeltrami_const]
  orthonormal := fun a b ↦ by
    fin_cases a
    fin_cases b
    simp [Measure.real, UnitAddTorus.riemannianVolume_flatMetric_univ]
  eigenspaceSpan := fun _ u hu ↦ by
    refine ⟨fun _ ↦ u 0, fun _ hb ↦ absurd rfl hb, fun x ↦ ?_⟩
    have hΔ : ∀ z : torusSpace,
        TauCeti.Manifold.laplaceBeltrami torusModel (u : torusSpace → ℝ) z = 0 := fun z ↦ by
      have hz := hu z
      simp only [zero_mul, neg_eq_zero] at hz
      exact hz
    have hconst := TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero
      (u.contMDiff.of_le (by simp)) hΔ x 0
    simp [hconst]

/-- Every eigenvalue in `torusGroundEigenbasis` is `0`. -/
@[simp]
theorem torusGroundEigenbasis_eigval (a : Fin 1) :
    torusGroundEigenbasis.eigval a = 0 := by
  rfl

/-- Every eigenfunction in `torusGroundEigenbasis` is identically `1`. -/
@[simp]
theorem torusGroundEigenbasis_eigfun_apply (a : Fin 1) (x : torusSpace) :
    torusGroundEigenbasis.eigfun a x = 1 := by
  rfl

private def torusCos (m : Fin 2 → ℤ) : torusSpace → ℝ := fun z ↦ (UnitAddTorus.mFourier m z).re
private def torusSin (m : Fin 2 → ℤ) : torusSpace → ℝ := fun z ↦ (UnitAddTorus.mFourier m z).im

private def torusPhase (m : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (m 0 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap) +
  (m 1 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)

private lemma mFourier_ofEuclidean (m : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    UnitAddTorus.mFourier m (UnitAddTorus.ofEuclidean 2 x) =
      Complex.exp (↑(2 * π * torusPhase m x) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    UnitAddTorus.ofEuclidean_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  simp only [torusPhase, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  change 2 * ↑π * Complex.I * ↑(m 0) * ↑(x 0) / ↑(1 : ℝ) +
      2 * ↑π * Complex.I * ↑(m 1) * ↑(x 1) / ↑(1 : ℝ) =
    ↑(2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1)) * Complex.I
  push_cast
  ring

private lemma torusCos_ofEuclidean (m : Fin 2 → ℤ) :
    torusCos m ∘ UnitAddTorus.ofEuclidean 2 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * π * torusPhase m x) := by
  ext x
  simp only [Function.comp_apply, torusCos, mFourier_ofEuclidean, Complex.exp_mul_I,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma torusSin_ofEuclidean (m : Fin 2 → ℤ) :
    torusSin m ∘ UnitAddTorus.ofEuclidean 2 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * π * torusPhase m x) := by
  ext x
  simp only [Function.comp_apply, torusSin, mFourier_ofEuclidean, Complex.exp_mul_I,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma contMDiff_torusCos (m : Fin 2 → ℤ) : ContMDiff torusModel 𝓘(ℝ) ∞ (torusCos m) := by
  rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean, torusCos_ofEuclidean]
  exact Real.contDiff_cos.comp (contDiff_const.mul (torusPhase m).contDiff)

private lemma contMDiff_torusSin (m : Fin 2 → ℤ) : ContMDiff torusModel 𝓘(ℝ) ∞ (torusSin m) := by
  rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean, torusSin_ofEuclidean]
  exact Real.contDiff_sin.comp (contDiff_const.mul (torusPhase m).contDiff)

private lemma laplacian_trig_linear (f f' : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (-f t) t)
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y ↦ f (2 * π * L y)) x =
      -(4 * π ^ 2 *
        (L (EuclideanSpace.basisFun (Fin 2) ℝ 0) ^ 2 +
         L (EuclideanSpace.basisFun (Fin 2) ℝ 1) ^ 2)) * f (2 * π * L x) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  have h1 : ∀ y, HasFDerivAt (fun z ↦ f (2 * π * L z)) ((f' (2 * π * L y) * (2 * π)) • L) y :=
    fun y ↦ by
      have hc := (hf (2 * π * L y)).comp_hasFDerivAt y (L.hasFDerivAt.const_mul (2 * π))
      rw [smul_smul] at hc
      exact hc
  have hf1 : fderiv ℝ (fun z ↦ f (2 * π * L z)) =
      fun y ↦ (f' (2 * π * L y) * (2 * π)) • L := funext fun y ↦ (h1 y).fderiv
  have h2 : HasFDerivAt (fun y ↦ (f' (2 * π * L y) * (2 * π)) • L)
      ((((-f (2 * π * L x) * (2 * π)) * (2 * π)) • L).smulRight L) x := by
    have hs := ((hf' (2 * π * L x)).mul_const (2 * π)).comp_hasFDerivAt x
      (L.hasFDerivAt.const_mul (2 * π))
    rw [smul_smul] at hs
    exact hs.smul_const L
  have hterm : ∀ i : Fin 2, iteratedFDeriv ℝ 2 (fun z ↦ f (2 * π * L z)) x ![e i, e i] =
      (-f (2 * π * L x) * (2 * π) * (2 * π)) * (L (e i)) ^ 2 := fun i ↦ by
    rw [iteratedFDeriv_two_apply, hf1, h2.fderiv]
    have hv0 : (![e i, e i] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 = e i := rfl
    have hv1 : (![e i, e i] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 1 = e i := rfl
    rw [hv0, hv1, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  simp only [Fin.sum_univ_two, hterm]
  ring

private lemma laplaceBeltrami_torusCos (m : Fin 2 → ℤ) (z : torusSpace) :
    -TauCeti.Manifold.laplaceBeltrami torusModel (torusCos m) z =
      (4 * π ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2)) * torusCos m z := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 z
  rw [UnitAddTorus.laplaceBeltrami_ofEuclidean
    ((contMDiff_torusCos m).of_le (by simp)).contMDiffAt, torusCos_ofEuclidean,
    laplacian_trig_linear Real.cos (fun t ↦ -Real.sin t) Real.hasDerivAt_cos
      (fun t ↦ (Real.hasDerivAt_sin t).neg)]
  have h0 : torusPhase m (EuclideanSpace.basisFun (Fin 2) ℝ 0) = m 0 := by
    simp [torusPhase, EuclideanSpace.basisFun_apply]
  have h1 : torusPhase m (EuclideanSpace.basisFun (Fin 2) ℝ 1) = m 1 := by
    simp [torusPhase, EuclideanSpace.basisFun_apply]
  have hcos : Real.cos (2 * π * torusPhase m x) = torusCos m (UnitAddTorus.ofEuclidean 2 x) :=
    (congrFun (torusCos_ofEuclidean m) x).symm
  rw [h0, h1, hcos]
  ring

private lemma laplaceBeltrami_torusSin (m : Fin 2 → ℤ) (z : torusSpace) :
    -TauCeti.Manifold.laplaceBeltrami torusModel (torusSin m) z =
      (4 * π ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2)) * torusSin m z := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 z
  rw [UnitAddTorus.laplaceBeltrami_ofEuclidean
    ((contMDiff_torusSin m).of_le (by simp)).contMDiffAt, torusSin_ofEuclidean,
    laplacian_trig_linear Real.sin Real.cos Real.hasDerivAt_sin Real.hasDerivAt_cos]
  have h0 : torusPhase m (EuclideanSpace.basisFun (Fin 2) ℝ 0) = m 0 := by
    simp [torusPhase, EuclideanSpace.basisFun_apply]
  have h1 : torusPhase m (EuclideanSpace.basisFun (Fin 2) ℝ 1) = m 1 := by
    simp [torusPhase, EuclideanSpace.basisFun_apply]
  have hsin : Real.sin (2 * π * torusPhase m x) = torusSin m (UnitAddTorus.ofEuclidean 2 x) :=
    (congrFun (torusSin_ofEuclidean m) x).symm
  rw [h0, h1, hsin]
  ring

private lemma integral_mFourier (n : Fin 2 → ℤ) :
    ∫ z : torusSpace, UnitAddTorus.mFourier n z = if n = 0 then 1 else 0 := by
  have h := TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume
    (fun _ : torusSpace ↦ (1 : ℂ)) (-n)
  have h1 : (fun _ : torusSpace ↦ (1 : ℂ)) = ⇑(UnitAddTorus.mFourier (0 : Fin 2 → ℤ)) := by
    ext z
    simp [UnitAddTorus.mFourier_zero]
  rw [h1, TauCeti.UnitAddTorus.mFourierCoeff_mFourier] at h
  simp only [neg_neg, smul_eq_mul, mul_one] at h
  rw [← h, Pi.single_apply]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn' : -n ≠ 0 := neg_ne_zero.mpr hn
    simp [hn, hn']

private lemma integral_torusCos (n : Fin 2 → ℤ) :
    ∫ z : torusSpace, torusCos n z = if n = 0 then 1 else 0 := by
  have hc := Complex.reCLM.integral_comp_comm (μ := (volume : Measure torusSpace))
    (UnitAddTorus.mFourier n).continuous.integrable_of_compactSpace
  change ∫ z : torusSpace, (UnitAddTorus.mFourier n z).re = _
  rw [show (fun z : torusSpace ↦ (UnitAddTorus.mFourier n z).re) =
      fun z ↦ Complex.reCLM (UnitAddTorus.mFourier n z) from rfl, hc,
    Complex.reCLM_apply, integral_mFourier]
  by_cases hn : n = 0 <;> simp [hn]

private lemma integral_torusSin (n : Fin 2 → ℤ) : ∫ z : torusSpace, torusSin n z = 0 := by
  have hc := Complex.imCLM.integral_comp_comm (μ := (volume : Measure torusSpace))
    (UnitAddTorus.mFourier n).continuous.integrable_of_compactSpace
  change ∫ z : torusSpace, (UnitAddTorus.mFourier n z).im = 0
  rw [show (fun z : torusSpace ↦ (UnitAddTorus.mFourier n z).im) =
      fun z ↦ Complex.imCLM (UnitAddTorus.mFourier n z) from rfl, hc,
    Complex.imCLM_apply, integral_mFourier]
  by_cases hn : n = 0 <;> simp [hn]

private lemma mFourier_sub_eq_mul_conj (a b : Fin 2 → ℤ) (z : torusSpace) :
    UnitAddTorus.mFourier (a - b) z =
      UnitAddTorus.mFourier a z * starRingEnd ℂ (UnitAddTorus.mFourier b z) := by
  rw [sub_eq_add_neg, UnitAddTorus.mFourier_add]
  exact congrArg (UnitAddTorus.mFourier a z * ·) UnitAddTorus.mFourier_neg

private lemma integral_sqrt2_cos_mul (a b : Fin 2 → ℤ) :
    ∫ z : torusSpace, (√2 * torusCos a z) * (√2 * torusCos b z) =
      (if a + b = 0 then (1 : ℝ) else 0) + (if a - b = 0 then 1 else 0) := by
  have hpt : ∀ z : torusSpace, (√2 * torusCos a z) * (√2 * torusCos b z) =
      torusCos (a + b) z + torusCos (a - b) z := fun z ↦ by
    have h1 := congrArg Complex.re (UnitAddTorus.mFourier_add (x := z) (m := a) (n := b))
    have h2 := congrArg Complex.re (mFourier_sub_eq_mul_conj a b z)
    simp only [torusCos, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1 h2 ⊢
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (√2 * (UnitAddTorus.mFourier a z).re) * (√2 * (UnitAddTorus.mFourier b z).re)
        = (√2 * √2) * ((UnitAddTorus.mFourier a z).re * (UnitAddTorus.mFourier b z).re) := by ring
      _ = (UnitAddTorus.mFourier (a + b) z).re + (UnitAddTorus.mFourier (a - b) z).re := by
          rw [hsq]
          linarith
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (contMDiff_torusCos (a + b)).continuous.integrable_of_compactSpace
      (contMDiff_torusCos (a - b)).continuous.integrable_of_compactSpace,
    integral_torusCos, integral_torusCos]

private lemma integral_sqrt2_sin_mul (a b : Fin 2 → ℤ) :
    ∫ z : torusSpace, (√2 * torusSin a z) * (√2 * torusSin b z) =
      (if a - b = 0 then (1 : ℝ) else 0) - (if a + b = 0 then 1 else 0) := by
  have hpt : ∀ z : torusSpace, (√2 * torusSin a z) * (√2 * torusSin b z) =
      torusCos (a - b) z - torusCos (a + b) z := fun z ↦ by
    have h1 := congrArg Complex.re (UnitAddTorus.mFourier_add (x := z) (m := a) (n := b))
    have h2 := congrArg Complex.re (mFourier_sub_eq_mul_conj a b z)
    simp only [torusCos, torusSin, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1 h2 ⊢
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (√2 * (UnitAddTorus.mFourier a z).im) * (√2 * (UnitAddTorus.mFourier b z).im)
        = (√2 * √2) * ((UnitAddTorus.mFourier a z).im * (UnitAddTorus.mFourier b z).im) := by ring
      _ = (UnitAddTorus.mFourier (a - b) z).re - (UnitAddTorus.mFourier (a + b) z).re := by
          rw [hsq]
          linarith
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub (contMDiff_torusCos (a - b)).continuous.integrable_of_compactSpace
      (contMDiff_torusCos (a + b)).continuous.integrable_of_compactSpace,
    integral_torusCos, integral_torusCos]

private lemma integral_sqrt2_cos_mul_sin (a b : Fin 2 → ℤ) :
    ∫ z : torusSpace, (√2 * torusCos a z) * (√2 * torusSin b z) = 0 := by
  have hpt : ∀ z : torusSpace, (√2 * torusCos a z) * (√2 * torusSin b z) =
      torusSin (a + b) z - torusSin (a - b) z := fun z ↦ by
    have h1 := congrArg Complex.im (UnitAddTorus.mFourier_add (x := z) (m := a) (n := b))
    have h2 := congrArg Complex.im (mFourier_sub_eq_mul_conj a b z)
    simp only [torusCos, torusSin, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1 h2 ⊢
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (√2 * (UnitAddTorus.mFourier a z).re) * (√2 * (UnitAddTorus.mFourier b z).im)
        = (√2 * √2) * ((UnitAddTorus.mFourier a z).re * (UnitAddTorus.mFourier b z).im) := by ring
      _ = (UnitAddTorus.mFourier (a + b) z).im - (UnitAddTorus.mFourier (a - b) z).im := by
          rw [hsq]
          linarith
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub (contMDiff_torusSin (a + b)).continuous.integrable_of_compactSpace
      (contMDiff_torusSin (a - b)).continuous.integrable_of_compactSpace,
    integral_torusSin, integral_torusSin, sub_self]

private def m₀ : Fin 2 → ℤ := ![1, 0]
private def m₁ : Fin 2 → ℤ := ![0, 1]
private def torusFiveEigval : Fin 5 → ℝ := ![0, 4 * π ^ 2, 4 * π ^ 2, 4 * π ^ 2, 4 * π ^ 2]

private def torusFiveEigfun : Fin 5 → C^∞⟮torusModel, torusSpace; ℝ⟯ :=
  ![⟨fun _ ↦ 1, contMDiff_const⟩,
    ⟨fun z ↦ √2 * torusCos m₀ z, contMDiff_const.mul (contMDiff_torusCos m₀)⟩,
    ⟨fun z ↦ √2 * torusSin m₀ z, contMDiff_const.mul (contMDiff_torusSin m₀)⟩,
    ⟨fun z ↦ √2 * torusCos m₁ z, contMDiff_const.mul (contMDiff_torusCos m₁)⟩,
    ⟨fun z ↦ √2 * torusSin m₁ z, contMDiff_const.mul (contMDiff_torusSin m₁)⟩]

private lemma torusFive_isEigenfunction (a : Fin 5) (z : torusSpace) :
    -TauCeti.Manifold.laplaceBeltrami torusModel (torusFiveEigfun a : torusSpace → ℝ) z =
      torusFiveEigval a * torusFiveEigfun a z := by
  have hm₀ : (m₀ 0 : ℝ) ^ 2 + (m₀ 1 : ℝ) ^ 2 = 1 := by simp [m₀]
  have hm₁ : (m₁ 0 : ℝ) ^ 2 + (m₁ 1 : ℝ) ^ 2 = 1 := by simp [m₁]
  fin_cases a
  · simp [torusFiveEigfun, torusFiveEigval, TauCeti.Manifold.laplaceBeltrami_const]
  · change -TauCeti.Manifold.laplaceBeltrami torusModel (√2 • torusCos m₀) z =
      (4 * π ^ 2) * (√2 * torusCos m₀ z)
    rw [TauCeti.Manifold.laplaceBeltrami_smul (I := torusModel) √2
      ((contMDiff_torusCos m₀).of_le (by simp)) z,
      neg_mul_eq_mul_neg, laplaceBeltrami_torusCos, hm₀]
    ring
  · change -TauCeti.Manifold.laplaceBeltrami torusModel (√2 • torusSin m₀) z =
      (4 * π ^ 2) * (√2 * torusSin m₀ z)
    rw [TauCeti.Manifold.laplaceBeltrami_smul (I := torusModel) √2
      ((contMDiff_torusSin m₀).of_le (by simp)) z,
      neg_mul_eq_mul_neg, laplaceBeltrami_torusSin, hm₀]
    ring
  · change -TauCeti.Manifold.laplaceBeltrami torusModel (√2 • torusCos m₁) z =
      (4 * π ^ 2) * (√2 * torusCos m₁ z)
    rw [TauCeti.Manifold.laplaceBeltrami_smul (I := torusModel) √2
      ((contMDiff_torusCos m₁).of_le (by simp)) z,
      neg_mul_eq_mul_neg, laplaceBeltrami_torusCos, hm₁]
    ring
  · change -TauCeti.Manifold.laplaceBeltrami torusModel (√2 • torusSin m₁) z =
      (4 * π ^ 2) * (√2 * torusSin m₁ z)
    rw [TauCeti.Manifold.laplaceBeltrami_smul (I := torusModel) √2
      ((contMDiff_torusSin m₁).of_le (by simp)) z,
      neg_mul_eq_mul_neg, laplaceBeltrami_torusSin, hm₁]
    ring

private lemma torusFive_orthonormal (a b : Fin 5) :
    ∫ x, torusFiveEigfun a x * torusFiveEigfun b x
        ∂TauCeti.riemannianVolume torusModel torusSpace =
      if a = b then 1 else 0 := by
  rw [UnitAddTorus.riemannianVolume_flatMetric_eq_volume]
  have h00 : m₀ + m₀ ≠ 0 := by decide
  have h11 : m₁ + m₁ ≠ 0 := by decide
  have h01p : m₀ + m₁ ≠ 0 := by decide
  have h01m : m₀ - m₁ ≠ 0 := by decide
  have h10m : m₁ - m₀ ≠ 0 := by decide
  have h0m : m₀ ≠ 0 := by decide
  have h1m : m₁ ≠ 0 := by decide
  fin_cases a <;> fin_cases b <;>
    simp only [torusFiveEigfun, Matrix.cons_val, Fin.reduceFinMk,
      ite_true, Fin.reduceEq, ite_false, ContMDiffMap.coeFn_mk]
  · simp
  · simp_rw [one_mul]; rw [integral_const_mul, integral_torusCos]; simp [h0m]
  · simp_rw [one_mul]; rw [integral_const_mul, integral_torusSin, mul_zero]
  · simp_rw [one_mul]; rw [integral_const_mul, integral_torusCos]; simp [h1m]
  · simp_rw [one_mul]; rw [integral_const_mul, integral_torusSin, mul_zero]
  · simp_rw [mul_one]; rw [integral_const_mul, integral_torusCos]; simp [h0m]
  · rw [integral_sqrt2_cos_mul]; simp [h00]
  · rw [integral_sqrt2_cos_mul_sin]
  · rw [integral_sqrt2_cos_mul]; simp [h01p, h01m]
  · rw [integral_sqrt2_cos_mul_sin]
  · simp_rw [mul_one]; rw [integral_const_mul, integral_torusSin, mul_zero]
  · simp_rw [mul_comm (√2 * torusSin m₀ _) (√2 * torusCos m₀ _)]; rw [integral_sqrt2_cos_mul_sin]
  · rw [integral_sqrt2_sin_mul]; simp [h00]
  · simp_rw [mul_comm (√2 * torusSin m₀ _) (√2 * torusCos m₁ _)]; rw [integral_sqrt2_cos_mul_sin]
  · rw [integral_sqrt2_sin_mul]; simp [h01p, h01m]
  · simp_rw [mul_one]; rw [integral_const_mul, integral_torusCos]; simp [h1m]
  · rw [integral_sqrt2_cos_mul, add_comm m₁ m₀]; simp [h01p, h10m]
  · rw [integral_sqrt2_cos_mul_sin]
  · rw [integral_sqrt2_cos_mul]; simp [h11]
  · rw [integral_sqrt2_cos_mul_sin]
  · simp_rw [mul_one]; rw [integral_const_mul, integral_torusSin, mul_zero]
  · simp_rw [mul_comm (√2 * torusSin m₁ _) (√2 * torusCos m₀ _)]; rw [integral_sqrt2_cos_mul_sin]
  · rw [integral_sqrt2_sin_mul, add_comm m₁ m₀]; simp [h01p, h10m]
  · simp_rw [mul_comm (√2 * torusSin m₁ _) (√2 * torusCos m₁ _)]; rw [integral_sqrt2_cos_mul_sin]
  · rw [integral_sqrt2_sin_mul]; simp [h11]

private lemma integral_mul_eq_zero_of_eigenvalue
    (u : C^∞⟮torusModel, torusSpace; ℝ⟯) (lam : ℝ)
    (hu : ∀ x, -TauCeti.Manifold.laplaceBeltrami torusModel (u : torusSpace → ℝ) x = lam * u x)
    (f : torusSpace → ℝ) (hf : ContMDiff torusModel 𝓘(ℝ) ∞ f) (mu : ℝ)
    (hmu : ∀ z, -TauCeti.Manifold.laplaceBeltrami torusModel f z = mu * f z) (hne : mu ≠ lam) :
    ∫ z : torusSpace, u z * f z = 0 := by
  have hgreen := UnitAddTorus.integral_mul_laplaceBeltrami_flatMetric_right_eq_left
    (u.contMDiff.of_le (by simp)) (hf.of_le (by simp))
  have h1 : ∀ z, u z * TauCeti.Manifold.laplaceBeltrami torusModel f z = -mu * (u z * f z) :=
    fun z ↦ by rw [neg_eq_iff_eq_neg.mp (hmu z)]; ring
  have h2 : ∀ z, TauCeti.Manifold.laplaceBeltrami torusModel (u : torusSpace → ℝ) z * f z =
      -lam * (u z * f z) := fun z ↦ by rw [neg_eq_iff_eq_neg.mp (hu z)]; ring
  simp_rw [h1, h2, integral_const_mul] at hgreen
  have hmul0 : (mu - lam) * ∫ z : torusSpace, u z * f z = 0 := by linarith
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)

private lemma mFourierCoeff_eq_zero_of_eigenvalue (u : C^∞⟮torusModel, torusSpace; ℝ⟯)
    (lam : ℝ) (hu : ∀ x, -TauCeti.Manifold.laplaceBeltrami torusModel (u : torusSpace → ℝ) x =
      lam * u x)
    (m : Fin 2 → ℤ) (hm : 4 * π ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) ≠ lam) :
    UnitAddTorus.mFourierCoeff (fun z : torusSpace ↦ (u z : ℂ)) m = 0 := by
  have hm_neg : 4 * π ^ 2 * (((-m) 0 : ℝ) ^ 2 + ((-m) 1 : ℝ) ^ 2) ≠ lam := by simpa using hm
  have hcos_eq := integral_mul_eq_zero_of_eigenvalue u lam hu (torusCos (-m))
    (contMDiff_torusCos (-m)) _ (laplaceBeltrami_torusCos (-m)) hm_neg
  have hsin_eq := integral_mul_eq_zero_of_eigenvalue u lam hu (torusSin (-m))
    (contMDiff_torusSin (-m)) _ (laplaceBeltrami_torusSin (-m)) hm_neg
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hint : Integrable (fun z : torusSpace ↦ UnitAddTorus.mFourier (-m) z • (u z : ℂ)) :=
    ((UnitAddTorus.mFourier (-m)).continuous.smul
      (Complex.continuous_ofReal.comp (map_continuous u))).integrable_of_compactSpace
  have hre := Complex.reCLM.integral_comp_comm hint
  have him := Complex.imCLM.integral_comp_comm hint
  apply Complex.ext
  · have hpt : (fun z : torusSpace ↦ Complex.reCLM (UnitAddTorus.mFourier (-m) z • (u z : ℂ))) =
        fun z ↦ u z * torusCos (-m) z := funext fun z ↦ by simp [torusCos, smul_eq_mul, mul_comm]
    rw [hpt, hcos_eq, Complex.reCLM_apply] at hre
    rw [← hre, Complex.zero_re]
  · have hpt : (fun z : torusSpace ↦ Complex.imCLM (UnitAddTorus.mFourier (-m) z • (u z : ℂ))) =
        fun z ↦ u z * torusSin (-m) z := funext fun z ↦ by simp [torusSin, smul_eq_mul, mul_comm]
    rw [hpt, hsin_eq, Complex.imCLM_apply] at him
    rw [← him, Complex.zero_im]

private lemma mem_torusFirstModes (a b : ℤ)
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) (hab : a ^ 2 + b ^ 2 = 1) :
    (![a, b] : Fin 2 → ℤ) ∈ ({m₀, -m₀, m₁, -m₁} : Finset (Fin 2 → ℤ)) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all [m₀, m₁]

private lemma torusFive_eigenspaceSpan (a : Fin 5) (u : C^∞⟮torusModel, torusSpace; ℝ⟯)
    (hu : ∀ x, -TauCeti.Manifold.laplaceBeltrami torusModel (u : torusSpace → ℝ) x =
      torusFiveEigval a * u x) :
    ∃ c : Fin 5 → ℝ, (∀ b, torusFiveEigval b ≠ torusFiveEigval a → c b = 0) ∧
      ∀ x, u x = ∑ b, c b * torusFiveEigfun b x := by
  let uℂ : torusSpace → ℂ := fun z ↦ (u z : ℂ)
  have huℂ : uℂ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) := by
    rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
    have huE : ContDiff ℝ ∞ (u ∘ UnitAddTorus.ofEuclidean 2) :=
      UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean.mp u.contMDiff
    have hof : ∀ y : Fin 2 → ℝ,
        UnitAddTorus.ofEuclidean 2 ((EuclideanSpace.equiv (Fin 2) ℝ).symm y) =
          fun i ↦ (y i : UnitAddCircle) :=
      fun y ↦ funext fun i ↦ by rw [UnitAddTorus.ofEuclidean_apply]; rfl
    have hcomp : (fun y : Fin 2 → ℝ ↦ uℂ fun i ↦ (y i : UnitAddCircle)) =
        Complex.ofRealCLM ∘ (u ∘ UnitAddTorus.ofEuclidean 2) ∘
          (EuclideanSpace.equiv (Fin 2) ℝ).symm :=
      funext fun y ↦ by simp only [Function.comp_apply, Complex.ofRealCLM_apply, hof y, uℂ]
    rw [hcomp]
    exact Complex.ofRealCLM.contDiff.comp (huE.comp (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff)
  have h4pi : (0 : ℝ) < 4 * π ^ 2 := by positivity
  fin_cases a
  · refine ⟨![(UnitAddTorus.mFourierCoeff uℂ 0).re, 0, 0, 0, 0],
      fun b hb ↦ by fin_cases b <;> simp_all [torusFiveEigval], fun z ↦ ?_⟩
    let gS : TauCeti.UnitAddTorus.smoothFunctions (Fin 2) :=
      UnitAddTorus.mFourierCoeff uℂ 0 • TauCeti.UnitAddTorus.mFourierSmooth 0
    have heq : uℂ = gS := by
      refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq huℂ gS.2 fun m ↦ ?_
      rw [← TauCeti.UnitAddTorus.mFourierCoeffₗ_apply m gS, map_smul,
        TauCeti.UnitAddTorus.mFourierCoeffₗ_apply, TauCeti.UnitAddTorus.coe_mFourierSmooth,
        TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
      by_cases hm : m = 0
      · subst hm
        simp
      · have hnz : (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 ≠ 0 := fun h0 ↦ by
          have h0Z : (m 0) ^ 2 + (m 1) ^ 2 = 0 := by exact_mod_cast h0
          have hm0 : m 0 = 0 := by nlinarith
          have hm1 : m 1 = 0 := by nlinarith
          exact hm (funext fun i ↦ by fin_cases i <;> assumption)
        rw [mFourierCoeff_eq_zero_of_eigenvalue u 0 hu m (mul_ne_zero h4pi.ne' hnz)]
        simp [hm]
    have hz := congrArg Complex.re (congrFun heq z)
    simp only [uℂ, Complex.ofReal_re, gS, Submodule.coe_smul, Pi.smul_apply,
      TauCeti.UnitAddTorus.coe_mFourierSmooth, UnitAddTorus.mFourier_zero,
      ContinuousMap.coe_one, Pi.one_apply, smul_eq_mul, mul_one] at hz
    simp [uℂ, hz, Fin.sum_univ_five, torusFiveEigfun]
  all_goals
    have hS : ∀ m : Fin 2 → ℤ,
        m ∉ ({m₀, -m₀, m₁, -m₁} : Finset (Fin 2 → ℤ)) →
        4 * π ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) ≠ 4 * π ^ 2 := fun m hm heq ↦ by
      apply hm
      have h1 : (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 = 1 :=
        mul_left_cancel₀ h4pi.ne' (by simpa using heq)
      have hZ : (m 0) ^ 2 + (m 1) ^ 2 = 1 := by exact_mod_cast h1
      have hcases : ∀ x : ℤ, x ^ 2 ≤ 1 → x = -1 ∨ x = 0 ∨ x = 1 := fun x hx ↦ by
        rcases le_or_gt x 1 with h1' | h1' <;> rcases le_or_gt (-1) x with h2' | h2'
        · omega
        · nlinarith
        · nlinarith
        · nlinarith
      have hm_eq : m = ![m 0, m 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hm_eq]
      exact mem_torusFirstModes (m 0) (m 1)
        (hcases (m 0) (by nlinarith [sq_nonneg (m 1)]))
        (hcases (m 1) (by nlinarith [sq_nonneg (m 0)])) hZ
    let S : Finset (Fin 2 → ℤ) := {m₀, -m₀, m₁, -m₁}
    let α₀ := UnitAddTorus.mFourierCoeff uℂ m₀
    let β₀ := UnitAddTorus.mFourierCoeff uℂ (-m₀)
    let α₁ := UnitAddTorus.mFourierCoeff uℂ m₁
    let β₁ := UnitAddTorus.mFourierCoeff uℂ (-m₁)
    refine ⟨![0, (α₀ + β₀).re / √2, (β₀ - α₀).im / √2,
        (α₁ + β₁).re / √2, (β₁ - α₁).im / √2],
      fun b hb ↦ by fin_cases b <;> simp_all [torusFiveEigval], fun z ↦ ?_⟩
    let gS : TauCeti.UnitAddTorus.smoothFunctions (Fin 2) :=
      ∑ m ∈ S, UnitAddTorus.mFourierCoeff uℂ m • TauCeti.UnitAddTorus.mFourierSmooth m
    have heq : uℂ = gS := by
      refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq huℂ gS.2 fun n ↦ ?_
      rw [← TauCeti.UnitAddTorus.mFourierCoeffₗ_apply n gS, map_sum]
      simp_rw [map_smul, TauCeti.UnitAddTorus.mFourierCoeffₗ_apply,
        TauCeti.UnitAddTorus.coe_mFourierSmooth, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hn : n ∈ S
      · simp [Finset.sum_ite_eq, hn]
      · simp only [Finset.sum_ite_eq, hn, ↓reduceIte]
        exact mFourierCoeff_eq_zero_of_eigenvalue u (4 * π ^ 2) hu n (hS n hn)
    have hsqrt2_ne : (√2 : ℝ) ≠ 0 := by positivity
    have hpair : ∀ (m : Fin 2 → ℤ) (α β : ℂ),
        (α * UnitAddTorus.mFourier m z + β * UnitAddTorus.mFourier (-m) z).re =
          ((α + β).re / √2) * (√2 * torusCos m z) +
            ((β - α).im / √2) * (√2 * torusSin m z) := fun m α β ↦ by
      have hneg : UnitAddTorus.mFourier (-m) z = starRingEnd ℂ (UnitAddTorus.mFourier m z) :=
        UnitAddTorus.mFourier_neg
      rw [hneg]
      have hre : (α * UnitAddTorus.mFourier m z +
          β * starRingEnd ℂ (UnitAddTorus.mFourier m z)).re =
          (α + β).re * torusCos m z + (β - α).im * torusSin m z := by
        simp only [torusCos, torusSin, Complex.add_re, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, Complex.sub_im]
        ring
      rw [hre, ← mul_assoc, div_mul_cancel₀ _ hsqrt2_ne, ← mul_assoc, div_mul_cancel₀ _ hsqrt2_ne]
    have hS_expand : (gS : torusSpace → ℂ) z =
        α₀ * UnitAddTorus.mFourier m₀ z + β₀ * UnitAddTorus.mFourier (-m₀) z +
          (α₁ * UnitAddTorus.mFourier m₁ z + β₁ * UnitAddTorus.mFourier (-m₁) z) := by
      have d1 : m₀ ∉ ({-m₀, m₁, -m₁} : Finset (Fin 2 → ℤ)) := by decide
      have d2 : -m₀ ∉ ({m₁, -m₁} : Finset (Fin 2 → ℤ)) := by decide
      have d3 : m₁ ∉ ({-m₁} : Finset (Fin 2 → ℤ)) := by decide
      simp only [gS, S, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        TauCeti.UnitAddTorus.coe_mFourierSmooth, smul_eq_mul]
      rw [Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_insert d3, Finset.sum_singleton]
      ring
    have hz := congrArg Complex.re (congrFun heq z)
    rw [hS_expand, Complex.add_re, hpair m₀ α₀ β₀, hpair m₁ α₁ β₁] at hz
    simp only [uℂ, Complex.ofReal_re] at hz
    rw [hz]
    simp [Fin.sum_univ_five, torusFiveEigfun]
    ring

/-- First five orthonormal Laplace–Beltrami eigenfunctions on `UnitAddTorus (Fin 2)` with
eigenvalues `0, 4π², 4π², 4π², 4π²`:
`{1, √2 cos(2π θ₀), √2 sin(2π θ₀), √2 cos(2π θ₁), √2 sin(2π θ₁)}`. -/
def torusFiveEigenbasis : SpectralEigenbasis torusModel torusSpace 5 where
  eigval := torusFiveEigval
  eigval_nonneg := fun a ↦ by fin_cases a <;> dsimp [torusFiveEigval] <;> positivity
  eigfun := torusFiveEigfun
  isEigenfunction := torusFive_isEigenfunction
  orthonormal := torusFive_orthonormal
  eigenspaceSpan := torusFive_eigenspaceSpan

/-- Eigenvalues of `torusFiveEigenbasis`: `0, 4π², 4π², 4π², 4π²`. -/
@[simp]
theorem torusFiveEigenbasis_eigval (a : Fin 5) :
    torusFiveEigenbasis.eigval a =
      (![0, 4 * π ^ 2, 4 * π ^ 2, 4 * π ^ 2, 4 * π ^ 2] : Fin 5 → ℝ) a := by
  rfl

/-- Value of mode `1` of `torusFiveEigenbasis` at the origin `0` is `√2`. -/
theorem torusFiveEigenbasis_eigfun_one_zero :
    torusFiveEigenbasis.eigfun 1 0 = √2 := by
  have hz0 : (0 : torusSpace) = UnitAddTorus.ofEuclidean 2
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]) := by
    ext j
    rw [UnitAddTorus.ofEuclidean_apply]
    fin_cases j <;> rfl
  have hcos : torusCos m₀ 0 = 1 := by
    rw [hz0, ← Function.comp_apply (f := torusCos m₀), torusCos_ofEuclidean]
    change Real.cos
      (2 * π * torusPhase m₀ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0])) = 1
    have hp : torusPhase m₀ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]) = 0 := by
      simp [torusPhase, m₀]
    rw [hp, mul_zero, Real.cos_zero]
  change √2 * torusCos m₀ 0 = √2
  rw [hcos, mul_one]

/-- Mode `1` of `torusFiveEigenbasis` is not invariant under `torusSwap`. -/
theorem torusFiveEigenbasis_eigfun_one_ne_comp_swap :
    ((torusFiveEigenbasis.eigfun 1 : torusSpace → ℝ) ∘ torusSwap) ≠
      torusFiveEigenbasis.eigfun 1 := by
  intro heq
  let z₀ : torusSpace :=
    fun j ↦ if j = 0 then (0 : UnitAddCircle) else ((1 / 2 : ℝ) : UnitAddCircle)
  have hz := congrFun heq z₀
  have hL : torusFiveEigenbasis.eigfun 1 (torusSwap z₀) = -√2 := by
    have hsw : torusSwap z₀ = UnitAddTorus.ofEuclidean 2
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0]) := by
      ext j
      rw [UnitAddTorus.ofEuclidean_apply]
      fin_cases j <;> rfl
    have hcos : torusCos m₀ (torusSwap z₀) = -1 := by
      rw [hsw, ← Function.comp_apply (f := torusCos m₀), torusCos_ofEuclidean]
      change Real.cos
        (2 * π * torusPhase m₀ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0])) = -1
      have hp : torusPhase m₀ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0]) = 1 / 2 := by
        simp [torusPhase, m₀]
      rw [hp, show (2 * π * (1 / 2 : ℝ)) = π by ring, Real.cos_pi]
    change √2 * torusCos m₀ (torusSwap z₀) = -√2
    rw [hcos]
    ring
  have hR : torusFiveEigenbasis.eigfun 1 z₀ = √2 := by
    have hz0 : z₀ = UnitAddTorus.ofEuclidean 2
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2]) := by
      ext j
      rw [UnitAddTorus.ofEuclidean_apply]
      fin_cases j <;> rfl
    have hcos : torusCos m₀ z₀ = 1 := by
      rw [hz0, ← Function.comp_apply (f := torusCos m₀), torusCos_ofEuclidean]
      change Real.cos
        (2 * π * torusPhase m₀ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2])) = 1
      have hp : torusPhase m₀ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2]) = 0 := by
        simp [torusPhase, m₀]
      rw [hp, mul_zero, Real.cos_zero]
    change √2 * torusCos m₀ z₀ = √2
    rw [hcos, mul_one]
  simp only [Function.comp_apply] at hz
  rw [hL, hR] at hz
  have hpos : (0 : ℝ) < √2 := by positivity
  linarith

end Papers.arxiv_2204_13453

end

end
