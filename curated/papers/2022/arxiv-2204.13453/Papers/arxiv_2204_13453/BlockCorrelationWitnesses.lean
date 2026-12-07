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

public import Papers.arxiv_2204_13453.BlockCorrelation
public import Papers.arxiv_2204_13453.TorusEigenbasis
import Mathlib.Tactic.FinCases

/-!
# Block Correlation Positive Witnesses and Complex-Plane Degeneracy Counterexample

This module provides positive intended-domain instantiations of Theorem 3 (`thm:C_and_Q`,
`correlation_of_functional_map_blocks`) and `orientationPreserving_of_preconnected_single_span` on
`ℂ` and `UnitAddTorus (Fin 2)`, together with the zero-feature counterexample on `ℂ`, for Donati,
Corman, and Ovsjanikov (*Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape
Matching*, `arXiv:2204.13453v1`), proved under standard Lean axioms. Compact torus counterexamples
for `ℂ`-span sufficiency (`7sup_theorems.tex`, line 60) and bundle-map locality (`IsBundleMapOver`)
appear in `Papers/arxiv_2204_13453/BlockCorrelationCounterexamples.lean`.

## Main declarations

* `Papers.arxiv_2204_13453.complexRotI`,
  `Papers.arxiv_2204_13453.complexLinearFeat`,
  `Papers.arxiv_2204_13453.witness_blockCorrelation_complexPlane`: nontrivial positive witness of
  Theorem 3 on `ℂ` via isometric rotation `z ↦ I * z` and coordinate features `(Re, Im)`.
* `Papers.arxiv_2204_13453.torusOrientation`,
  `Papers.arxiv_2204_13453.torusCosMode`, `Papers.arxiv_2204_13453.torusSinMode`,
  `Papers.arxiv_2204_13453.mgradient_torusCosMode`,
  `Papers.arxiv_2204_13453.mgradient_torusSinMode`,
  `Papers.arxiv_2204_13453.torusOrientation_almostComplexStructure_apply`: flat torus
  orientation, almost complex structure, and trigonometric gradient formulas on
  `UnitAddTorus (Fin 2)`.
* `Papers.arxiv_2204_13453.torusFourTrigFeat`,
  `Papers.arxiv_2204_13453.denseRealGradientSpan_torusFourTrigFeat`,
  `Papers.arxiv_2204_13453.witness_blockCorrelation_torus`,
  `Papers.arxiv_2204_13453.witness_single_span_torus`: positive witnesses of Theorem 3 and
  `orientationPreserving_of_preconnected_single_span` on compact connected `UnitAddTorus (Fin 2)`
  using the four first-mode trigonometric features `{cos(2π θ₀), sin(2π θ₀), cos(2π θ₁),
  sin(2π θ₁)}`.
* `Papers.arxiv_2204_13453.complexConjIsometry`,
  `Papers.arxiv_2204_13453.counterexample_theorem3_zero_features_complexPlane`: zero-feature
  counterexample on `ℂ` with orientation-reversing `complexConjIsometry` and `Q = 0`.

## Source correspondence

* `3meth.tex` (Section 4.3.1, `thm:C_and_Q`) and
  `7sup_theorems.tex` (lines 36–61): positive witnesses and
  zero-feature counterexample documented in `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes` and `BlockCorrelationCounterexamples.lean` for the exact
non-degeneracy (`DenseRealGradientSpan` over `ℝ`) and bundle-map (`IsBundleMapOver`) errata in
Theorem 3 (`7sup_theorems.tex`, lines 36–61).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13453

open Bundle Filter MeasureTheory Module Set TauCeti TauCeti.Manifold UnitAddTorus
open scoped ContDiff FlatTorus InnerProductSpace Manifold Matrix Real Topology

/-! ### 1. Positive Witness on `ℂ` via Isometric Rotation -/

section ComplexPlanePositiveWitness

private def complexRotUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- Multiplication by `Complex.I` on `ℂ` as an orientation-preserving Riemannian self-isometry. -/
def complexRotI : TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ where
  toDiffeomorph := (complexMulCLE complexRotUnit).toDiffeomorph
  inner_mfderiv' := by
    intro x v w
    have hmf : ∀ u : TangentSpace 𝓘(ℝ, ℂ) x,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (complexMulCLE complexRotUnit).toDiffeomorph x u =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (complexMulCLE complexRotUnit x)).symm
            (Complex.I * NormedSpace.fromTangentSpace (𝕜 := ℝ) x u) := by
      intro u
      have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑(complexMulCLE complexRotUnit)) x =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ)
            (complexMulCLE complexRotUnit x)).symm.toContinuousLinearMap.comp
            ((complexMulCLE complexRotUnit).toContinuousLinearMap.comp
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap) := by
        rw [mfderiv_eq_fderiv, (complexMulCLE complexRotUnit).hasFDerivAt.fderiv]
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑(complexMulCLE complexRotUnit)) x u = _
      rw [h1]
      change (NormedSpace.fromTangentSpace (complexMulCLE complexRotUnit x)).symm
          (complexMulCLE complexRotUnit (NormedSpace.fromTangentSpace x u)) =
        (NormedSpace.fromTangentSpace (complexMulCLE complexRotUnit x)).symm
          (Complex.I * NormedSpace.fromTangentSpace x u)
      congr 1
      simp [complexRotUnit]
    change inner ℝ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (complexMulCLE complexRotUnit).toDiffeomorph x v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (complexMulCLE complexRotUnit).toDiffeomorph x w) =
      inner ℝ v w
    rw [hmf v, hmf w]
    change inner ℝ (Complex.I * NormedSpace.fromTangentSpace x v)
        (Complex.I * NormedSpace.fromTangentSpace x w) =
      inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w)
    simp [Complex.inner]

/-- Pointwise evaluation of `complexRotI`. -/
@[simp]
theorem complexRotI_apply (z : ℂ) : complexRotI z = Complex.I * z := by
  change (complexMulCLE complexRotUnit) z = Complex.I * z
  simp [complexRotUnit]

/-- Standard Euclidean coordinate features `(Re, Im)` on `ℂ`. -/
def complexLinearFeat : Fin 2 → C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ :=
  ![⟨Complex.reCLM, Complex.reCLM.contMDiff⟩, ⟨Complex.imCLM, Complex.imCLM.contMDiff⟩]

/-- Coordinatewise values of `complexLinearFeat`. -/
@[simp]
theorem complexLinearFeat_zero_apply (z : ℂ) : complexLinearFeat 0 z = z.re := by
  rfl

/-- Coordinatewise values of `complexLinearFeat`. -/
@[simp]
theorem complexLinearFeat_one_apply (z : ℂ) : complexLinearFeat 1 z = z.im := by
  rfl

private lemma mgradient_complexLinearFeat_zero (z : ℂ) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (complexLinearFeat 0) z =
      (NormedSpace.fromTangentSpace z).symm 1 := by
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  have hderiv : fderiv ℝ (complexLinearFeat 0 : ℂ → ℝ) z = Complex.reCLM :=
    Complex.reCLM.hasFDerivAt.fderiv
  change inner ℝ (1 : ℂ) (NormedSpace.fromTangentSpace z v) =
    mvfderiv 𝓘(ℝ, ℂ) (complexLinearFeat 0 : ℂ → ℝ) z v
  rw [mvfderiv_eq_fderiv, hderiv]
  simp [Complex.inner]

private lemma mgradient_complexLinearFeat_one (z : ℂ) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (complexLinearFeat 1) z =
      (NormedSpace.fromTangentSpace z).symm Complex.I := by
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  have hderiv : fderiv ℝ (complexLinearFeat 1 : ℂ → ℝ) z = Complex.imCLM :=
    Complex.imCLM.hasFDerivAt.fderiv
  change inner ℝ Complex.I (NormedSpace.fromTangentSpace z v) =
    mvfderiv 𝓘(ℝ, ℂ) (complexLinearFeat 1 : ℂ → ℝ) z v
  rw [mvfderiv_eq_fderiv, hderiv]
  simp [Complex.inner]

/-- Positive witness of Theorem 3 (`thm:C_and_Q`) on `ℂ` with the non-identity isometric `90°`
rotation `complexRotI` (`z ↦ I * z`) and coordinate features `(Re, Im)`. -/
theorem witness_blockCorrelation_complexPlane :
    let F_N := complexLinearFeat
    let F_M := fun r ↦ pullbackFunctionalMap complexRotI.toDiffeomorph (F_N r)
    let Q := pushforwardVectorField complexRotI.toDiffeomorph
    (∀ r, pullbackFunctionalMap complexRotI.toDiffeomorph (F_N r) = F_M r) ∧
      IsComplexLinearMap complexPlaneOrientation complexPlaneOrientation Q ∧
      IsBundleMapOver complexRotI.toDiffeomorph Q ∧
      TransfersGradients 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q F_M F_N ∧
      DenseRealGradientSpan 𝓘(ℝ, ℂ) F_M ∧
      Q = pushforwardVectorField complexRotI.toDiffeomorph ∧
      PushforwardInnerEq 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q complexRotI.toDiffeomorph ∧
      ∀ p, complexPlaneOrientation.IsOrientationPreservingAt complexPlaneOrientation
        complexRotI.toDiffeomorph p := by
  intro F_N F_M Q
  have hC : ∀ r, pullbackFunctionalMap complexRotI.toDiffeomorph (F_N r) = F_M r := fun _ ↦ rfl
  have hQ_lin : IsComplexLinearMap complexPlaneOrientation complexPlaneOrientation Q := by
    rw [pushforwardVectorField_isComplexLinear_iff]
    refine ⟨⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ zero_lt_one, fun x v w ↦ ?_⟩, fun x ↦ ?_⟩
    · rw [canonicalRiemannianMetric_inner, canonicalRiemannianMetric_inner, one_mul]
      exact complexRotI.inner_mfderiv x v w
    · let df : TangentSpace 𝓘(ℝ, ℂ) x ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (complexRotI x) :=
        (NormedSpace.fromTangentSpace x).trans
          ((complexMulCLE complexRotUnit).trans (NormedSpace.fromTangentSpace (complexRotI x)).symm)
      have hcoe : (complexRotI : ℂ → ℂ) = ⇑(complexMulCLE complexRotUnit) := by
        funext z
        rfl
      have hdf : (df : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (complexRotI x)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexRotI.toDiffeomorph x := by
        ext v
        rw [complexRotI.coe_toDiffeomorph, hcoe, mfderiv_eq_fderiv,
          (complexMulCLE complexRotUnit).hasFDerivAt.fderiv]
        rfl
      refine (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
        complexPlaneOrientation complexPlaneOrientation complexRotI.toDiffeomorph x df hdf).mpr ?_
      have ho : complexPlaneOrientation =
          complexPlaneOrientation.almostComplexStructure.orientation
            Complex.finrank_real_complex :=
        complexPlaneOrientation.almostComplexStructure_orientation_eq.symm
      rw [ho, TauCeti.SmoothAlmostComplexStructure.orientationAt_orientation,
        TauCeti.SmoothAlmostComplexStructure.orientationAt_orientation]
      refine TauCeti.AlmostComplexStructure.map_orientation
        (complexPlaneOrientation.almostComplexStructure.almostComplexStructureAt x)
        (complexPlaneOrientation.almostComplexStructure.almostComplexStructureAt (complexRotI x))
        _ _ _ fun v ↦ ?_
      simp only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        complexPlaneOrientation_almostComplexStructure, TauCeti.complexPlaneStandardJ_apply]
      simp [df, complexRotUnit]
  have hQ_bundle : IsBundleMapOver complexRotI.toDiffeomorph Q :=
    pushforwardVectorField_isBundleMapOver complexRotI.toDiffeomorph
  have hQ_grad : TransfersGradients 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q F_M F_N := by
    rw [transfersGradients_iff]
    intro r
    ext y
    obtain ⟨p, hp⟩ := complexRotI.toDiffeomorph.surjective y
    change complexRotI.toDiffeomorph p = y at hp
    subst hp
    rw [pushforwardVectorField_apply_self, mgradientField_apply, mgradientField_apply,
      complexRotI.coe_toDiffeomorph]
    exact mfderiv_mgradient_pullback complexRotI (F_N r) p
  have hDense : DenseRealGradientSpan 𝓘(ℝ, ℂ) F_M := by
    rw [denseRealGradientSpan_iff]
    have hEq : {p : ℂ | Submodule.span ℝ (Set.range fun r ↦
        TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (F_M r) p) = ⊤} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Submodule.eq_top_iff']
      intro v
      let w : TangentSpace 𝓘(ℝ, ℂ) (complexRotI p) :=
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexRotI.toDiffeomorph p v
      have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexRotI.toDiffeomorph p
          (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (F_M 0) p) =
          (NormedSpace.fromTangentSpace (complexRotI p)).symm 1 := by
        rw [complexRotI.coe_toDiffeomorph, mfderiv_mgradient_pullback complexRotI (F_N 0) p]
        exact mgradient_complexLinearFeat_zero (complexRotI p)
      have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexRotI.toDiffeomorph p
          (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (F_M 1) p) =
          (NormedSpace.fromTangentSpace (complexRotI p)).symm Complex.I := by
        rw [complexRotI.coe_toDiffeomorph, mfderiv_mgradient_pullback complexRotI (F_N 1) p]
        exact mgradient_complexLinearFeat_one (complexRotI p)
      have hw : w = (NormedSpace.fromTangentSpace (complexRotI p) w).re •
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexRotI.toDiffeomorph p
              (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (F_M 0) p) +
          (NormedSpace.fromTangentSpace (complexRotI p) w).im •
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexRotI.toDiffeomorph p
              (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (F_M 1) p) := by
        apply (NormedSpace.fromTangentSpace (complexRotI p)).injective
        rw [map_add, map_smul, map_smul, h0, h1]
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        simp only [Complex.real_smul, mul_one]
        exact (Complex.re_add_im _).symm
      let df := (complexRotI.isLocalRiemannianIsometry.isInvertible_mfderiv p).choose
      have hdf := (complexRotI.isLocalRiemannianIsometry.isInvertible_mfderiv p).choose_spec
      have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexRotI.toDiffeomorph p) := by
        rw [complexRotI.coe_toDiffeomorph, ← hdf]
        exact df.injective
      have hv_eq : v = (NormedSpace.fromTangentSpace (complexRotI p) w).re •
            TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (F_M 0) p +
          (NormedSpace.fromTangentSpace (complexRotI p) w).im •
            TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (F_M 1) p :=
        hinj (by rw [map_add, map_smul, map_smul]; exact hw)
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    rw [hEq]
    exact dense_univ
  have hres := correlation_of_functional_map_blocks complexRotI Q F_M F_N hC hQ_lin hQ_bundle
    hQ_grad hDense
  exact ⟨hC, hQ_lin, hQ_bundle, hQ_grad, hDense, hres⟩

end ComplexPlanePositiveWitness

/-! ### 2. Torus Orientation, Trigonometric Gradients, and Positive Witnesses on `UnitAddTorus` -/

section TorusToolsAndWitnesses

/-- The canonical flat orientation on `UnitAddTorus (Fin 2)`. -/
def torusOrientation : TauCeti.Manifold.Orientation torusModel torusSpace (Fin 2) :=
  TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))

/-- Definitional unfolding of `torusOrientation`. -/
theorem torusOrientation_def :
    torusOrientation = TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  rfl

/-- Cosine Fourier mode `z ↦ (UnitAddTorus.mFourier m z).re` on `UnitAddTorus (Fin 2)`. -/
def torusCosMode (m : Fin 2 → ℤ) : torusSpace → ℝ :=
  fun z ↦ (UnitAddTorus.mFourier m z).re

/-- Pointwise evaluation of `torusCosMode`. -/
theorem torusCosMode_apply (m : Fin 2 → ℤ) (z : torusSpace) :
    torusCosMode m z = (UnitAddTorus.mFourier m z).re := by
  rfl

/-- Sine Fourier mode `z ↦ (UnitAddTorus.mFourier m z).im` on `UnitAddTorus (Fin 2)`. -/
def torusSinMode (m : Fin 2 → ℤ) : torusSpace → ℝ :=
  fun z ↦ (UnitAddTorus.mFourier m z).im

/-- Pointwise evaluation of `torusSinMode`. -/
theorem torusSinMode_apply (m : Fin 2 → ℤ) (z : torusSpace) :
    torusSinMode m z = (UnitAddTorus.mFourier m z).im := by
  rfl

private def torusModePhase (m : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (m 0 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap) +
  (m 1 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)

private lemma mFourier_ofEuclidean_witness (m : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    UnitAddTorus.mFourier m (UnitAddTorus.ofEuclidean 2 x) =
      Complex.exp (↑(2 * π * torusModePhase m x) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    UnitAddTorus.ofEuclidean_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  simp only [torusModePhase, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  change 2 * ↑π * Complex.I * ↑(m 0) * ↑(x 0) / ↑(1 : ℝ) +
      2 * ↑π * Complex.I * ↑(m 1) * ↑(x 1) / ↑(1 : ℝ) =
    ↑(2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1)) * Complex.I
  push_cast
  ring

/-- Lifting `torusCosMode m` along `UnitAddTorus.ofEuclidean 2`. -/
theorem torusCosMode_ofEuclidean (m : Fin 2 → ℤ) :
    torusCosMode m ∘ UnitAddTorus.ofEuclidean 2 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.cos (2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1)) := by
  ext x
  change (UnitAddTorus.mFourier m (UnitAddTorus.ofEuclidean 2 x)).re =
    Real.cos (2 * π * torusModePhase m x)
  rw [mFourier_ofEuclidean_witness, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Lifting `torusSinMode m` along `UnitAddTorus.ofEuclidean 2`. -/
theorem torusSinMode_ofEuclidean (m : Fin 2 → ℤ) :
    torusSinMode m ∘ UnitAddTorus.ofEuclidean 2 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.sin (2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1)) := by
  ext x
  change (UnitAddTorus.mFourier m (UnitAddTorus.ofEuclidean 2 x)).im =
    Real.sin (2 * π * torusModePhase m x)
  rw [mFourier_ofEuclidean_witness, Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Smoothness of `torusCosMode m` on `UnitAddTorus (Fin 2)`. -/
theorem contMDiff_torusCosMode (m : Fin 2 → ℤ) :
    ContMDiff torusModel 𝓘(ℝ) ∞ (torusCosMode m) := by
  rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean, torusCosMode_ofEuclidean]
  change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * π * torusModePhase m x)
  exact Real.contDiff_cos.comp (contDiff_const.mul (torusModePhase m).contDiff)

/-- Smoothness of `torusSinMode m` on `UnitAddTorus (Fin 2)`. -/
theorem contMDiff_torusSinMode (m : Fin 2 → ℤ) :
    ContMDiff torusModel 𝓘(ℝ) ∞ (torusSinMode m) := by
  rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean, torusSinMode_ofEuclidean]
  change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * π * torusModePhase m x)
  exact Real.contDiff_sin.comp (contDiff_const.mul (torusModePhase m).contDiff)

private lemma mgradient_torusTrig_aux {u : torusSpace → ℝ}
    (hu : ContMDiff torusModel 𝓘(ℝ) ∞ u) (x : EuclideanSpace ℝ (Fin 2))
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hL : HasFDerivAt (u ∘ UnitAddTorus.ofEuclidean 2) L x)
    (w : TangentSpace torusModel (UnitAddTorus.ofEuclidean 2 x))
    (hw : ∀ v : Fin 2 → ℝ, w 0 * v 0 + w 1 * v 1 = L ((EuclideanSpace.equiv (Fin 2) ℝ).symm v)) :
    TauCeti.Manifold.mgradient torusModel u (UnitAddTorus.ofEuclidean 2 x) = w := by
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  have hcomp := mvfderiv_comp x (hu.mdifferentiable (by simp) (UnitAddTorus.ofEuclidean 2 x))
    (UnitAddTorus.hasMFDerivAt_ofEuclidean (n := 2) x).mdifferentiableAt
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) torusModel (UnitAddTorus.ofEuclidean 2) x
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) = v := by
    rw [UnitAddTorus.mfderiv_ofEuclidean_apply]
    rfl
  have hmvf : mvfderiv torusModel u (UnitAddTorus.ofEuclidean 2 x) v =
      L ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) := by
    have hap := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
      T ((EuclideanSpace.equiv (Fin 2) ℝ).symm v)) hcomp
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (u ∘ UnitAddTorus.ofEuclidean 2) x
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) =
      mvfderiv torusModel u (UnitAddTorus.ofEuclidean 2 x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) torusModel (UnitAddTorus.ofEuclidean 2) x
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm v)) at hap
    rw [hmf, mvfderiv_eq_fderiv, hL.fderiv] at hap
    exact hap.symm
  rw [UnitAddTorus.inner_flatTorus, Fin.sum_univ_two, hmvf]
  exact hw v

/-- Riemannian gradient of `torusCosMode m` at `UnitAddTorus.ofEuclidean 2 x`. -/
theorem mgradient_torusCosMode (m : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.mgradient torusModel (torusCosMode m) (UnitAddTorus.ofEuclidean 2 x) =
      ![-(2 * π * m 0) * Real.sin (2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1)),
        -(2 * π * m 1) * Real.sin (2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1))] := by
  have hL : HasFDerivAt (torusCosMode m ∘ UnitAddTorus.ofEuclidean 2)
      ((-Real.sin (2 * π * torusModePhase m x) * (2 * π)) • torusModePhase m) x := by
    rw [torusCosMode_ofEuclidean]
    have hc := (Real.hasDerivAt_cos (2 * π * torusModePhase m x)).comp_hasFDerivAt x
      ((torusModePhase m).hasFDerivAt.const_mul (2 * π))
    rw [smul_smul] at hc
    exact hc
  refine mgradient_torusTrig_aux (contMDiff_torusCosMode m) x _ hL _ fun v ↦ ?_
  have hph : ∀ y : EuclideanSpace ℝ (Fin 2),
      torusModePhase m y = (m 0 : ℝ) * y.ofLp 0 + (m 1 : ℝ) * y.ofLp 1 := fun _ ↦ rfl
  have hphv : torusModePhase m ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) =
      (m 0 : ℝ) * v 0 + (m 1 : ℝ) * v 1 := by
    rw [hph]
    rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, smul_eq_mul, hphv, hph]
  ring

/-- Riemannian gradient of `torusSinMode m` at `UnitAddTorus.ofEuclidean 2 x`. -/
theorem mgradient_torusSinMode (m : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.mgradient torusModel (torusSinMode m) (UnitAddTorus.ofEuclidean 2 x) =
      ![(2 * π * m 0) * Real.cos (2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1)),
        (2 * π * m 1) * Real.cos (2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1))] := by
  have hL : HasFDerivAt (torusSinMode m ∘ UnitAddTorus.ofEuclidean 2)
      ((Real.cos (2 * π * torusModePhase m x) * (2 * π)) • torusModePhase m) x := by
    rw [torusSinMode_ofEuclidean]
    have hc := (Real.hasDerivAt_sin (2 * π * torusModePhase m x)).comp_hasFDerivAt x
      ((torusModePhase m).hasFDerivAt.const_mul (2 * π))
    rw [smul_smul] at hc
    exact hc
  refine mgradient_torusTrig_aux (contMDiff_torusSinMode m) x _ hL _ fun v ↦ ?_
  have hph : ∀ y : EuclideanSpace ℝ (Fin 2),
      torusModePhase m y = (m 0 : ℝ) * y.ofLp 0 + (m 1 : ℝ) * y.ofLp 1 := fun _ ↦ rfl
  have hphv : torusModePhase m ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) =
      (m 0 : ℝ) * v 0 + (m 1 : ℝ) * v 1 := by
    rw [hph]
    rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, smul_eq_mul, hphv, hph]
  ring

/-- Almost complex structure of `torusOrientation` in flat coordinates `Fin 2 → ℝ` is the `90°`
counterclockwise rotation `(v₀, v₁) ↦ (-v₁, v₀)` at every point of `UnitAddTorus (Fin 2)`. -/
theorem torusOrientation_almostComplexStructure_apply (x : torusSpace)
    (v : TangentSpace torusModel x) :
    torusOrientation.almostComplexStructure x v = ![-v 1, v 0] := by
  let b₀ : Module.Basis (Fin 2) ℝ (TangentSpace torusModel x) := Pi.basisFun ℝ (Fin 2)
  have hb₀ : ∀ i j : Fin 2, b₀ i j = if i = j then 1 else 0 := fun i j ↦ by
    change (Pi.basisFun ℝ (Fin 2) i : Fin 2 → ℝ) j = _
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  let e₀ : Fin 2 → TangentSpace torusModel x := b₀
  have hb_orth : Orthonormal ℝ e₀ := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [UnitAddTorus.inner_flatTorus, Fin.sum_univ_two]
    change b₀ i 0 * b₀ j 0 + b₀ i 1 * b₀ j 1 = if i = j then 1 else 0
    fin_cases i <;> fin_cases j <;> simp [hb₀]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace torusModel x) :=
    b₀.toOrthonormalBasis hb_orth
  have hb_eq : ∀ k : Fin 2, (b k : Fin 2 → ℝ) = b₀ k := fun _ ↦ rfl
  have hb_ori : b.toBasis.orientation = torusOrientation.orientationAt x := by
    change (Pi.basisFun ℝ (Fin 2)).orientation =
      (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))).orientationAt x
    rw [TauCeti.orientationAt_torusOrientation]
  have hj0 : torusOrientation.almostComplexStructure x (b 0) = b 1 :=
    torusOrientation.almostComplexStructure_basis_zero x b hb_ori
  have hj1 : torusOrientation.almostComplexStructure x (b 1) = -b 0 := by
    rw [← hj0, torusOrientation.almostComplexStructure.apply_apply]
  have hv : v = v 0 • b 0 + v 1 • b 1 := funext fun i ↦ by
    change v i = v 0 * (b 0 : Fin 2 → ℝ) i + v 1 * (b 1 : Fin 2 → ℝ) i
    rw [hb_eq 0, hb_eq 1]
    fin_cases i <;> simp [hb₀]
  conv_lhs => rw [hv]
  change (torusOrientation.almostComplexStructure.toEndomorphism x) (v 0 • b 0 + v 1 • b 1) =
    ![-v 1, v 0]
  rw [map_add, map_smul, map_smul]
  change v 0 • torusOrientation.almostComplexStructure x (b 0) +
      v 1 • torusOrientation.almostComplexStructure x (b 1) = ![-v 1, v 0]
  rw [hj0, hj1]
  funext i
  change v 0 * (b 1 : Fin 2 → ℝ) i + v 1 * (-(b 0 : Fin 2 → ℝ) i) = ![-v 1, v 0] i
  rw [hb_eq 0, hb_eq 1]
  fin_cases i <;> simp [hb₀]

/-- Four smooth first-mode trigonometric features on `UnitAddTorus (Fin 2)`:
`cos(2π θ₀)`, `sin(2π θ₀)`, `cos(2π θ₁)`, and `sin(2π θ₁)`. -/
def torusFourTrigFeat : Fin 4 → C^∞⟮torusModel, torusSpace; ℝ⟯ :=
  ![⟨torusCosMode ![1, 0], contMDiff_torusCosMode ![1, 0]⟩,
    ⟨torusSinMode ![1, 0], contMDiff_torusSinMode ![1, 0]⟩,
    ⟨torusCosMode ![0, 1], contMDiff_torusCosMode ![0, 1]⟩,
    ⟨torusSinMode ![0, 1], contMDiff_torusSinMode ![0, 1]⟩]

/-- Coordinate `0` of `torusFourTrigFeat`. -/
theorem torusFourTrigFeat_zero :
    (torusFourTrigFeat 0 : torusSpace → ℝ) = torusCosMode ![1, 0] := by
  rfl

/-- Coordinate `1` of `torusFourTrigFeat`. -/
theorem torusFourTrigFeat_one :
    (torusFourTrigFeat 1 : torusSpace → ℝ) = torusSinMode ![1, 0] := by
  rfl

/-- Coordinate `2` of `torusFourTrigFeat`. -/
theorem torusFourTrigFeat_two :
    (torusFourTrigFeat 2 : torusSpace → ℝ) = torusCosMode ![0, 1] := by
  rfl

/-- Coordinate `3` of `torusFourTrigFeat`. -/
theorem torusFourTrigFeat_three :
    (torusFourTrigFeat 3 : torusSpace → ℝ) = torusSinMode ![0, 1] := by
  rfl

private lemma basis_mem_span_torusFourTrigFeat (p : torusSpace) :
    ((![1, 0] : TangentSpace torusModel p) ∈
      Submodule.span ℝ (Set.range fun r ↦
        TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat r) p)) ∧
    ((![0, 1] : TangentSpace torusModel p) ∈
      Submodule.span ℝ (Set.range fun r ↦
        TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat r) p)) := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 p
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  let S : Submodule ℝ (TangentSpace torusModel (UnitAddTorus.ofEuclidean 2 x)) :=
    Submodule.span ℝ (Set.range fun r ↦
      TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat r) (UnitAddTorus.ofEuclidean 2 x))
  have hg0 : TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 0)
      (UnitAddTorus.ofEuclidean 2 x) =
      ![-(2 * π) * Real.sin (2 * π * x 0), 0] := by
    simpa [torusFourTrigFeat] using mgradient_torusCosMode ![1, 0] x
  have hg1 : TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 1)
      (UnitAddTorus.ofEuclidean 2 x) =
      ![(2 * π) * Real.cos (2 * π * x 0), 0] := by
    simpa [torusFourTrigFeat] using mgradient_torusSinMode ![1, 0] x
  have hg2 : TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 2)
      (UnitAddTorus.ofEuclidean 2 x) =
      ![0, -(2 * π) * Real.sin (2 * π * x 1)] := by
    simpa [torusFourTrigFeat] using mgradient_torusCosMode ![0, 1] x
  have hg3 : TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 3)
      (UnitAddTorus.ofEuclidean 2 x) =
      ![0, (2 * π) * Real.cos (2 * π * x 1)] := by
    simpa [torusFourTrigFeat] using mgradient_torusSinMode ![0, 1] x
  have he0 : (![1, 0] : TangentSpace torusModel (UnitAddTorus.ofEuclidean 2 x)) =
      (-(Real.sin (2 * π * x 0) / (2 * π))) •
          TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 0)
            (UnitAddTorus.ofEuclidean 2 x) +
        (Real.cos (2 * π * x 0) / (2 * π)) •
          TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 1)
            (UnitAddTorus.ofEuclidean 2 x) := by
    rw [hg0, hg1]
    funext i
    fin_cases i
    · have hsc := Real.sin_sq_add_cos_sq (2 * π * x 0)
      change (1 : ℝ) = (-(Real.sin (2 * π * x 0) / (2 * π))) *
          (-(2 * π) * Real.sin (2 * π * x 0)) +
        (Real.cos (2 * π * x 0) / (2 * π)) * ((2 * π) * Real.cos (2 * π * x 0))
      field_simp [hpi]
      linarith
    · change (0 : ℝ) = (-(Real.sin (2 * π * x 0) / (2 * π))) * 0 +
        (Real.cos (2 * π * x 0) / (2 * π)) * 0
      ring
  have he1 : (![0, 1] : TangentSpace torusModel (UnitAddTorus.ofEuclidean 2 x)) =
      (-(Real.sin (2 * π * x 1) / (2 * π))) •
          TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 2)
            (UnitAddTorus.ofEuclidean 2 x) +
        (Real.cos (2 * π * x 1) / (2 * π)) •
          TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 3)
            (UnitAddTorus.ofEuclidean 2 x) := by
    rw [hg2, hg3]
    funext i
    fin_cases i
    · change (0 : ℝ) = (-(Real.sin (2 * π * x 1) / (2 * π))) * 0 +
        (Real.cos (2 * π * x 1) / (2 * π)) * 0
      ring
    · have hsc := Real.sin_sq_add_cos_sq (2 * π * x 1)
      change (1 : ℝ) = (-(Real.sin (2 * π * x 1) / (2 * π))) *
          (-(2 * π) * Real.sin (2 * π * x 1)) +
        (Real.cos (2 * π * x 1) / (2 * π)) * ((2 * π) * Real.cos (2 * π * x 1))
      field_simp [hpi]
      linarith
  have hm0 : TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 0)
      (UnitAddTorus.ofEuclidean 2 x) ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hm1 : TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 1)
      (UnitAddTorus.ofEuclidean 2 x) ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hm2 : TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 2)
      (UnitAddTorus.ofEuclidean 2 x) ∈ S := Submodule.subset_span ⟨2, rfl⟩
  have hm3 : TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat 3)
      (UnitAddTorus.ofEuclidean 2 x) ∈ S := Submodule.subset_span ⟨3, rfl⟩
  refine ⟨?_, ?_⟩
  · change (![1, 0] : TangentSpace torusModel (UnitAddTorus.ofEuclidean 2 x)) ∈ S
    rw [he0]
    exact S.add_mem (S.smul_mem _ hm0) (S.smul_mem _ hm1)
  · change (![0, 1] : TangentSpace torusModel (UnitAddTorus.ofEuclidean 2 x)) ∈ S
    rw [he1]
    exact S.add_mem (S.smul_mem _ hm2) (S.smul_mem _ hm3)

/-- At every point `p : UnitAddTorus (Fin 2)`, the gradients of `torusFourTrigFeat` span `T_p T²`
over `ℝ`. -/
theorem span_torusFourTrigFeat_eq_top (p : torusSpace) :
    Submodule.span ℝ (Set.range fun r ↦
      TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat r) p) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  obtain ⟨he0, he1⟩ := basis_mem_span_torusFourTrigFeat p
  let e₀ : TangentSpace torusModel p := ![1, 0]
  let e₁ : TangentSpace torusModel p := ![0, 1]
  have hv : v = v 0 • e₀ + v 1 • e₁ := funext fun i ↦ by
    fin_cases i
    · change v 0 = v 0 * 1 + v 1 * 0; ring
    · change v 1 = v 0 * 0 + v 1 * 1; ring
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)

/-- The gradients of `torusFourTrigFeat` satisfy `DenseRealGradientSpan` on
`UnitAddTorus (Fin 2)`. -/
theorem denseRealGradientSpan_torusFourTrigFeat :
    DenseRealGradientSpan torusModel torusFourTrigFeat := by
  rw [denseRealGradientSpan_iff]
  have hEq : {p : torusSpace | Submodule.span ℝ (Set.range fun r ↦
      TauCeti.Manifold.mgradient torusModel (torusFourTrigFeat r) p) = ⊤} = Set.univ := by
    ext p
    simp [span_torusFourTrigFeat_eq_top p]
  rw [hEq]
  exact dense_univ

/-- Positive witness of Theorem 3 (`thm:C_and_Q`) on the compact connected flat 2-torus
`UnitAddTorus (Fin 2)`. -/
theorem witness_blockCorrelation_torus :
    let φ := TauCeti.RiemannianIsometry.refl torusModel torusSpace
    let F_M := torusFourTrigFeat
    let F_N := torusFourTrigFeat
    let Q : SmoothVectorField torusModel torusSpace → SmoothVectorField torusModel torusSpace := id
    (∀ r, pullbackFunctionalMap φ.toDiffeomorph (F_N r) = F_M r) ∧
      IsComplexLinearMap torusOrientation torusOrientation Q ∧
      IsBundleMapOver φ.toDiffeomorph Q ∧
      TransfersGradients torusModel torusModel Q F_M F_N ∧
      DenseRealGradientSpan torusModel F_M ∧
      Q = pushforwardVectorField φ.toDiffeomorph ∧
      PushforwardInnerEq torusModel torusModel Q φ.toDiffeomorph ∧
      ∀ p, torusOrientation.IsOrientationPreservingAt torusOrientation φ.toDiffeomorph p := by
  intro φ F_M F_N Q
  have hC : ∀ r, pullbackFunctionalMap φ.toDiffeomorph (F_N r) = F_M r := fun r ↦ by
    ext z
    rw [pullbackFunctionalMap_apply, φ.coe_toDiffeomorph, TauCeti.RiemannianIsometry.refl_apply]
  have hQ_lin : IsComplexLinearMap torusOrientation torusOrientation Q :=
    (isComplexLinearMap_iff _ _ _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hQ_bundle : IsBundleMapOver φ.toDiffeomorph Q := by
    rw [isBundleMapOver_iff]
    intro h X
    have hcomp : h.comp φ.toDiffeomorph.symm.toContMDiffMap = h := by
      ext y
      rw [ContMDiffMap.comp_apply]
      have hsymm : (φ.toDiffeomorph.symm : torusSpace → torusSpace) y = y := by
        rw [← φ.coe_symm, show φ = TauCeti.RiemannianIsometry.refl torusModel torusSpace from rfl,
          TauCeti.RiemannianIsometry.symm_refl, TauCeti.RiemannianIsometry.refl_apply]
      change h ((φ.toDiffeomorph.symm : torusSpace → torusSpace) y) = h y
      rw [hsymm]
    rw [hcomp]
    rfl
  have hQ_grad : TransfersGradients torusModel torusModel Q F_M F_N :=
    (transfersGradients_iff _ _ _).mpr fun _ ↦ rfl
  have hDense := denseRealGradientSpan_torusFourTrigFeat
  exact ⟨hC, hQ_lin, hQ_bundle, hQ_grad, hDense,
    correlation_of_functional_map_blocks φ Q F_M F_N hC hQ_lin hQ_bundle hQ_grad hDense⟩

/-- Positive witness of `orientationPreserving_of_preconnected_single_span` on compact connected
`UnitAddTorus (Fin 2)`. -/
theorem witness_single_span_torus :
    ∀ p : torusSpace, torusOrientation.IsOrientationPreservingAt torusOrientation
      (TauCeti.RiemannianIsometry.refl torusModel torusSpace).toDiffeomorph p :=
  orientationPreserving_of_preconnected_single_span
    (TauCeti.RiemannianIsometry.refl torusModel torusSpace) id torusFourTrigFeat torusFourTrigFeat
    (fun r ↦ by
      ext z
      rw [pullbackFunctionalMap_apply,
        (TauCeti.RiemannianIsometry.refl torusModel torusSpace).coe_toDiffeomorph,
        TauCeti.RiemannianIsometry.refl_apply])
    ((isComplexLinearMap_iff _ _ _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
    ((isBundleMapOver_iff _ _).mpr fun h X ↦ by
      let φr := TauCeti.RiemannianIsometry.refl torusModel torusSpace
      have hcomp : h.comp φr.toDiffeomorph.symm.toContMDiffMap = h := by
        ext y
        rw [ContMDiffMap.comp_apply]
        have hsymm : (φr.toDiffeomorph.symm : torusSpace → torusSpace) y = y := by
          rw [← φr.coe_symm]
          dsimp only [φr]
          rw [TauCeti.RiemannianIsometry.symm_refl, TauCeti.RiemannianIsometry.refl_apply]
        change h ((φr.toDiffeomorph.symm : torusSpace → torusSpace) y) = h y
        rw [hsymm]
      rw [hcomp]
      rfl)
    ((transfersGradients_iff _ _ _).mpr fun _ ↦ rfl) ⟨0, span_torusFourTrigFeat_eq_top 0⟩

end TorusToolsAndWitnesses

/-! ### 3. Counterexamples to Unqualified Theorem 3 (`README.md#formalization-notes`) -/

section Theorem3Counterexamples

/-- Complex conjugation `TauCeti.complexConjDiffeomorph` as an orientation-reversing Riemannian
self-isometry of `ℂ`. -/
def complexConjIsometry : TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ where
  toDiffeomorph := TauCeti.complexConjDiffeomorph
  inner_mfderiv' := by
    intro x v w
    rw [TauCeti.mfderiv_complexConjDiffeomorph, TauCeti.mfderiv_complexConjDiffeomorph]
    change inner ℝ (starRingEnd ℂ (NormedSpace.fromTangentSpace x v))
        (starRingEnd ℂ (NormedSpace.fromTangentSpace x w)) =
      inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w)
    simp [Complex.inner]

/-- **Counterexample 1 (zero features)**: on `ℂ` with `φ = complexConjIsometry`, `F_M = F_N = 0`,
and `Q = 0`, `C(F_N) = F_M`, `Q` is a complex-linear bundle map over `φ`, and `TransfersGradients`
holds, yet `¬ IsPushforwardMap`, `¬ PushforwardInnerEq`, and `φ` is everywhere
orientation-reversing. -/
theorem counterexample_theorem3_zero_features_complexPlane :
    let F_M : Fin 1 → C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ := fun _ ↦ 0
    let F_N : Fin 1 → C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ := fun _ ↦ 0
    let Q : SmoothVectorField 𝓘(ℝ, ℂ) ℂ → SmoothVectorField 𝓘(ℝ, ℂ) ℂ := fun _ ↦ 0
    (∀ r, pullbackFunctionalMap complexConjIsometry.toDiffeomorph (F_N r) = F_M r) ∧
      IsComplexLinearMap complexPlaneOrientation complexPlaneOrientation Q ∧
      IsBundleMapOver complexConjIsometry.toDiffeomorph Q ∧
      TransfersGradients 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q F_M F_N ∧
      ¬ IsPushforwardMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q ∧
      ¬ PushforwardInnerEq 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q complexConjIsometry.toDiffeomorph ∧
      ∀ p, complexPlaneOrientation.IsOrientationReversingAt complexPlaneOrientation
        complexConjIsometry.toDiffeomorph p ∧
        ¬ complexPlaneOrientation.IsOrientationPreservingAt complexPlaneOrientation
          complexConjIsometry.toDiffeomorph p := by
  intro F_M F_N Q
  refine ⟨fun _ ↦ by ext z; rw [pullbackFunctionalMap_apply]; rfl, ?_, ?_, ?_, ?_, ?_, fun p ↦ ?_⟩
  · rw [isComplexLinearMap_iff]
    exact ⟨fun _ _ ↦ by simp [Q], fun _ _ ↦ by simp [Q]⟩
  · rw [isBundleMapOver_iff]
    intro h X
    ext y
    simp [Q]
  · rw [transfersGradients_iff]
    intro r
    ext y
    rw [mgradientField_apply]
    change (0 : TangentSpace 𝓘(ℝ, ℂ) y) =
      TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (fun _ : ℂ ↦ (0 : ℝ)) y
    rw [TauCeti.Manifold.mgradient_const]
    rfl
  · rw [isPushforwardMap_iff_pointwise]
    rintro ⟨ψ, hψ⟩
    let X₁ : SmoothVectorField 𝓘(ℝ, ℂ) ℂ := mgradientField 𝓘(ℝ, ℂ) (complexLinearFeat 0)
    have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ 0 (X₁ 0) = 0 := (hψ X₁ 0).symm
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ 0) ∘SL
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ 0 =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) 0) := by
      rw [← mfderiv_comp 0 (ψ.symm.contMDiff.mdifferentiable (by simp) (ψ 0))
        (ψ.contMDiff.mdifferentiable (by simp) 0)]
      have hid : ((ψ.symm : ℂ → ℂ) ∘ (ψ : ℂ → ℂ)) = id := funext ψ.symm_apply_apply
      rw [hid, mfderiv_id]
    have h1 : X₁ 0 = (0 : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)) := by
      have happ := congrArg (fun T : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) →L[ℝ]
          TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) ↦ T (X₁ 0)) hcomp
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ 0)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ 0 (X₁ 0)) = X₁ 0 at happ
      rw [h0, ContinuousLinearMap.map_zero] at happ
      exact happ.symm
    have hX₁ : X₁ 0 = (NormedSpace.fromTangentSpace (0 : ℂ)).symm 1 := by
      rw [mgradientField_apply]
      exact mgradient_complexLinearFeat_zero 0
    have h1' := congrArg (NormedSpace.fromTangentSpace (0 : ℂ)) h1
    rw [hX₁, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.map_zero] at h1'
    exact one_ne_zero h1'
  · intro hinner
    let X₁ : SmoothVectorField 𝓘(ℝ, ℂ) ℂ := mgradientField 𝓘(ℝ, ℂ) (complexLinearFeat 0)
    have hpt := (pushforwardInnerEq_iff Q complexConjIsometry.toDiffeomorph).mp hinner
      X₁ (complexLinearFeat 0) 0
    have hm : (complexLinearFeat 0 : ℂ → ℝ) ∘ complexConjIsometry.toDiffeomorph =
        (complexLinearFeat 0 : ℂ → ℝ) := by
      ext z
      change (starRingEnd ℂ z).re = z.re
      simp
    have hX₁0 : X₁ 0 = (NormedSpace.fromTangentSpace (0 : ℂ)).symm 1 := by
      rw [mgradientField_apply]
      exact mgradient_complexLinearFeat_zero 0
    have hL : inner ℝ (X₁ 0) (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ)
        ((complexLinearFeat 0 : ℂ → ℝ) ∘ complexConjIsometry.toDiffeomorph) 0) = 1 := by
      rw [hm, hX₁0, mgradient_complexLinearFeat_zero]
      change inner ℝ (1 : ℂ) (1 : ℂ) = 1
      simp
    have hR : inner ℝ (Q X₁ (complexConjIsometry.toDiffeomorph 0))
        (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (complexLinearFeat 0)
          (complexConjIsometry.toDiffeomorph 0)) = 0 := by
      simp [Q]
    rw [hL, hR] at hpt
    norm_num at hpt
  · refine ⟨?_, ?_⟩
    · have hnot := TauCeti.not_isOrientationPreservingAt_conj_complex p
      rw [← complexPlaneOrientation_def] at hnot
      let e : TangentSpace 𝓘(ℝ, ℂ) p ≃L[ℝ]
          TangentSpace 𝓘(ℝ, ℂ) (TauCeti.complexConjDiffeomorph p) :=
        (NormedSpace.fromTangentSpace p).trans
          (Complex.conjCLE.trans
            (NormedSpace.fromTangentSpace (TauCeti.complexConjDiffeomorph p)).symm)
      have he : (e : TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ]
            TangentSpace 𝓘(ℝ, ℂ) (TauCeti.complexConjDiffeomorph p)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) TauCeti.complexConjDiffeomorph p := by
        ext v
        exact (TauCeti.mfderiv_complexConjDiffeomorph p v).symm
      rcases complexPlaneOrientation.isOrientationPreservingAt_or_isOrientationReversingAt
          complexPlaneOrientation TauCeti.complexConjDiffeomorph p e he with h | h
      · exact False.elim (hnot h)
      · exact h
    · rw [complexPlaneOrientation_def]
      exact TauCeti.not_isOrientationPreservingAt_conj_complex p

end Theorem3Counterexamples

end Papers.arxiv_2204_13453
