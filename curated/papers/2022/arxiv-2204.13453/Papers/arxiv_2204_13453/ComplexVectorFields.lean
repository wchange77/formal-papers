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

public import PaperLib.Geometry.Complex.RiemannianSurface
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Complex Tangent Vector Fields and Pushforwards on Oriented Surfaces

This module defines smooth tangent vector fields, Riemannian gradient fields, the orientation-
induced complex scalar action on tangent spaces and smooth vector fields, complex-linear vector
field maps ($Q$-maps), tangent bundle pushforwards along diffeomorphisms, and the weak gradient
adjoint equation from Donati, Corman, and Ovsjanikov (*Deep Orientation-Aware Functional Maps:
Tackling Symmetry Issues in Shape Matching*, `arXiv:2204.13453v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2204_13453.SmoothVectorField`: smooth sections of the tangent bundle of a
  smooth manifold.
* `Papers.arxiv_2204_13453.mgradientField`: the Riemannian gradient of a smooth scalar function
  as a `SmoothVectorField`, with `mgradientField_def` and `mgradientField_apply`.
* `Papers.arxiv_2204_13453.complexSmulTangent`, `Papers.arxiv_2204_13453.complexSmul`:
  pointwise and global complex scalar multiplication on tangent spaces and smooth vector fields
  induced by an orientation on a Riemannian surface, with algebraic API.
* `Papers.arxiv_2204_13453.IsComplexLinearMap`: $\mathbb{C}$-linearity of maps between smooth
  vector field spaces, with `isComplexLinearMap_iff` and `isComplexLinearMap_iff_add_real_I`.
* `Papers.arxiv_2204_13453.pushforwardVectorField`,
  `Papers.arxiv_2204_13453.IsPushforwardMap`, `Papers.arxiv_2204_13453.PushforwardInnerEq`:
  tangent bundle pushforward along a diffeomorphism, the pushforward predicate, and the weak
  gradient inner-product equation.

## Source correspondence

* `2backg.tex`:
  * Section 3.2 (`sec:backg_QMaps`), Eq. `\eqref{eq:defdT}`: `SmoothVectorField`,
    `complexSmul`, `IsComplexLinearMap`, `pushforwardVectorField`, `IsPushforwardMap`,
    `PushforwardInnerEq`.

## Formalization Notes

None.
-/

public section

open Bundle Filter Module Set
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2204_13453

/-! ### Smooth vector fields, gradient fields, and complex structure -/

/-- A smooth tangent vector field on a smooth manifold `M`, modelled as a `C^∞` section of the
tangent bundle `TM`. -/
abbrev SmoothVectorField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :=
  ContMDiffSection I E ∞ (TangentSpace I : M → Type _)

section GradientField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The Riemannian gradient of a smooth scalar function `f : C^∞⟮I, M; ℝ⟯`, bundled as a smooth
tangent vector field on `M`. -/
def mgradientField (f : C^∞⟮I, M; ℝ⟯) : SmoothVectorField I M where
  toFun := TauCeti.Manifold.mgradient I f
  contMDiff_toFun := by
    let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold I ∞ M›
    have hf : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) f := by simpa using f.contMDiff
    exact TauCeti.Manifold.contMDiff_mgradient (I := I) (n := ∞) hf

/-- Coercion of `mgradientField I f` to a function on `M`. -/
theorem mgradientField_def (f : C^∞⟮I, M; ℝ⟯) :
    (mgradientField I f : (x : M) → TangentSpace I x) = TauCeti.Manifold.mgradient I f := by
  rfl

/-- Evaluating `mgradientField I f` at `x` returns `TauCeti.Manifold.mgradient I f x`. -/
@[simp]
theorem mgradientField_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    mgradientField I f x = TauCeti.Manifold.mgradient I f x := by
  rfl

end GradientField

section ComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Complex scalar multiplication on the tangent fiber `T_x M` of an oriented Riemannian surface
`(M, o)`, given by `z • v = z.re • v + z.im • J_x v` where `J = o.almostComplexStructure`. -/
def complexSmulTangent
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (z : ℂ)
    (v : TangentSpace I x) : TangentSpace I x :=
  z.re • v + z.im • o.almostComplexStructure x v

/-- Definitional unfolding of `complexSmulTangent`. -/
theorem complexSmulTangent_def
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (z : ℂ)
    (v : TangentSpace I x) :
    complexSmulTangent o x z v = z.re • v + z.im • o.almostComplexStructure x v := by
  rfl

/-- Complex scalar multiplication by `1` on a tangent fiber is the identity. -/
@[simp]
theorem complexSmulTangent_one
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (v : TangentSpace I x) :
    complexSmulTangent o x 1 v = v := by
  simp [complexSmulTangent]

/-- Complex scalar multiplication by `Complex.I` on a tangent fiber is the canonical almost
complex structure `o.almostComplexStructure x`. -/
@[simp]
theorem complexSmulTangent_I
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (v : TangentSpace I x) :
    complexSmulTangent o x Complex.I v = o.almostComplexStructure x v := by
  simp [complexSmulTangent]

/-- Complex scalar multiplication by `0` on a tangent fiber is `0`. -/
@[simp]
theorem complexSmulTangent_zero_left
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (v : TangentSpace I x) :
    complexSmulTangent o x 0 v = 0 := by
  simp [complexSmulTangent]

/-- Complex scalar multiplication on any tangent fiber maps `0` to `0`. -/
@[simp]
theorem complexSmulTangent_zero_right
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (z : ℂ) :
    complexSmulTangent o x z 0 = 0 := by
  simp [complexSmulTangent]

/-- Complex scalar multiplication on a tangent fiber distributes over vector addition. -/
theorem complexSmulTangent_add
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (z : ℂ)
    (v w : TangentSpace I x) :
    complexSmulTangent o x z (v + w) =
      complexSmulTangent o x z v + complexSmulTangent o x z w := by
  simp only [complexSmulTangent, smul_add, map_add]
  abel

/-- Complex scalar multiplication on a tangent fiber distributes over complex scalar addition. -/
theorem add_complexSmulTangent
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (z w : ℂ)
    (v : TangentSpace I x) :
    complexSmulTangent o x (z + w) v =
      complexSmulTangent o x z v + complexSmulTangent o x w v := by
  simp only [complexSmulTangent, Complex.add_re, Complex.add_im, add_smul]
  abel

/-- Complex scalar multiplication on a tangent fiber is associative with respect to complex
multiplication. -/
theorem mul_complexSmulTangent
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (z w : ℂ)
    (v : TangentSpace I x) :
    complexSmulTangent o x (z * w) v =
      complexSmulTangent o x z (complexSmulTangent o x w v) := by
  simp only [complexSmulTangent, Complex.mul_re, Complex.mul_im, map_add, map_smul,
    o.almostComplexStructure.apply_apply, smul_neg]
  module

/-- Complex scalar multiplication by a real scalar on a tangent fiber agrees with real scalar
multiplication. -/
@[simp]
theorem complexSmulTangent_real
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (x : M) (r : ℝ)
    (v : TangentSpace I x) :
    complexSmulTangent o x (r : ℂ) v = r • v := by
  simp [complexSmulTangent]

/-- Pointwise complex scalar multiplication on smooth vector fields of an oriented Riemannian
surface `(M, o)`. -/
def complexSmul
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (z : ℂ)
    (X : SmoothVectorField I M) : SmoothVectorField I M where
  toFun x := complexSmulTangent o x z (X x)
  contMDiff_toFun :=
    X.contMDiff.const_smul_section.add_section
      (o.almostComplexStructure.contMDiff_apply (b := id) X.contMDiff).const_smul_section

/-- Coercion of `complexSmul o z X` to a section on `M`. -/
theorem complexSmul_def
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (z : ℂ)
    (X : SmoothVectorField I M) :
    (complexSmul o z X : (x : M) → TangentSpace I x) =
      fun x ↦ complexSmulTangent o x z (X x) := by
  rfl

/-- Pointwise evaluation of `complexSmul`. -/
@[simp]
theorem complexSmul_apply
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (z : ℂ)
    (X : SmoothVectorField I M) (x : M) :
    complexSmul o z X x = complexSmulTangent o x z (X x) := by
  rfl

/-- Complex scalar multiplication by `1` on smooth vector fields is the identity. -/
@[simp]
theorem complexSmul_one
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (X : SmoothVectorField I M) :
    complexSmul o 1 X = X := by
  ext x
  simp

/-- Complex scalar multiplication by `Complex.I` on smooth vector fields applies
`o.almostComplexStructure` pointwise. -/
@[simp]
theorem complexSmul_I
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (X : SmoothVectorField I M) :
    complexSmul o Complex.I X =
      ⟨fun x ↦ o.almostComplexStructure x (X x),
        o.almostComplexStructure.contMDiff_apply (b := id) X.contMDiff⟩ := by
  ext x
  simp

/-- Complex scalar multiplication by `0` on smooth vector fields is `0`. -/
@[simp]
theorem complexSmul_zero_left
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (X : SmoothVectorField I M) :
    complexSmul o 0 X = 0 := by
  ext x
  simp

/-- Complex scalar multiplication on smooth vector fields maps `0` to `0`. -/
@[simp]
theorem complexSmul_zero_right
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (z : ℂ) :
    complexSmul o z 0 = 0 := by
  ext x
  simp

/-- Complex scalar multiplication on smooth vector fields distributes over vector field
addition. -/
theorem complexSmul_add
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (z : ℂ)
    (X Y : SmoothVectorField I M) :
    complexSmul o z (X + Y) = complexSmul o z X + complexSmul o z Y := by
  ext x
  simp [complexSmulTangent_add]

/-- Complex scalar multiplication on smooth vector fields distributes over complex scalar
addition. -/
theorem add_complexSmul
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (z w : ℂ)
    (X : SmoothVectorField I M) :
    complexSmul o (z + w) X = complexSmul o z X + complexSmul o w X := by
  ext x
  simp [add_complexSmulTangent]

/-- Complex scalar multiplication on smooth vector fields is associative with respect to complex
multiplication. -/
theorem mul_complexSmul
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (z w : ℂ)
    (X : SmoothVectorField I M) :
    complexSmul o (z * w) X = complexSmul o z (complexSmul o w X) := by
  ext x
  simp [mul_complexSmulTangent]

/-- Complex scalar multiplication by a real scalar on smooth vector fields agrees with real scalar
multiplication. -/
theorem complexSmul_real
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) (r : ℝ)
    (X : SmoothVectorField I M) :
    complexSmul o (r : ℂ) X = r • X := by
  ext x
  simp

end ComplexStructure

section ComplexLinearMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
  [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]

/-- A map `Q : SmoothVectorField I M → SmoothVectorField I' N` between smooth vector field spaces
on oriented Riemannian surfaces `(M, o)` and `(N, o')` is **complex-linear** if it is additive
and commutes with complex scalar multiplication `complexSmul`. -/
def IsComplexLinearMap
    (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (o' : TauCeti.Manifold.Orientation I' N (Fin 2))
    (Q : SmoothVectorField I M → SmoothVectorField I' N) : Prop :=
  (∀ X Y, Q (X + Y) = Q X + Q Y) ∧ (∀ (z : ℂ) X, Q (complexSmul o z X) = complexSmul o' z (Q X))

/-- Definitional unfolding of `IsComplexLinearMap`. -/
theorem isComplexLinearMap_def
    (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (o' : TauCeti.Manifold.Orientation I' N (Fin 2))
    (Q : SmoothVectorField I M → SmoothVectorField I' N) :
    IsComplexLinearMap o o' Q =
      ((∀ X Y, Q (X + Y) = Q X + Q Y) ∧
        (∀ (z : ℂ) X, Q (complexSmul o z X) = complexSmul o' z (Q X))) := by
  rfl

/-- Characterization of `IsComplexLinearMap`. -/
@[simp]
theorem isComplexLinearMap_iff
    (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (o' : TauCeti.Manifold.Orientation I' N (Fin 2))
    (Q : SmoothVectorField I M → SmoothVectorField I' N) :
    IsComplexLinearMap o o' Q ↔
      (∀ X Y, Q (X + Y) = Q X + Q Y) ∧
        (∀ (z : ℂ) X, Q (complexSmul o z X) = complexSmul o' z (Q X)) := by
  rfl

/-- A complex-linear map on smooth vector fields preserves addition. -/
theorem IsComplexLinearMap.map_add
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hQ : IsComplexLinearMap o o' Q) (X Y : SmoothVectorField I M) :
    Q (X + Y) = Q X + Q Y :=
  hQ.1 X Y

/-- A complex-linear map on smooth vector fields maps `0` to `0`. -/
theorem IsComplexLinearMap.map_zero
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hQ : IsComplexLinearMap o o' Q) :
    Q 0 = 0 := by
  have h := hQ.2 0 0
  simpa using h

/-- A complex-linear map on smooth vector fields is `ℝ`-homogeneous. -/
theorem IsComplexLinearMap.map_smul_real
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hQ : IsComplexLinearMap o o' Q) (r : ℝ) (X : SmoothVectorField I M) :
    Q (r • X) = r • Q X := by
  rw [← complexSmul_real o r X, hQ.2 (r : ℂ) X, complexSmul_real]

/-- A complex-linear map on smooth vector fields preserves negation. -/
theorem IsComplexLinearMap.map_neg
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hQ : IsComplexLinearMap o o' Q) (X : SmoothVectorField I M) :
    Q (-X) = -Q X := by
  simpa using hQ.map_smul_real (-1 : ℝ) X

/-- A complex-linear map on smooth vector fields preserves subtraction. -/
theorem IsComplexLinearMap.map_sub
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hQ : IsComplexLinearMap o o' Q) (X Y : SmoothVectorField I M) :
    Q (X - Y) = Q X - Q Y := by
  rw [sub_eq_add_neg, hQ.map_add, hQ.map_neg, sub_eq_add_neg]

/-- A complex-linear map on smooth vector fields intertwines the canonical almost complex
structures `o.almostComplexStructure` and `o'.almostComplexStructure`. -/
theorem IsComplexLinearMap.map_almostComplexStructure
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hQ : IsComplexLinearMap o o' Q) (X : SmoothVectorField I M) (y : N) :
    Q ⟨fun x ↦ o.almostComplexStructure x (X x),
        o.almostComplexStructure.contMDiff_apply (b := id) X.contMDiff⟩ y =
      o'.almostComplexStructure y (Q X y) := by
  have h := congrArg (fun Y : SmoothVectorField I' N ↦ Y y) (hQ.2 Complex.I X)
  simpa using h

/-- A map between smooth vector field spaces is complex-linear if and only if it is additive,
`ℝ`-homogeneous, and commutes with complex multiplication by `Complex.I`. -/
theorem isComplexLinearMap_iff_add_real_I
    (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (o' : TauCeti.Manifold.Orientation I' N (Fin 2))
    (Q : SmoothVectorField I M → SmoothVectorField I' N) :
    IsComplexLinearMap o o' Q ↔
      (∀ X Y, Q (X + Y) = Q X + Q Y) ∧
      (∀ (r : ℝ) X, Q (r • X) = r • Q X) ∧
      (∀ X, Q (complexSmul o Complex.I X) = complexSmul o' Complex.I (Q X)) := by
  refine ⟨fun hQ ↦ ⟨hQ.map_add, hQ.map_smul_real, fun X ↦ hQ.2 Complex.I X⟩, ?_⟩
  rintro ⟨hadd, hreal, hI⟩
  refine ⟨hadd, fun z X ↦ ?_⟩
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [hz, add_complexSmul, mul_complexSmul, complexSmul_real, complexSmul_real,
    hadd, hreal, hreal, hI, ← complexSmul_real, ← complexSmul_real,
    ← mul_complexSmul, ← add_complexSmul]

end ComplexLinearMap

/-! ### Pushforward of smooth vector fields and weak gradient equation -/

section Pushforward

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- The **pushforward** `dφ(X)` of a smooth vector field `X` along a smooth diffeomorphism
`φ : Diffeomorph I I' M N ∞`, defined at `y : N` by `mfderiv I I' φ (φ.symm y) (X (φ.symm y))`. -/
def pushforwardVectorField
    (φ : Diffeomorph I I' M N ∞) (X : SmoothVectorField I M) : SmoothVectorField I' N where
  toFun y := mfderiv I I' φ (φ.symm y) (X (φ.symm y))
  contMDiff_toFun := by
    have h1 : ContMDiff I' I.tangent ∞
        (fun y ↦ TotalSpace.mk' E (φ.symm y) (X (φ.symm y))) :=
      X.contMDiff.comp φ.symm.contMDiff
    have h2 : ContMDiff I' I'.tangent ∞
        (fun y ↦ tangentMap I I' φ (TotalSpace.mk' E (φ.symm y) (X (φ.symm y)))) :=
      (φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp h1
    refine h2.congr fun y ↦ ?_
    exact Bundle.TotalSpace.ext (φ.apply_symm_apply y).symm HEq.rfl

/-- Coercion of `pushforwardVectorField φ X` to a section on `N`. -/
theorem pushforwardVectorField_def
    (φ : Diffeomorph I I' M N ∞) (X : SmoothVectorField I M) :
    (pushforwardVectorField φ X : (y : N) → TangentSpace I' y) =
      fun y ↦ mfderiv I I' φ (φ.symm y) (X (φ.symm y)) := by
  rfl

/-- Pointwise evaluation of `pushforwardVectorField`. -/
@[simp]
theorem pushforwardVectorField_apply
    (φ : Diffeomorph I I' M N ∞) (X : SmoothVectorField I M) (y : N) :
    pushforwardVectorField φ X y = mfderiv I I' φ (φ.symm y) (X (φ.symm y)) := by
  rfl

/-- Pointwise evaluation of `pushforwardVectorField φ X` at `φ p` simplifies to
`mfderiv I I' φ p (X p)`. -/
@[simp 1100]
theorem pushforwardVectorField_apply_self
    (φ : Diffeomorph I I' M N ∞) (X : SmoothVectorField I M) (p : M) :
    pushforwardVectorField φ X (φ p) = mfderiv I I' φ p (X p) := by
  have h : ∀ q : M, q = p →
      (mfderiv I I' φ q (X q) : TangentSpace I' (φ p)) = mfderiv I I' φ p (X p) := by
    rintro q rfl
    rfl
  exact h (φ.symm (φ p)) (φ.symm_apply_apply p)

/-- Vector-field pushforward preserves addition. -/
@[simp]
theorem pushforwardVectorField_add
    (φ : Diffeomorph I I' M N ∞) (X Y : SmoothVectorField I M) :
    pushforwardVectorField φ (X + Y) =
      pushforwardVectorField φ X + pushforwardVectorField φ Y := by
  ext y
  obtain ⟨p, hp⟩ := φ.surjective y
  change φ p = y at hp
  subst hp
  simp

/-- Vector-field pushforward commutes with real scalar multiplication. -/
@[simp]
theorem pushforwardVectorField_smul
    (φ : Diffeomorph I I' M N ∞) (r : ℝ) (X : SmoothVectorField I M) :
    pushforwardVectorField φ (r • X) = r • pushforwardVectorField φ X := by
  ext y
  obtain ⟨p, hp⟩ := φ.surjective y
  change φ p = y at hp
  subst hp
  simp

variable (I I') in
/-- A map `Q : SmoothVectorField I M → SmoothVectorField I' N` is a **pushforward map** if there
exists a smooth diffeomorphism `φ : Diffeomorph I I' M N ∞` with
`Q = pushforwardVectorField φ`. -/
def IsPushforwardMap
    (Q : SmoothVectorField I M → SmoothVectorField I' N) : Prop :=
  ∃ φ : Diffeomorph I I' M N ∞, Q = pushforwardVectorField φ

/-- Definitional unfolding of `IsPushforwardMap`. -/
theorem isPushforwardMap_def
    (Q : SmoothVectorField I M → SmoothVectorField I' N) :
    IsPushforwardMap I I' Q = (∃ φ : Diffeomorph I I' M N ∞, Q = pushforwardVectorField φ) := by
  rfl

/-- Characterization of `IsPushforwardMap`. -/
@[simp]
theorem isPushforwardMap_iff
    (Q : SmoothVectorField I M → SmoothVectorField I' N) :
    IsPushforwardMap I I' Q ↔ ∃ φ : Diffeomorph I I' M N ∞, Q = pushforwardVectorField φ := by
  rfl

/-- Pointwise characterization of `IsPushforwardMap` in terms of `mfderiv I I' φ`. -/
theorem isPushforwardMap_iff_pointwise
    (Q : SmoothVectorField I M → SmoothVectorField I' N) :
    IsPushforwardMap I I' Q ↔
      ∃ φ : Diffeomorph I I' M N ∞, ∀ (X : SmoothVectorField I M) (p : M),
        Q X (φ p) = mfderiv I I' φ p (X p) := by
  rw [isPushforwardMap_iff]
  refine exists_congr fun φ ↦ ⟨fun h X p ↦ ?_, fun h ↦ funext fun X ↦ ?_⟩
  · rw [h, pushforwardVectorField_apply_self]
  · ext y
    obtain ⟨p, hp⟩ := φ.surjective y
    change φ p = y at hp
    subst hp
    rw [h X p, pushforwardVectorField_apply_self]

variable (I I') in
/-- The weak gradient inner-product relation relating a vector-field map `Q` and a diffeomorphism
`φ : Diffeomorph I I' M N ∞`:
`⟪X p, grad_M (f ∘ φ) p⟫ = ⟪Q X (φ p), grad_N f (φ p)⟫` for all smooth vector fields `X`,
smooth scalar functions `f`, and points `p : M`. -/
def PushforwardInnerEq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    (Q : SmoothVectorField I M → SmoothVectorField I' N) (φ : Diffeomorph I I' M N ∞) : Prop :=
  ∀ (X : SmoothVectorField I M) (f : C^∞⟮I', N; ℝ⟯) (p : M),
    inner ℝ (X p) (TauCeti.Manifold.mgradient I (f ∘ φ) p) =
      inner ℝ (Q X (φ p)) (TauCeti.Manifold.mgradient I' f (φ p))

/-- Definitional unfolding of `PushforwardInnerEq`. -/
theorem pushforwardInnerEq_def
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    (Q : SmoothVectorField I M → SmoothVectorField I' N) (φ : Diffeomorph I I' M N ∞) :
    PushforwardInnerEq I I' Q φ =
      (∀ (X : SmoothVectorField I M) (f : C^∞⟮I', N; ℝ⟯) (p : M),
        inner ℝ (X p) (TauCeti.Manifold.mgradient I (f ∘ φ) p) =
          inner ℝ (Q X (φ p)) (TauCeti.Manifold.mgradient I' f (φ p))) := by
  rfl

/-- Characterization of `PushforwardInnerEq`. -/
@[simp]
theorem pushforwardInnerEq_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    (Q : SmoothVectorField I M → SmoothVectorField I' N) (φ : Diffeomorph I I' M N ∞) :
    PushforwardInnerEq I I' Q φ ↔
      ∀ (X : SmoothVectorField I M) (f : C^∞⟮I', N; ℝ⟯) (p : M),
        inner ℝ (X p) (TauCeti.Manifold.mgradient I (f ∘ φ) p) =
          inner ℝ (Q X (φ p)) (TauCeti.Manifold.mgradient I' f (φ p)) := by
  rfl

end Pushforward

end Papers.arxiv_2204_13453
