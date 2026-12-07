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

public import Papers.arxiv_2204_13453.ComplexVectorFields
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Characterization of Complex Functional Maps as Pushforwards

This module formalizes Theorem 2 of Donati, Corman, and Ovsjanikov (*Deep Orientation-Aware
Functional Maps: Tackling Symmetry Issues in Shape Matching*, `arXiv:2204.13453v1`) under standard
Lean axioms: a complex-linear map $Q$ between smooth vector fields on oriented Riemannian surfaces
$(M, o)$ and $(N, o')$ is the pushforward of a smooth diffeomorphism if and only if there exists
an orientation-preserving conformal diffeomorphism $\varphi : M \to N$ satisfying the weak
gradient equation
$\langle X, \nabla_M (f \circ \varphi) \rangle_{T_p M} =
\langle Q(X), \nabla_N f \rangle_{T_{\varphi(p)} N}$.

## Main declarations

* `Papers.arxiv_2204_13453.canonicalRiemannianMetric`,
  `Papers.arxiv_2204_13453.isCompatibleMetric_canonicalRiemannianMetric`: the canonical smooth
  Riemannian metric recovered from `[IsContMDiffRiemannianBundle]` and its automatic compatibility
  with `o.almostComplexStructure`.
* `Papers.arxiv_2204_13453.exists_smoothVectorField_eq`,
  `Papers.arxiv_2204_13453.exists_smoothFun_mgradient_eq`: smooth vector field and smooth
  gradient pointwise extension lemmas on Hausdorff manifolds.
* `Papers.arxiv_2204_13453.pushforwardInnerEq_iff_eq_pushforward`: equivalence between the weak
  gradient inner-product equation and $Q = \mathrm{d}\varphi$.
* `Papers.arxiv_2204_13453.pushforwardVectorField_isComplexLinear_iff`: a diffeomorphism
  pushforward is complex-linear iff the diffeomorphism is conformal and orientation-preserving.
* `Papers.arxiv_2204_13453.complexLinearMap_isPushforward_iff`: characterization of
  complex-linear maps that arise as diffeomorphism pushforwards via orientation-preserving
  conformal maps satisfying the weak gradient equation.
* `Papers.arxiv_2204_13453.isComplexLinearMap_id_complexPlane`,
  `Papers.arxiv_2204_13453.isPushforwardMap_id_complexPlane`,
  `Papers.arxiv_2204_13453.complexMulCLE`,
  `Papers.arxiv_2204_13453.complexMulDiffeomorph`,
  `Papers.arxiv_2204_13453.isComplexLinearMap_pushforward_mul_complexPlane`,
  `Papers.arxiv_2204_13453.isPushforwardMap_pushforward_mul_complexPlane`,
  `Papers.arxiv_2204_13453.not_isComplexLinearMap_pushforward_conj_complexPlane`: positive and
  negative witnesses on $\mathbb{C}$ demonstrating non-vacuity and orientation sensitivity.

## Source correspondence

* `2backg.tex`:
  * Section 3.2, Eq. (2): `pushforwardInnerEq_iff_eq_pushforward`.
  * Theorem 2: `pushforwardVectorField_isComplexLinear_iff`, `complexLinearMap_isPushforward_iff`.
* `7sup_theorems.tex`:
  * Proof of Theorem 2 (lines 18–33): `complexLinearMap_isPushforward_iff`.
-/

public section

open Bundle Filter Module Set
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2204_13453

/-! ### Canonical smooth metric, pointwise extensions, and characterization of pushforwards -/

section Characterization

/-- The canonical smooth Riemannian metric on `M` recovered from `[Bundle.RiemannianBundle ...]`
and `[IsContMDiffRiemannianBundle I ∞ E ...]` via
`Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle`. -/
def canonicalRiemannianMetric
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] :
    Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

/-- Definitional unfolding of `canonicalRiemannianMetric`. -/
theorem canonicalRiemannianMetric_def
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] :
    canonicalRiemannianMetric I M =
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle := by
  rfl

/-- Evaluating `(canonicalRiemannianMetric I M).inner` at `x` recovers the fiberwise Riemannian
inner product `inner ℝ`. -/
@[simp]
theorem canonicalRiemannianMetric_inner
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (x : M) (v w : TangentSpace I x) :
    (canonicalRiemannianMetric I M).inner x v w = inner ℝ v w := by
  rw [canonicalRiemannianMetric,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- On any oriented smooth Riemannian `2`-manifold `(M, o)`, `canonicalRiemannianMetric I M` is
automatically compatible with `o.almostComplexStructure`. -/
theorem isCompatibleMetric_canonicalRiemannianMetric
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (o : TauCeti.Manifold.Orientation I M (Fin 2)) :
    o.almostComplexStructure.IsCompatibleMetric (canonicalRiemannianMetric I M) := by
  rw [TauCeti.SmoothAlmostComplexStructure.isCompatibleMetric_iff]
  intro x v w
  rw [canonicalRiemannianMetric_inner, canonicalRiemannianMetric_inner]
  exact o.almostComplexStructure_inner x v w

/-- Every tangent vector `v : T_x M` on a Hausdorff smooth manifold is the value at `x` of a
global smooth vector field. -/
theorem exists_smoothVectorField_eq
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {x : M} (v : TangentSpace I x) :
    ∃ X : SmoothVectorField I M, X x = v := by
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  exact ⟨⟨s, hs⟩, hsx⟩

/-- Every tangent vector `w : T_y N` on a Hausdorff smooth Riemannian manifold is the Riemannian
gradient at `y` of a global smooth scalar function `f : C^∞⟮I', N; ℝ⟯`. -/
theorem exists_smoothFun_mgradient_eq
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold I' ∞ N]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    {y : N} (w : TangentSpace I' y) :
    ∃ f : C^∞⟮I', N; ℝ⟯, TauCeti.Manifold.mgradient I' f y = w := by
  let ℓ : E' →L[ℝ] ℝ :=
    (innerSL ℝ w).comp (tangentSpaceCastModel I' y).symm.toContinuousLinearMap
  have hg : ContMDiffOn I' 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
      (fun z ↦ ℓ (extChartAt I' y z)) (chartAt H' y).source :=
    (ℓ.contMDiff.of_le le_top).comp_contMDiffOn
      (contMDiffOn_extChartAt (n := ((⊤ : ℕ∞) : ℕ∞ω)))
  obtain ⟨f, hf⟩ :=
    ContMDiffOn.exists_contMDiffMap_eventuallyEq (n := (⊤ : ℕ∞)) hg
      (chart_source_mem_nhds H' y)
  refine ⟨f, ?_⟩
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  rw [hf.mvfderiv_eq]
  have hcomp : mvfderiv I' (fun z ↦ ℓ (extChartAt I' y z)) y =
      (mvfderiv 𝓘(ℝ, E') ℓ (extChartAt I' y y)).comp
        (mfderiv I' 𝓘(ℝ, E') (extChartAt I' y) y) :=
    mvfderiv_comp y ℓ.mdifferentiableAt (TauCeti.hasMFDerivAt_extChartAt_self y).mdifferentiableAt
  rw [hcomp, ContinuousLinearMap.comp_apply, (TauCeti.hasMFDerivAt_extChartAt_self y).mfderiv]
  change inner ℝ w v = mvfderiv 𝓘(ℝ, E') ℓ (extChartAt I' y y) (tangentSpaceCastModel I' y v)
  rw [mvfderiv_eq_fderiv, ℓ.fderiv]
  rfl

/-- A map `Q : SmoothVectorField I M → SmoothVectorField I' N` satisfies `PushforwardInnerEq`
with respect to `φ` if and only if `Q = pushforwardVectorField φ`. -/
theorem pushforwardInnerEq_iff_eq_pushforward
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold I' ∞ N]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    (Q : SmoothVectorField I M → SmoothVectorField I' N) (φ : Diffeomorph I I' M N ∞) :
    PushforwardInnerEq I I' Q φ ↔ Q = pushforwardVectorField φ := by
  have hchain : ∀ (X : SmoothVectorField I M) (f : C^∞⟮I', N; ℝ⟯) (p : M),
      inner ℝ (X p) (TauCeti.Manifold.mgradient I (f ∘ φ) p) =
        inner ℝ (mfderiv I I' φ p (X p)) (TauCeti.Manifold.mgradient I' f (φ p)) := by
    intro X f p
    have hf : MDifferentiableAt I' 𝓘(ℝ) f (φ p) := f.contMDiff.mdifferentiable (by simp) (φ p)
    have hφ : MDifferentiableAt I I' φ p := φ.contMDiff.mdifferentiable (by simp) p
    rw [real_inner_comm _ (X p), TauCeti.Manifold.inner_mgradient_comp hf hφ, real_inner_comm]
  constructor
  · intro h
    ext X y
    obtain ⟨p, hp⟩ := φ.surjective y
    change φ p = y at hp
    subst hp
    rw [pushforwardVectorField_apply_self]
    apply ext_inner_right ℝ
    intro w
    obtain ⟨f, rfl⟩ := exists_smoothFun_mgradient_eq w
    rw [← (pushforwardInnerEq_iff Q φ).mp h X f p, hchain X f p]
  · rintro rfl
    rw [pushforwardInnerEq_iff]
    intro X f p
    rw [pushforwardVectorField_apply_self, hchain X f p]

/-- On oriented smooth Riemannian `2`-manifolds `(M, o)` and `(N, o')`, the pushforward along a
smooth diffeomorphism `φ` is complex-linear if and only if `φ` is conformal and
orientation-preserving. -/
theorem pushforwardVectorField_isComplexLinear_iff
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    (φ : Diffeomorph I I' M N ∞) :
    IsComplexLinearMap o o' (pushforwardVectorField φ) ↔
      TauCeti.IsConformalDiffeomorph
        (canonicalRiemannianMetric I M) (canonicalRiemannianMetric I' N) φ ∧
      ∀ p, o.IsOrientationPreservingAt o' φ p := by
  have hE : Module.finrank ℝ E = 2 := by simpa using o.card_eq.symm
  have hE' : Module.finrank ℝ E' = 2 := by simpa using o'.card_eq.symm
  have hpseudo : IsComplexLinearMap o o' (pushforwardVectorField φ) ↔
      TauCeti.IsPseudoholomorphic o.almostComplexStructure o'.almostComplexStructure φ := by
    constructor
    · intro h
      rw [TauCeti.isPseudoholomorphic_iff]
      intro p
      refine TauCeti.isPseudoholomorphicAt_of_hasMFDerivAt
        (φ.contMDiff.mdifferentiable (by simp) p).hasMFDerivAt fun v ↦ ?_
      obtain ⟨X, rfl⟩ := exists_smoothVectorField_eq v
      have hmap := h.map_almostComplexStructure X (φ p)
      rwa [pushforwardVectorField_apply_self, pushforwardVectorField_apply_self] at hmap
    · intro h
      refine (isComplexLinearMap_iff o o' (pushforwardVectorField φ)).mpr
        ⟨fun X Y ↦ ?_, fun z X ↦ ?_⟩
      · ext y
        obtain ⟨p, hp⟩ := φ.surjective y
        change φ p = y at hp
        subst hp
        simp only [pushforwardVectorField_apply_self, ContMDiffSection.coe_add, Pi.add_apply,
          map_add]
      · ext y
        obtain ⟨p, hp⟩ := φ.surjective y
        change φ p = y at hp
        subst hp
        have hcomm : mfderiv I I' φ p (o.almostComplexStructure p (X p)) =
            o'.almostComplexStructure (φ p) (mfderiv I I' φ p (X p)) :=
          (TauCeti.isPseudoholomorphic_iff.mp h p).mfderiv_apply_commute (X p)
        simp only [pushforwardVectorField_apply_self, complexSmul_apply, complexSmulTangent_def,
          map_add, map_smul, hcomm]
  have hconf := TauCeti.isPseudoholomorphic_iff_isConformal_and_isOrientationPreserving
    hE hE' o.almostComplexStructure o'.almostComplexStructure
    (isCompatibleMetric_canonicalRiemannianMetric o)
    (isCompatibleMetric_canonicalRiemannianMetric o') φ
  have ho : o.almostComplexStructure.orientation hE = o := by
    simpa using o.almostComplexStructure_orientation_eq
  have ho' : o'.almostComplexStructure.orientation hE' = o' := by
    simpa using o'.almostComplexStructure_orientation_eq
  rw [ho, ho'] at hconf
  exact hpseudo.trans hconf

/-- **Characterization of complex-linear maps as pushforwards.** Let `(M, o)` and `(N, o')` be
oriented smooth Hausdorff Riemannian `2`-manifolds, and let
`Q : SmoothVectorField I M → SmoothVectorField I' N` be complex-linear. Then `Q` is the
pushforward of a smooth diffeomorphism if and only if there exists an orientation-preserving
conformal diffeomorphism `φ : Diffeomorph I I' M N ∞` satisfying the weak gradient equation
`PushforwardInnerEq I I' Q φ`. -/
theorem complexLinearMap_isPushforward_iff
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    (Q : SmoothVectorField I M → SmoothVectorField I' N)
    (hQ : IsComplexLinearMap o o' Q) :
    IsPushforwardMap I I' Q ↔
      ∃ φ : Diffeomorph I I' M N ∞,
        (∀ p, o.IsOrientationPreservingAt o' φ p) ∧
        TauCeti.IsConformalDiffeomorph
          (canonicalRiemannianMetric I M) (canonicalRiemannianMetric I' N) φ ∧
        PushforwardInnerEq I I' Q φ := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := (isPushforwardMap_iff Q).mp h
    rw [hφ] at hQ ⊢
    have : T2Space N := φ.toHomeomorph.symm.isEmbedding.t2Space
    have hlin := (pushforwardVectorField_isComplexLinear_iff φ).mp hQ
    have hinner := (pushforwardInnerEq_iff_eq_pushforward (pushforwardVectorField φ) φ).mpr rfl
    exact ⟨φ, hlin.2, hlin.1, hinner⟩
  · rintro ⟨φ, -, -, hinner⟩
    have : T2Space N := φ.toHomeomorph.symm.isEmbedding.t2Space
    exact (isPushforwardMap_iff Q).mpr ⟨φ, (pushforwardInnerEq_iff_eq_pushforward Q φ).mp hinner⟩

end Characterization

/-! ### Positive and negative witnesses on `ℂ` -/

section ComplexPlaneWitnesses

/-- The canonical orientation on `ℂ` induced by its standard complex structure `z ↦ I * z`. -/
def complexPlaneOrientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin 2) :=
  TauCeti.complexPlaneStandardJ.orientation Complex.finrank_real_complex

/-- Definitional unfolding of `complexPlaneOrientation`. -/
theorem complexPlaneOrientation_def :
    complexPlaneOrientation =
      TauCeti.complexPlaneStandardJ.orientation Complex.finrank_real_complex := by
  rfl

/-- The canonical almost complex structure of `complexPlaneOrientation` coincides with
`TauCeti.complexPlaneStandardJ`. -/
theorem complexPlaneOrientation_almostComplexStructure :
    complexPlaneOrientation.almostComplexStructure = TauCeti.complexPlaneStandardJ := by
  obtain ⟨J, -, hJ_uniq⟩ := TauCeti.oriented_riemannian_surface_almost_complex_and_integrable
    complexPlaneOrientation
  have h1 : complexPlaneOrientation.almostComplexStructure = J :=
    hJ_uniq complexPlaneOrientation.almostComplexStructure
      ⟨complexPlaneOrientation.almostComplexStructure_inner,
        complexPlaneOrientation.almostComplexStructure_orientation_eq,
        complexPlaneOrientation.almostComplexStructure_nijenhuis_eq_zero⟩
  have h2 : TauCeti.complexPlaneStandardJ = J :=
    hJ_uniq TauCeti.complexPlaneStandardJ
      ⟨TauCeti.isCompatibleMetric_complexPlane, rfl,
        TauCeti.complexPlaneStandardJ.nijenhuis_eq_zero_of_finrank_eq_two
          Complex.finrank_real_complex⟩
  exact h1.trans h2.symm

/-- The standard Euclidean Riemannian metric on `ℂ` is compatible with
`complexPlaneOrientation.almostComplexStructure`. -/
theorem isCompatibleMetric_complexPlaneOrientation :
    complexPlaneOrientation.almostComplexStructure.IsCompatibleMetric
      TauCeti.complexPlaneEuclideanMetric := by
  rw [complexPlaneOrientation_almostComplexStructure]
  exact TauCeti.isCompatibleMetric_complexPlane

/-- Positive witness: the identity map on smooth vector fields of `ℂ` is complex-linear with
respect to `complexPlaneOrientation`. -/
theorem isComplexLinearMap_id_complexPlane :
    IsComplexLinearMap complexPlaneOrientation complexPlaneOrientation
      (id : SmoothVectorField 𝓘(ℝ, ℂ) ℂ → SmoothVectorField 𝓘(ℝ, ℂ) ℂ) :=
  (isComplexLinearMap_iff _ _ _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Positive witness: the identity map on smooth vector fields of `ℂ` is the pushforward of the
identity diffeomorphism `Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞` (and hence is a pushforward of an
orientation-preserving conformal diffeomorphism). -/
theorem isPushforwardMap_id_complexPlane :
    IsPushforwardMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (id : SmoothVectorField 𝓘(ℝ, ℂ) ℂ → SmoothVectorField 𝓘(ℝ, ℂ) ℂ) := by
  rw [isPushforwardMap_iff]
  refine ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞, funext fun X ↦ ?_⟩
  ext y
  simp [pushforwardVectorField_apply]
  rfl

/-- Multiplication by a nonzero complex unit `a : ℂˣ` as an `ℝ`-linear homeomorphism of `ℂ`. -/
def complexMulCLE (a : ℂˣ) : ℂ ≃L[ℝ] ℂ where
  toFun z := (a : ℂ) * z
  invFun z := (a⁻¹ : ℂ) * z
  left_inv z := by simp
  right_inv z := by simp
  map_add' := mul_add (a : ℂ)
  map_smul' r z := by simp [Algebra.smul_def, mul_left_comm]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Pointwise evaluation of `complexMulCLE`. -/
@[simp]
theorem complexMulCLE_apply (a : ℂˣ) (z : ℂ) :
    complexMulCLE a z = (a : ℂ) * z := by
  rfl

/-- Pointwise evaluation of `(complexMulCLE a).symm`. -/
@[simp]
theorem complexMulCLE_symm_apply (a : ℂˣ) (z : ℂ) :
    (complexMulCLE a).symm z = (a⁻¹ : ℂ) * z := by
  rfl

/-- Multiplication by `1 + Complex.I` on `ℂ` as a smooth orientation-preserving conformal (yet
non-isometric) diffeomorphism. -/
def complexMulDiffeomorph : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
  (complexMulCLE (Units.mk0 (1 + Complex.I) (by norm_num [Complex.ext_iff]))).toDiffeomorph

/-- Pointwise evaluation of `complexMulDiffeomorph`. -/
@[simp]
theorem complexMulDiffeomorph_apply (z : ℂ) :
    complexMulDiffeomorph z = (1 + Complex.I) * z := by
  rfl

private theorem mfderiv_complexMulCLE (a : ℂˣ) (x : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (complexMulCLE a).toDiffeomorph x v =
      (NormedSpace.fromTangentSpace ((complexMulCLE a).toDiffeomorph x)).symm
        ((a : ℂ) * NormedSpace.fromTangentSpace x v) := by
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑(complexMulCLE a)) x =
      (NormedSpace.fromTangentSpace (complexMulCLE a x)).symm.toContinuousLinearMap.comp
        ((complexMulCLE a).toContinuousLinearMap.comp
          (NormedSpace.fromTangentSpace x).toContinuousLinearMap) := by
    rw [mfderiv_eq_fderiv, (complexMulCLE a).hasFDerivAt.fderiv]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑(complexMulCLE a)) x v = _
  rw [h]
  rfl

/-- Positive witness: the pushforward along the non-isometric conformal diffeomorphism
`complexMulDiffeomorph` (`z ↦ (1 + I) * z`) is complex-linear. -/
theorem isComplexLinearMap_pushforward_mul_complexPlane :
    IsComplexLinearMap complexPlaneOrientation complexPlaneOrientation
      (pushforwardVectorField complexMulDiffeomorph) := by
  rw [pushforwardVectorField_isComplexLinear_iff]
  refine ⟨⟨fun _ ↦ 2, contMDiff_const, fun _ ↦ zero_lt_two, fun x v w ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [canonicalRiemannianMetric_inner, canonicalRiemannianMetric_inner, complexMulDiffeomorph,
      mfderiv_complexMulCLE, mfderiv_complexMulCLE]
    change inner ℝ ((1 + Complex.I) * NormedSpace.fromTangentSpace x v)
        ((1 + Complex.I) * NormedSpace.fromTangentSpace x w) =
      2 * inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w)
    simp [Complex.inner]
    ring
  · let a : ℂˣ := Units.mk0 (1 + Complex.I) (by norm_num [Complex.ext_iff])
    let df : TangentSpace 𝓘(ℝ, ℂ) x ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (complexMulDiffeomorph x) :=
      (NormedSpace.fromTangentSpace x).trans
        ((complexMulCLE a).trans
          (NormedSpace.fromTangentSpace (complexMulDiffeomorph x)).symm)
    refine (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
      complexPlaneOrientation complexPlaneOrientation complexMulDiffeomorph x df ?_).mpr ?_
    · ext v
      exact (mfderiv_complexMulCLE a x v).symm
    · have ho : complexPlaneOrientation =
          complexPlaneOrientation.almostComplexStructure.orientation
            Complex.finrank_real_complex :=
        complexPlaneOrientation.almostComplexStructure_orientation_eq.symm
      rw [ho, TauCeti.SmoothAlmostComplexStructure.orientationAt_orientation,
        TauCeti.SmoothAlmostComplexStructure.orientationAt_orientation]
      refine TauCeti.AlmostComplexStructure.map_orientation
        (complexPlaneOrientation.almostComplexStructure.almostComplexStructureAt x)
        (complexPlaneOrientation.almostComplexStructure.almostComplexStructureAt
          (complexMulDiffeomorph x))
        _ _ _ fun v ↦ ?_
      simp only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        complexPlaneOrientation_almostComplexStructure, TauCeti.complexPlaneStandardJ_apply]
      change (NormedSpace.fromTangentSpace (complexMulDiffeomorph x)).symm
          ((1 + Complex.I) * (Complex.I * NormedSpace.fromTangentSpace x v)) =
        (NormedSpace.fromTangentSpace (complexMulDiffeomorph x)).symm
          (Complex.I * ((1 + Complex.I) * NormedSpace.fromTangentSpace x v))
      rw [mul_left_comm]

/-- Positive witness: `pushforwardVectorField complexMulDiffeomorph` is a nontrivial pushforward
map on smooth vector fields of `ℂ`. -/
theorem isPushforwardMap_pushforward_mul_complexPlane :
    IsPushforwardMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (pushforwardVectorField complexMulDiffeomorph) :=
  (isPushforwardMap_iff _).mpr ⟨complexMulDiffeomorph, rfl⟩

/-- Negative witness: although complex conjugation `TauCeti.complexConjDiffeomorph` on `ℂ` is
conformal (an isometry), its tangent bundle pushforward is not complex-linear because complex
conjugation reverses orientation. -/
theorem not_isComplexLinearMap_pushforward_conj_complexPlane :
    ¬ IsComplexLinearMap complexPlaneOrientation complexPlaneOrientation
        (pushforwardVectorField TauCeti.complexConjDiffeomorph) := by
  intro hlin
  have hor := ((pushforwardVectorField_isComplexLinear_iff
    TauCeti.complexConjDiffeomorph).mp hlin).2 0
  rw [complexPlaneOrientation_def] at hor
  exact TauCeti.not_isOrientationPreservingAt_conj_complex 0 hor

end ComplexPlaneWitnesses

end Papers.arxiv_2204_13453
