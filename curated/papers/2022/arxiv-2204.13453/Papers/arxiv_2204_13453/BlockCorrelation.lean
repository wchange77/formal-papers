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

public import Papers.arxiv_2204_13453.ComplexFunctionalMaps
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Orientation.Sign
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Correlation of Functional Map and Complex Functional Map Blocks

This module formalizes Theorem 3 (`thm:C_and_Q`) of Donati, Corman, and Ovsjanikov (*Deep
Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape Matching*,
`arXiv:2204.13453v1`) under standard Lean axioms, together with its sharp formulation and
connected single-point corollary.

Suppose $M, N$ are oriented smooth Hausdorff Riemannian $2$-manifolds, $\varphi : M \to N$ is a
Riemannian isometry whose pullback $C(f) = f \circ \varphi$ exactly transfers scalar descriptor
functions $C(F_{N,r}) = F_{M,r}$, and $Q$ is a complex-linear bundle morphism over $\varphi$
(`IsBundleMapOver`) transferring the descriptor gradients $Q(\nabla_M F_{M,r}) = \nabla_N F_{N,r}$.
Whenever the descriptor gradients $\{\nabla_M F_{M,r}(p)\}$ span $T_p M$ over $\mathbb{R}$ on a
dense subset of $M$, $(C, Q)$ satisfies the weak gradient equation Eq.~\eqref{eq:defdT}, $Q$
equals the pushforward $\mathrm{d}\varphi$, and $\varphi$ is everywhere orientation-preserving.
When $M$ is connected, spanning $T_{p_0} M$ over $\mathbb{R}$ at even a single point $p_0 \in M$
forces $\varphi$ to be everywhere orientation-preserving.

## Main declarations

* `Papers.arxiv_2204_13453.pullbackFunctionalMap`: smooth pullback functional map
  `f ↦ f ∘ φ`.
* `Papers.arxiv_2204_13453.IsBundleMapOver`: `C^∞(M; ℝ)`-linearity of a vector-field map over
  a diffeomorphism `φ`, i.e., `Q (h • X) = (h ∘ φ⁻¹) • Q X`.
* `Papers.arxiv_2204_13453.TransfersGradients`: exact descriptor-gradient transfer
  `Q (∇_M F_{M,r}) = ∇_N F_{N,r}`.
* `Papers.arxiv_2204_13453.DenseRealGradientSpan`: density of points where the descriptor
  gradients span `T_p M` over `ℝ`.
* `Papers.arxiv_2204_13453.isBundleMapOver_eq_of_eventuallyEq`,
  `Papers.arxiv_2204_13453.isBundleMapOver_eq_zero_of_apply_eq_zero`,
  `Papers.arxiv_2204_13453.exists_linearMap_of_isBundleMapOver`: fiberwise localization and
  `ℝ`-linear tangent extraction for additive bundle maps over `φ`.
* `Papers.arxiv_2204_13453.mfderiv_mgradient_pullback`,
  `Papers.arxiv_2204_13453.inner_mgradient_transfer`: isometric gradient pullback identity
  and the inner-product chain identity from `7sup_theorems.tex` (lines 48–58).
* `Papers.arxiv_2204_13453.correlation_of_functional_map_blocks`: sharp Theorem 3 (`thm:C_and_Q`).
* `Papers.arxiv_2204_13453.orientationPreserving_of_preconnected_single_span`: connected
  single-point real-span criterion forcing `φ` to be everywhere orientation-preserving.

## Source correspondence

* `3meth.tex`:
  * Section 4.3.1 (`subsec:correlation_blocks`), Theorem 3 (`thm:C_and_Q`):
    `correlation_of_functional_map_blocks`.
* `7sup_theorems.tex`:
  * Proof of Theorem 3 (lines 36–61): `mfderiv_mgradient_pullback`,
    `inner_mgradient_transfer`, `correlation_of_functional_map_blocks`,
    `orientationPreserving_of_preconnected_single_span`.

## Formalization Notes

See `README.md#formalization-notes` and `BlockCorrelationWitnesses.lean` for the exact
non-degeneracy (`DenseRealGradientSpan` over `ℝ`, rather than `ℂ`-span or zero features) and
locality (`IsBundleMapOver`) hypotheses required by Theorem 3 (`7sup_theorems.tex`, lines 36–61).
-/

public section

open Bundle Filter Function Module Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2204_13453

/-! ### 1. Functional Map Pullback, Bundle Maps, and Gradient Transfer Predicates -/

section Definitions

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- The smooth pullback functional map `C : C^∞⟮I', N; ℝ⟯ → C^∞⟮I, M; ℝ⟯` induced by a smooth
diffeomorphism `φ : Diffeomorph I I' M N ∞`, defined by `C f = f ∘ φ`. -/
def pullbackFunctionalMap
    (φ : Diffeomorph I I' M N ∞) (f : C^∞⟮I', N; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  f.comp φ.toContMDiffMap

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- Definitional unfolding of `pullbackFunctionalMap`. -/
theorem pullbackFunctionalMap_def
    (φ : Diffeomorph I I' M N ∞) (f : C^∞⟮I', N; ℝ⟯) :
    pullbackFunctionalMap φ f = f.comp φ.toContMDiffMap := by
  rfl

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- Pointwise evaluation of `pullbackFunctionalMap φ f` at `p : M` is `f (φ p)`. -/
@[simp]
theorem pullbackFunctionalMap_apply
    (φ : Diffeomorph I I' M N ∞) (f : C^∞⟮I', N; ℝ⟯) (p : M) :
    pullbackFunctionalMap φ f p = f (φ p) := by
  rfl

/-- A vector-field operator `Q : SmoothVectorField I M → SmoothVectorField I' N` is a **bundle map
over `φ`** (`C^∞(M; ℝ)`-linear over `φ`) if `Q (h • X) = (h ∘ φ⁻¹) • Q X` for all smooth
functions `h` and vector fields `X`. -/
def IsBundleMapOver
    (φ : Diffeomorph I I' M N ∞)
    (Q : SmoothVectorField I M → SmoothVectorField I' N) : Prop :=
  ∀ (h : C^∞⟮I, M; ℝ⟯) (X : SmoothVectorField I M),
    Q (h • X) = (h.comp φ.symm.toContMDiffMap) • Q X

/-- Definitional unfolding of `IsBundleMapOver`. -/
theorem isBundleMapOver_def
    (φ : Diffeomorph I I' M N ∞)
    (Q : SmoothVectorField I M → SmoothVectorField I' N) :
    IsBundleMapOver φ Q =
      (∀ (h : C^∞⟮I, M; ℝ⟯) (X : SmoothVectorField I M),
        Q (h • X) = (h.comp φ.symm.toContMDiffMap) • Q X) := by
  rfl

/-- Characterization of `IsBundleMapOver`. -/
@[simp]
theorem isBundleMapOver_iff
    (φ : Diffeomorph I I' M N ∞)
    (Q : SmoothVectorField I M → SmoothVectorField I' N) :
    IsBundleMapOver φ Q ↔
      ∀ (h : C^∞⟮I, M; ℝ⟯) (X : SmoothVectorField I M),
        Q (h • X) = (h.comp φ.symm.toContMDiffMap) • Q X := by
  rfl

/-- Any diffeomorphism pushforward `pushforwardVectorField φ` is a bundle map over `φ`. -/
theorem pushforwardVectorField_isBundleMapOver (φ : Diffeomorph I I' M N ∞) :
    IsBundleMapOver φ (pushforwardVectorField φ) := by
  rw [isBundleMapOver_iff]
  intro h X
  ext y
  obtain ⟨p, hp⟩ := φ.surjective y
  change φ p = y at hp
  subst hp
  rw [pushforwardVectorField_apply_self, ContMDiffSection.smul_apply,
    ContMDiffSection.smul_apply, pushforwardVectorField_apply_self, ContMDiffMap.comp_apply]
  change mfderiv I I' φ p (h p • X p) = h (φ.symm (φ p)) • mfderiv I I' φ p (X p)
  rw [φ.symm_apply_apply, map_smul]

variable (I I') in
/-- Predicate stating that `Q` exactly transfers the Riemannian gradients of scalar descriptor
families `F_M : ι → C^∞⟮I, M; ℝ⟯` and `F_N : ι → C^∞⟮I', N; ℝ⟯`. -/
def TransfersGradients
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]
    {ι : Type*}
    (Q : SmoothVectorField I M → SmoothVectorField I' N)
    (F_M : ι → C^∞⟮I, M; ℝ⟯) (F_N : ι → C^∞⟮I', N; ℝ⟯) : Prop :=
  ∀ r : ι, Q (mgradientField I (F_M r)) = mgradientField I' (F_N r)

/-- Definitional unfolding of `TransfersGradients`. -/
theorem transfersGradients_def
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]
    {ι : Type*}
    (Q : SmoothVectorField I M → SmoothVectorField I' N)
    (F_M : ι → C^∞⟮I, M; ℝ⟯) (F_N : ι → C^∞⟮I', N; ℝ⟯) :
    TransfersGradients I I' Q F_M F_N =
      (∀ r : ι, Q (mgradientField I (F_M r)) = mgradientField I' (F_N r)) := by
  rfl

/-- Characterization of `TransfersGradients`. -/
@[simp]
theorem transfersGradients_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]
    {ι : Type*}
    (Q : SmoothVectorField I M → SmoothVectorField I' N)
    (F_M : ι → C^∞⟮I, M; ℝ⟯) (F_N : ι → C^∞⟮I', N; ℝ⟯) :
    TransfersGradients I I' Q F_M F_N ↔
      ∀ r : ι, Q (mgradientField I (F_M r)) = mgradientField I' (F_N r) := by
  rfl

variable (I) in
/-- Density of the locus where the gradients `{mgradient I (F r) p | r : ι}` span the tangent
space `T_p M` over `ℝ`. -/
def DenseRealGradientSpan
    [FiniteDimensional ℝ E]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    {ι : Type*} (F : ι → C^∞⟮I, M; ℝ⟯) : Prop :=
  Dense {p : M | Submodule.span ℝ (Set.range fun r ↦ TauCeti.Manifold.mgradient I (F r) p) = ⊤}

variable (I) in
/-- Definitional unfolding of `DenseRealGradientSpan`. -/
theorem denseRealGradientSpan_def
    [FiniteDimensional ℝ E]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    {ι : Type*} (F : ι → C^∞⟮I, M; ℝ⟯) :
    DenseRealGradientSpan I F =
      Dense {p : M |
        Submodule.span ℝ (Set.range fun r ↦ TauCeti.Manifold.mgradient I (F r) p) = ⊤} := by
  rfl

variable (I) in
/-- Characterization of `DenseRealGradientSpan`. -/
@[simp]
theorem denseRealGradientSpan_iff
    [FiniteDimensional ℝ E]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    {ι : Type*} (F : ι → C^∞⟮I, M; ℝ⟯) :
    DenseRealGradientSpan I F ↔
      Dense {p : M |
        Submodule.span ℝ (Set.range fun r ↦ TauCeti.Manifold.mgradient I (F r) p) = ⊤} := by
  rfl

end Definitions

/-! ### 2. Fiberwise Localization and Linear Extraction for Bundle Maps -/

section FiberwiseBundleMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- **Locality of bundle maps**: if `Q` is `C^∞(M; ℝ)`-linear over `φ` and `X =ᶠ[𝓝 p] Y`, then
`Q X (φ p) = Q Y (φ p)`. -/
theorem isBundleMapOver_eq_of_eventuallyEq
    {φ : Diffeomorph I I' M N ∞}
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hQ : IsBundleMapOver φ Q) {p : M} {X Y : SmoothVectorField I M}
    (hXY : (fun z ↦ X z) =ᶠ[𝓝 p] (fun z ↦ Y z)) :
    Q X (φ p) = Q Y (φ p) := by
  have hs : {z : M | X z = Y z} ∈ 𝓝 p := hXY
  obtain ⟨β, hβ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hs).mem_iff.mp hs
  let ψ : C^∞⟮I, M; ℝ⟯ := ⟨β, β.contMDiff⟩
  have hmul : ψ • X = ψ • Y := by
    ext z
    rw [ContMDiffSection.smul_apply, ContMDiffSection.smul_apply]
    by_cases hz : z ∈ Function.support β
    · have hEq : X z = Y z := hβ (subset_closure hz)
      rw [hEq]
    · have h0 : ψ z = 0 := Function.notMem_support.mp hz
      rw [h0, zero_smul, zero_smul]
  have hQmul := congrArg (fun S : SmoothVectorField I' N ↦ S (φ p)) (hQ ψ X)
  have hQmul' := congrArg (fun S : SmoothVectorField I' N ↦ S (φ p)) (hQ ψ Y)
  rw [hmul, hQmul'] at hQmul
  rw [ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    ContMDiffMap.comp_apply] at hQmul
  have hsymm : ψ ((φ.symm.toContMDiffMap : N → M) (φ p)) = 1 := by
    change ψ (φ.symm (φ p)) = 1
    rw [φ.symm_apply_apply p]
    exact β.eq_one
  rw [hsymm, one_smul, one_smul] at hQmul
  exact hQmul.symm

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma isBundleMapOver_smul_real
    {φ : Diffeomorph I I' M N ∞}
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hQ : IsBundleMapOver φ Q) (r : ℝ) (X : SmoothVectorField I M) :
    Q (r • X) = r • Q X := by
  let h : C^∞⟮I, M; ℝ⟯ := ⟨fun _ ↦ r, contMDiff_const⟩
  have hr : r • X = h • X := by
    ext z
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, ContMDiffSection.smul_apply]
    rfl
  have hr' : (h.comp φ.symm.toContMDiffMap) • Q X = r • Q X := by
    ext y
    rw [ContMDiffSection.smul_apply, ContMDiffMap.comp_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply]
    rfl
  rw [hr, hQ h X, hr']

/-- **Pointwise dependence of additive bundle maps**: if `Q` is additive and `IsBundleMapOver φ Q`,
and a smooth vector field `X` vanishes at `p : M`, then `Q X (φ p) = 0`. -/
theorem isBundleMapOver_eq_zero_of_apply_eq_zero
    {φ : Diffeomorph I I' M N ∞}
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hadd : ∀ X Y, Q (X + Y) = Q X + Q Y)
    (hQ : IsBundleMapOver φ Q) {p : M} {X : SmoothVectorField I M} (hXp : X p = 0) :
    Q X (φ p) = 0 := by
  let e := trivializationAt E (TangentSpace I) p
  have hx : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let b := Module.finBasis ℝ E
  obtain ⟨F_fun, hF_smooth, hF_ev⟩ :=
    Bundle.Trivialization.exists_contMDiff_eventuallyEq_localFrame (I := I) e b hx
  let F : Fin (Module.finrank ℝ E) → SmoothVectorField I M := fun i ↦ ⟨F_fun i, hF_smooth i⟩
  let c₀ : Fin (Module.finrank ℝ E) → M → ℝ :=
    fun i z ↦ b.repr (e.continuousLinearMapAt ℝ z (X z)) i
  have hc_smooth : ∀ i, ∃ c : C^∞⟮I, M; ℝ⟯, (c : M → ℝ) =ᶠ[𝓝 p] c₀ i := by
    intro i
    have hX_on : ContMDiffOn I 𝓘(ℝ, E) (⊤ : ℕ∞) (fun z ↦ (e ⟨z, X z⟩).2) e.baseSet := by
      have hX_cont : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (⊤ : ℕ∞)
          (fun z ↦ TotalSpace.mk' E z (X z)) e.baseSet :=
        (X.contMDiff.of_le (by simp)).contMDiffOn
      exact ((e.contMDiffOn_iff (fun z hz ↦ e.mem_source.mpr hz)).1 hX_cont).2
    let coord_i : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
    have hg_on : ContMDiffOn I 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
        (fun z ↦ coord_i (e ⟨z, X z⟩).2) e.baseSet :=
      (coord_i.contMDiff.of_le le_top).comp_contMDiffOn hX_on
    obtain ⟨c, hc⟩ :=
      ContMDiffOn.exists_contMDiffMap_eventuallyEq (n := (⊤ : ℕ∞)) hg_on
        (e.open_baseSet.mem_nhds hx)
    refine ⟨c, hc.trans ?_⟩
    filter_upwards [e.open_baseSet.mem_nhds hx] with z hz
    dsimp only [c₀, coord_i]
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hz]
    rfl
  choose c hc_ev using hc_smooth
  have hc_zero : ∀ i, c i p = 0 := fun i ↦ by
    have hcp := (hc_ev i).eq_of_nhds
    rw [hcp]
    simp [c₀, hXp]
  have hX_ev : (fun z ↦ X z) =ᶠ[𝓝 p] fun z ↦ (∑ i, c i • F i) z := by
    filter_upwards [e.open_baseSet.mem_nhds hx, Filter.eventually_all.mpr hc_ev,
      Filter.eventually_all.mpr hF_ev] with z hz hcz hFz
    have hsum := b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hz (X z)
    rw [hsum]
    have hcoe : (∑ i, c i • F i) z = ∑ i, c i z • F i z := by
      induction (Finset.univ : Finset (Fin (Module.finrank ℝ E))) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ContMDiffSection.coe_add, Pi.add_apply,
          ContMDiffSection.smul_apply, ih]
    rw [hcoe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcz i]
    congr 1
    exact (hFz i).symm
  rw [isBundleMapOver_eq_of_eventuallyEq hQ hX_ev]
  have hQ0 : Q 0 = 0 := by
    simpa using isBundleMapOver_smul_real hQ 0 0
  have hQsum : Q (∑ i, c i • F i) = ∑ i, Q (c i • F i) := by
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ E))) using Finset.induction with
    | empty => simpa using hQ0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  rw [hQsum]
  have hsum_apply : ∀ S : Fin (Module.finrank ℝ E) → SmoothVectorField I' N,
      (∑ i, S i) (φ p) = ∑ i, S i (φ p) := fun S ↦ by
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ E))) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ContMDiffSection.coe_add, Pi.add_apply, ih]
  rw [hsum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hQ (c i) (F i), ContMDiffSection.smul_apply, ContMDiffMap.comp_apply]
  change c i (φ.symm (φ p)) • Q (F i) (φ p) = 0
  rw [φ.symm_apply_apply, hc_zero i, zero_smul]

/-- **Fiberwise tangent linear extraction**: every additive bundle map `Q` over `φ` factors
pointwise at each `p : M` through a unique `ℝ`-linear map
`L : TangentSpace I p →ₗ[ℝ] TangentSpace I' (φ p)` satisfying `Q X (φ p) = L (X p)` for all
smooth vector fields `X`. -/
theorem exists_linearMap_of_isBundleMapOver
    (φ : Diffeomorph I I' M N ∞)
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (hadd : ∀ X Y, Q (X + Y) = Q X + Q Y)
    (hQ : IsBundleMapOver φ Q) (p : M) :
    ∃ L : TangentSpace I p →ₗ[ℝ] TangentSpace I' (φ p),
      ∀ X : SmoothVectorField I M, Q X (φ p) = L (X p) := by
  have hex : ∀ v : TangentSpace I p, ∃ X : SmoothVectorField I M, X p = v :=
    fun v ↦ exists_smoothVectorField_eq v
  let lift : TangentSpace I p → SmoothVectorField I M := fun v ↦ (hex v).choose
  have hlift : ∀ v, (lift v) p = v := fun v ↦ (hex v).choose_spec
  have huniq : ∀ (X Y : SmoothVectorField I M), X p = Y p → Q X (φ p) = Q Y (φ p) := by
    intro X Y hXY
    have hsub0 : (X - Y) p = 0 := by
      rw [ContMDiffSection.coe_sub, Pi.sub_apply, hXY, sub_self]
    have hQsub := isBundleMapOver_eq_zero_of_apply_eq_zero hadd hQ hsub0
    have hQneg : Q (-Y) = -Q Y := by
      have h := isBundleMapOver_smul_real hQ (-1) Y
      simpa using h
    have hQdiff : Q (X - Y) = Q X - Q Y := by
      rw [sub_eq_add_neg, hadd, hQneg, sub_eq_add_neg]
    rw [hQdiff, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at hQsub
    exact hQsub
  refine ⟨{
    toFun := fun v ↦ Q (lift v) (φ p)
    map_add' := fun v w ↦ by
      have hsum : lift (v + w) p = (lift v + lift w) p := by
        rw [hlift (v + w), ContMDiffSection.coe_add, Pi.add_apply, hlift v, hlift w]
      rw [huniq _ _ hsum, hadd, ContMDiffSection.coe_add, Pi.add_apply]
    map_smul' := fun r v ↦ by
      have hsm : lift (r • v) p = (r • lift v) p := by
        rw [hlift (r • v), ContMDiffSection.coe_smul, Pi.smul_apply, hlift v]
      rw [huniq _ _ hsm, isBundleMapOver_smul_real hQ, ContMDiffSection.coe_smul, Pi.smul_apply,
        RingHom.id_apply]
  }, fun X ↦ huniq X (lift (X p)) (hlift (X p)).symm⟩

end FiberwiseBundleMap

/-! ### 3. Isometric Gradient Pullback and Theorem 3 (`thm:C_and_Q`) -/

section BlockCorrelationTheorems

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [Bundle.RiemannianBundle (TangentSpace I' : N → Type _)]

/-- **Isometric gradient pullback identity** (`7sup_theorems.tex`, line 53): for a Riemannian
isometry `φ` and smooth function `f : C^∞⟮I', N; ℝ⟯`, the differential of `φ` carries
`∇_M (C f)` to `∇_N f`. -/
theorem mfderiv_mgradient_pullback
    (φ : TauCeti.RiemannianIsometry I I' M N) (f : C^∞⟮I', N; ℝ⟯) (p : M) :
    mfderiv I I' φ p (TauCeti.Manifold.mgradient I (pullbackFunctionalMap φ.toDiffeomorph f) p) =
      TauCeti.Manifold.mgradient I' f (φ p) := by
  have hf : MDifferentiableAt I' 𝓘(ℝ) f (φ p) := f.contMDiff.mdifferentiable (by simp) (φ p)
  exact φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp hf

/-- **Inner-product transfer equation** (`7sup_theorems.tex`, lines 48–58): under exact scalar
transfer `pullbackFunctionalMap φ.toDiffeomorph (F_N r) = F_M r` and gradient transfer
`Q (mgradientField I (F_M r)) = mgradientField I' (F_N r)`,
`⟪Q (∇_M F_{M,r}), ∇_N f⟫_{T_{φ p} N} = ⟪∇_M F_{M,r}, ∇_M (C f)⟫_{T_p M}` for every smooth
scalar test function `f : C^∞⟮I', N; ℝ⟯`. -/
theorem inner_mgradient_transfer
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]
    {ι : Type*} (φ : TauCeti.RiemannianIsometry I I' M N)
    (Q : SmoothVectorField I M → SmoothVectorField I' N)
    (F_M : ι → C^∞⟮I, M; ℝ⟯) (F_N : ι → C^∞⟮I', N; ℝ⟯)
    (hC : ∀ r, pullbackFunctionalMap φ.toDiffeomorph (F_N r) = F_M r)
    (hQ_grad : TransfersGradients I I' Q F_M F_N)
    (r : ι) (f : C^∞⟮I', N; ℝ⟯) (p : M) :
    inner ℝ (Q (mgradientField I (F_M r)) (φ p)) (TauCeti.Manifold.mgradient I' f (φ p)) =
      inner ℝ (TauCeti.Manifold.mgradient I (F_M r) p)
        (TauCeti.Manifold.mgradient I (pullbackFunctionalMap φ.toDiffeomorph f) p) := by
  have hr := congrArg (fun S : SmoothVectorField I' N ↦ S (φ p)) (hQ_grad r)
  simp only [mgradientField_apply] at hr
  rw [hr, ← mfderiv_mgradient_pullback φ (F_N r) p, ← mfderiv_mgradient_pullback φ f p,
    φ.inner_mfderiv, hC r]

private lemma pointwise_eq_of_span_eq_top
    [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]
    {ι : Type*}
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    (φ : TauCeti.RiemannianIsometry I I' M N)
    {Q : SmoothVectorField I M → SmoothVectorField I' N}
    (F_M : ι → C^∞⟮I, M; ℝ⟯) (F_N : ι → C^∞⟮I', N; ℝ⟯)
    (hC : ∀ r, pullbackFunctionalMap φ.toDiffeomorph (F_N r) = F_M r)
    (hQ_lin : IsComplexLinearMap o o' Q)
    (hQ_bundle : IsBundleMapOver φ.toDiffeomorph Q)
    (hQ_grad : TransfersGradients I I' Q F_M F_N)
    {p : M}
    (hspan : Submodule.span ℝ (Set.range fun r ↦ TauCeti.Manifold.mgradient I (F_M r) p) = ⊤) :
    (∀ X : SmoothVectorField I M, Q X (φ p) = pushforwardVectorField φ.toDiffeomorph X (φ p)) ∧
      o.IsOrientationPreservingAt o' φ.toDiffeomorph p := by
  obtain ⟨L, hL⟩ := exists_linearMap_of_isBundleMapOver φ.toDiffeomorph hQ_lin.map_add hQ_bundle p
  have hmf : L = (mfderiv I I' φ.toDiffeomorph p).toLinearMap := by
    ext v
    have hv : v ∈ Submodule.span ℝ
        (Set.range fun r ↦ TauCeti.Manifold.mgradient I (F_M r) p) := by
      rw [hspan]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, rfl⟩
      have hr := congrArg (fun S : SmoothVectorField I' N ↦ S (φ.toDiffeomorph p)) (hQ_grad r)
      simp only [mgradientField_apply] at hr
      have hLp := hL (mgradientField I (F_M r))
      rw [mgradientField_apply, hr] at hLp
      change L (TauCeti.Manifold.mgradient I (F_M r) p) =
        mfderiv I I' φ.toDiffeomorph p (TauCeti.Manifold.mgradient I (F_M r) p)
      rw [← hLp]
      change TauCeti.Manifold.mgradient I' (F_N r) (φ p) =
        mfderiv I I' φ p (TauCeti.Manifold.mgradient I (F_M r) p)
      rw [← mfderiv_mgradient_pullback φ (F_N r) p, hC r]
    · simp
    · intro x y _ _ hx hy
      simp [map_add, hx, hy]
    · intro a x _ hx
      simp [map_smul, hx]
  have hpush : ∀ X : SmoothVectorField I M,
      Q X (φ p) = pushforwardVectorField φ.toDiffeomorph X (φ p) := by
    intro X
    change Q X (φ.toDiffeomorph p) = pushforwardVectorField φ.toDiffeomorph X (φ.toDiffeomorph p)
    rw [hL X, hmf, pushforwardVectorField_apply_self]
    rfl
  refine ⟨hpush, ?_⟩
  have hE : Module.finrank ℝ E = 2 := by simpa using o.card_eq.symm
  have hE' : Module.finrank ℝ E' = 2 := by simpa using o'.card_eq.symm
  obtain ⟨df, hdf⟩ := φ.isLocalRiemannianIsometry.isInvertible_mfderiv p
  have hcomm : ∀ v : TangentSpace I p,
      df.toLinearEquiv ((o.almostComplexStructure.almostComplexStructureAt p).toLinearMap v) =
        (o'.almostComplexStructure.almostComplexStructureAt (φ p)).toLinearMap
          (df.toLinearEquiv v) := by
    intro v
    obtain ⟨X, rfl⟩ := exists_smoothVectorField_eq v
    have hJ : Q ⟨fun x ↦ o.almostComplexStructure x (X x),
          o.almostComplexStructure.contMDiff_apply (b := id) X.contMDiff⟩ (φ p) =
        o'.almostComplexStructure (φ p) (Q X (φ p)) :=
      hQ_lin.map_almostComplexStructure X (φ p)
    have hL1 := hpush ⟨fun x ↦ o.almostComplexStructure x (X x),
      o.almostComplexStructure.contMDiff_apply (b := id) X.contMDiff⟩
    have hL2 := hpush X
    change Q _ (φ.toDiffeomorph p) =
      pushforwardVectorField φ.toDiffeomorph _ (φ.toDiffeomorph p) at hL1
    change Q X (φ.toDiffeomorph p) =
      pushforwardVectorField φ.toDiffeomorph X (φ.toDiffeomorph p) at hL2
    rw [pushforwardVectorField_apply_self] at hL1 hL2
    change Q _ (φ p) = mfderiv I I' φ p (o.almostComplexStructure p (X p)) at hL1
    change Q X (φ p) = mfderiv I I' φ p (X p) at hL2
    rw [hL1, hL2] at hJ
    have hdf_eq : ∀ w : TangentSpace I p, df.toLinearEquiv w = mfderiv I I' φ p w := fun w ↦ by
      change (df : TangentSpace I p →L[ℝ] TangentSpace I' (φ p)) w = mfderiv I I' φ p w
      rw [hdf]
    simp only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      hdf_eq, hJ]
  refine (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
    o o' φ.toDiffeomorph p df (by rw [hdf]; rfl)).mpr ?_
  have ho : o = o.almostComplexStructure.orientation hE :=
    o.almostComplexStructure_orientation_eq.symm
  have ho' : o' = o'.almostComplexStructure.orientation hE' :=
    o'.almostComplexStructure_orientation_eq.symm
  rw [ho, ho', TauCeti.SmoothAlmostComplexStructure.orientationAt_orientation,
    TauCeti.SmoothAlmostComplexStructure.orientationAt_orientation]
  exact TauCeti.AlmostComplexStructure.map_orientation
    (o.almostComplexStructure.almostComplexStructureAt p)
    (o'.almostComplexStructure.almostComplexStructureAt (φ p))
    ((tangentSpaceCastModel I p).toLinearEquiv.finrank_eq.trans hE)
    ((tangentSpaceCastModel I' (φ p)).toLinearEquiv.finrank_eq.trans hE')
    df.toLinearEquiv hcomm

/-- **Correlation of Functional Map and Complex Functional Map Blocks (Theorem 3, `thm:C_and_Q`)**.
Let `(M, o)` and `(N, o')` be oriented smooth Hausdorff Riemannian `2`-manifolds, let `φ : M → N`
be a Riemannian isometry whose pullback `C(f) = f ∘ φ` transfers scalar descriptors
`C(F_{N,r}) = F_{M,r}`, and let `Q` be a complex-linear bundle morphism over `φ` satisfying
`Q (∇_M F_{M,r}) = ∇_N F_{N,r}`. If the descriptor gradients `{∇_M F_{M,r}(p)}` span `T_p M`
over `ℝ` on a dense subset of `M`, then `Q = pushforwardVectorField φ.toDiffeomorph`,
`(C, Q)` satisfies the weak gradient relation Eq.~\eqref{eq:defdT} (`PushforwardInnerEq`), and `φ`
is everywhere orientation-preserving. -/
theorem correlation_of_functional_map_blocks
    [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]
    {ι : Type*}
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    (φ : TauCeti.RiemannianIsometry I I' M N)
    (Q : SmoothVectorField I M → SmoothVectorField I' N)
    (F_M : ι → C^∞⟮I, M; ℝ⟯) (F_N : ι → C^∞⟮I', N; ℝ⟯)
    (hC : ∀ r, pullbackFunctionalMap φ.toDiffeomorph (F_N r) = F_M r)
    (hQ_lin : IsComplexLinearMap o o' Q)
    (hQ_bundle : IsBundleMapOver φ.toDiffeomorph Q)
    (hQ_grad : TransfersGradients I I' Q F_M F_N)
    (hDense : DenseRealGradientSpan I F_M) :
    Q = pushforwardVectorField φ.toDiffeomorph ∧
      PushforwardInnerEq I I' Q φ.toDiffeomorph ∧
      ∀ p, o.IsOrientationPreservingAt o' φ.toDiffeomorph p := by
  have : T2Space N := φ.toDiffeomorph.toHomeomorph.symm.isEmbedding.t2Space
  let S : Set M :=
    {p : M | Submodule.span ℝ (Set.range fun r ↦ TauCeti.Manifold.mgradient I (F_M r) p) = ⊤}
  have hS_dense : Dense S := (denseRealGradientSpan_iff I F_M).mp hDense
  have hφS_dense : Dense (φ.toDiffeomorph '' S) := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    have hpre_ne : (φ.toDiffeomorph ⁻¹' U).Nonempty := by
      obtain ⟨y, hy⟩ := hUne
      refine ⟨φ.toDiffeomorph.symm y, ?_⟩
      change φ.toDiffeomorph (φ.toDiffeomorph.symm y) ∈ U
      rw [φ.toDiffeomorph.apply_symm_apply y]
      exact hy
    obtain ⟨p, hpU, hpS⟩ := hS_dense.inter_open_nonempty (φ.toDiffeomorph ⁻¹' U)
      (hUo.preimage φ.toDiffeomorph.continuous) hpre_ne
    exact ⟨φ.toDiffeomorph p, hpU, p, hpS, rfl⟩
  have hQ_eq : Q = pushforwardVectorField φ.toDiffeomorph := by
    ext X y
    let e := trivializationAt E' (TangentSpace I') y
    have hy : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
    let g₁ : e.baseSet → E' := fun z ↦ (e ⟨z.1, Q X z.1⟩).2
    let g₂ : e.baseSet → E' :=
      fun z ↦ (e ⟨z.1, pushforwardVectorField φ.toDiffeomorph X z.1⟩).2
    have hg₁ : Continuous g₁ := by
      refine continuous_iff_continuousAt.2 fun z ↦ ?_
      have hCont : ContinuousOn (fun w : N ↦ (e ⟨w, Q X w⟩).2) e.baseSet :=
        continuous_snd.comp_continuousOn
          (e.continuousOn.comp (Q X).contMDiff.continuous.continuousOn
            (fun w hw ↦ e.mem_source.mpr hw))
      exact (hCont.continuousAt (e.open_baseSet.mem_nhds z.2)).comp continuousAt_subtype_val
    have hg₂ : Continuous g₂ := by
      refine continuous_iff_continuousAt.2 fun z ↦ ?_
      have hCont : ContinuousOn
          (fun w : N ↦ (e ⟨w, pushforwardVectorField φ.toDiffeomorph X w⟩).2) e.baseSet :=
        continuous_snd.comp_continuousOn
          (e.continuousOn.comp
            (pushforwardVectorField φ.toDiffeomorph X).contMDiff.continuous.continuousOn
            (fun w hw ↦ e.mem_source.mpr hw))
      exact (hCont.continuousAt (e.open_baseSet.mem_nhds z.2)).comp continuousAt_subtype_val
    have hs_dense : Dense (Subtype.val ⁻¹' (φ.toDiffeomorph '' S) : Set e.baseSet) := by
      rw [dense_iff_inter_open]
      intro V hVo hVne
      have hW_open : IsOpen (Subtype.val '' V : Set N) :=
        e.open_baseSet.isOpenMap_subtype_val _ hVo
      have hW_ne : (Subtype.val '' V : Set N).Nonempty := hVne.image Subtype.val
      obtain ⟨w, ⟨⟨z, hzV, rfl⟩, hwS⟩⟩ := hφS_dense.inter_open_nonempty _ hW_open hW_ne
      exact ⟨z, hzV, hwS⟩
    have heq_on : Set.EqOn g₁ g₂ (Subtype.val ⁻¹' (φ.toDiffeomorph '' S) : Set e.baseSet) := by
      rintro z ⟨p, hpS, hpz⟩
      have hpt := (pointwise_eq_of_span_eq_top φ F_M F_N hC hQ_lin hQ_bundle hQ_grad hpS).1 X
      dsimp only [g₁, g₂]
      change (e ⟨z.1, Q X z.1⟩).2 = (e ⟨z.1, pushforwardVectorField φ.toDiffeomorph X z.1⟩).2
      rw [← hpz]
      change (e ⟨φ p, Q X (φ p)⟩).2 =
        (e ⟨φ p, pushforwardVectorField φ.toDiffeomorph X (φ p)⟩).2
      rw [hpt]
    have hg_eq : g₁ ⟨y, hy⟩ = g₂ ⟨y, hy⟩ :=
      congrFun (Continuous.ext_on hs_dense hg₁ hg₂ heq_on) ⟨y, hy⟩
    dsimp only [g₁, g₂] at hg_eq
    have hrec := congrArg (e.symm y) hg_eq
    simpa only [e.symm_apply_apply_mk hy] using hrec
  refine ⟨hQ_eq, ?_, ?_⟩
  · rw [hQ_eq]
    exact (pushforwardInnerEq_iff_eq_pushforward
      (pushforwardVectorField φ.toDiffeomorph) φ.toDiffeomorph).mpr rfl
  · rw [hQ_eq] at hQ_lin
    exact (pushforwardVectorField_isComplexLinear_iff φ.toDiffeomorph).mp hQ_lin |>.2

/-- **Connected single-point orientation-preservation corollary**: if `M` is connected and the
descriptor gradients `{∇_M F_{M,r}(p₀)}` span `T_{p₀} M` over `ℝ` at even a single point
`p₀ : M`, then every hypothesis of Theorem 3 except density already forces `φ` to be
orientation-preserving at every point of `M`. -/
theorem orientationPreserving_of_preconnected_single_span
    [T2Space M] [PreconnectedSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : N → Type _)]
    {ι : Type*}
    {o : TauCeti.Manifold.Orientation I M (Fin 2)}
    {o' : TauCeti.Manifold.Orientation I' N (Fin 2)}
    (φ : TauCeti.RiemannianIsometry I I' M N)
    (Q : SmoothVectorField I M → SmoothVectorField I' N)
    (F_M : ι → C^∞⟮I, M; ℝ⟯) (F_N : ι → C^∞⟮I', N; ℝ⟯)
    (hC : ∀ r, pullbackFunctionalMap φ.toDiffeomorph (F_N r) = F_M r)
    (hQ_lin : IsComplexLinearMap o o' Q)
    (hQ_bundle : IsBundleMapOver φ.toDiffeomorph Q)
    (hQ_grad : TransfersGradients I I' Q F_M F_N)
    (hp₀ : ∃ p₀ : M,
      Submodule.span ℝ (Set.range fun r ↦ TauCeti.Manifold.mgradient I (F_M r) p₀) = ⊤) :
    ∀ p : M, o.IsOrientationPreservingAt o' φ.toDiffeomorph p := by
  obtain ⟨p₀, hp₀_span⟩ := hp₀
  have hpres₀ := (pointwise_eq_of_span_eq_top φ F_M F_N hC hQ_lin hQ_bundle hQ_grad hp₀_span).2
  let S : Set M := {p : M | o.orientationSign o' φ.toDiffeomorph p = 1}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hcont : ContMDiffAt I I' 1 (φ.toDiffeomorph : M → N) p :=
      (φ.toDiffeomorph.contMDiff.of_le (by simp)).contMDiffAt
    have hinv : (mfderiv I I' φ.toDiffeomorph p).IsInvertible :=
      φ.isLocalRiemannianIsometry.isInvertible_mfderiv p
    filter_upwards [o.eventually_orientationSign_eq hcont hinv] with z hz
    change o.orientationSign o' φ.toDiffeomorph z = 1
    rw [hz]
    exact hp
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    have hcont : ContMDiffAt I I' 1 (φ.toDiffeomorph : M → N) p :=
      (φ.toDiffeomorph.contMDiff.of_le (by simp)).contMDiffAt
    have hinv : (mfderiv I I' φ.toDiffeomorph p).IsInvertible :=
      φ.isLocalRiemannianIsometry.isInvertible_mfderiv p
    filter_upwards [o.eventually_orientationSign_eq hcont hinv] with z hz
    change o.orientationSign o' φ.toDiffeomorph z ≠ 1
    rw [hz]
    exact hp
  have hp₀_mem : p₀ ∈ S := (o.orientationSign_eq_one_iff).mpr hpres₀
  have hUniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨p₀, hp₀_mem⟩
  intro p
  have hp_mem : p ∈ S := hUniv ▸ Set.mem_univ p
  exact (o.orientationSign_eq_one_iff).mp hp_mem

end BlockCorrelationTheorems

end Papers.arxiv_2204_13453
