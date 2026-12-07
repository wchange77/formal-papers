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

public import Papers.arxiv_2204_13453.UnsupervisedLosses
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Intrinsic Symmetry Ambiguity for Unsupervised Functional Map Networks

This module proves Theorem 1 (`thm:main`) of Donati, Corman, and Ovsjanikov (*Deep
Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape Matching*,
`arXiv:2204.13453v1`) at the point-correspondence, smooth feature-assignment, and generic neural
network parameter levels under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13453.theorem_symmetry_ambiguity_correspondence`: any orientation-preserving
  isometric correspondence family on manifolds admitting orientation-reversing isometric
  self-symmetries has a strictly distinct orientation-reversing isometric twin attaining zero
  `geodesicDistortionLoss`.
* `Papers.arxiv_2204_13453.theorem_generic_network_symmetry_twin_minimizer`,
  `Papers.arxiv_2204_13453.softGeodesicDistortionLoss_generic_network_symmetry_twin`: any
  non-symmetric global minimizer of an isometry-invariant loss under a generic (`Surjective`)
  neural network admits a distinct symmetry-twin global minimizer.
* `Papers.arxiv_2204_13453.theorem_symmetry_ambiguity_features`: whenever `k ≤ d` and `0 < d`,
  there exist two strictly distinct smooth feature families `F₁ ≠ F₂` simultaneously achieving
  global minimum `0` for `surfmnetLoss`, `cyclicFMLoss`, `weaklySupervisedFMLoss`, and
  `heatKernelFMLoss`.
* `Papers.arxiv_2204_13453.theorem_generic_network_two_global_optima`: parameter-space
  global-optimum ambiguity (`θ₁ ≠ θ₂` with `net θ₁ ≠ net θ₂`) for any generic (`Surjective`)
  neural network across all four spectral unsupervised losses.

## Source correspondence

* `2backg.tex` (Section 3.1, Theorem `\ref{thm:main}`):
  `theorem_symmetry_ambiguity_correspondence`, `theorem_symmetry_ambiguity_features`,
  `theorem_generic_network_symmetry_twin_minimizer`,
  `softGeodesicDistortionLoss_generic_network_symmetry_twin`,
  `theorem_generic_network_two_global_optima`.
* `7sup_theorems.tex` (Appendix A, proof of
  Theorem `\ref{thm:main}`): all ambiguity theorems in this module.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13453

open Bundle MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius Real Topology

/-! ### 1. Correspondence-Level Symmetry Ambiguity -/

section CorrespondenceAmbiguity

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  {H : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : Fin (m + 1) → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, LindelofSpace (M i)]
  [∀ i, Bundle.RiemannianBundle (TangentSpace (I i) : M i → Type _)]
  [∀ i, IsContinuousRiemannianBundle (E i) (TangentSpace (I i) : M i → Type _)]

private lemma geodesicDistortionLoss_eq_zero_of_riemannianIsometry
    (φ : ∀ i j, TauCeti.RiemannianIsometry (I i) (I j) (M i) (M j)) :
    geodesicDistortionLoss I M (fun i j ↦ (φ i j : M i → M j)) = 0 := by
  rw [geodesicDistortionLoss_def]
  simp only [(φ _ _).riemannianEDist_eq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero, Finset.sum_const_zero]

/-- Symmetry ambiguity at the point-correspondence level: on pairwise isometric oriented
Riemannian manifolds admitting orientation-reversing isometric self-symmetries `T i`, any
orientation-preserving isometric correspondence family `φ` achieves zero geodesic distortion loss
and admits a strictly distinct isometric correspondence family `φ'` with zero geodesic distortion
loss and reversed orientation at every point. -/
theorem theorem_symmetry_ambiguity_correspondence [∀ i, Nonempty (M i)]
    (o : ∀ i, TauCeti.Manifold.Orientation (I i) (M i) (Fin 2))
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (hT : ∀ i, IsOrientationReversingSymmetry (o i) (T i))
    (φ : ∀ i j, TauCeti.RiemannianIsometry (I i) (I j) (M i) (M j))
    (hφ : ∀ i j x, (o i).IsOrientationPreservingAt (o j) (φ i j) x) :
    ∃ φ' : ∀ i j, TauCeti.RiemannianIsometry (I i) (I j) (M i) (M j),
      (fun i j ↦ (φ' i j : M i → M j)) ≠ (fun i j ↦ (φ i j : M i → M j)) ∧
      geodesicDistortionLoss I M (fun i j ↦ (φ i j : M i → M j)) = 0 ∧
      geodesicDistortionLoss I M (fun i j ↦ (φ' i j : M i → M j)) = 0 ∧
      (∀ i j x, (o i).IsOrientationReversingAt (o j) (φ' i j) x) := by
  refine ⟨fun i j ↦ (T i).trans (φ i j), ?_,
    geodesicDistortionLoss_eq_zero_of_riemannianIsometry φ,
    geodesicDistortionLoss_eq_zero_of_riemannianIsometry (fun i j ↦ (T i).trans (φ i j)),
    fun i j x ↦ ?_⟩
  · intro heq
    have h00 : ∀ x : M 0, φ 0 0 (T 0 x) = φ 0 0 x := fun x ↦ by
      simpa only [RiemannianIsometry.trans_apply] using congrFun (congrFun (congrFun heq 0) 0) x
    exact (hT 0).ne_id (funext fun x ↦ (φ 0 0).toDiffeomorph.injective (h00 x))
  · have hcomp : ((T i).trans (φ i j) : M i → M j) = fun z ↦ φ i j (T i z) :=
      funext fun z ↦ RiemannianIsometry.trans_apply _ _ z
    have hTi := hT i
    rw [isOrientationReversingSymmetry_iff] at hTi
    rw [hcomp]
    exact (hφ i j (T i x)).comp_reversing (hTi x)

end CorrespondenceAmbiguity

/-! ### 2. Generic Neural Network Symmetry-Twin Global Minimizer -/

section GenericNetworkTwin

variable {m d : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {H : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : Fin (m + 1) → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  [∀ i, Bundle.RiemannianBundle (TangentSpace (I i) : M i → Type _)]

/-- For any generic neural network `net : Θ → ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯`
(`Function.Surjective net`) and any feature-level objective `L` invariant under pulling back
features along Riemannian self-isometries `T i`, every global minimizer `θ₁ : Θ` whose output
`net θ₁` is not `T`-invariant admits a distinct symmetry-twin parameter configuration `θ₂ ≠ θ₁`
with `net θ₂ ≠ net θ₁` that also attains the global minimum of `L ∘ net`. -/
theorem theorem_generic_network_symmetry_twin_minimizer {Θ : Type*}
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (L : (∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) → ℝ)
    (hL : ∀ F, L (fun i r ↦ (F i r).comp (T i).toContMDiffMap) = L F)
    (net : Θ → ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) (hnet : Function.Surjective net)
    {θ₁ : Θ} (hmin : IsMinOn (fun θ ↦ L (net θ)) Set.univ θ₁)
    (hnsym : (fun i r ↦ (net θ₁ i r).comp (T i).toContMDiffMap) ≠ net θ₁) :
    ∃ θ₂ : Θ, θ₂ ≠ θ₁ ∧ net θ₂ ≠ net θ₁ ∧ L (net θ₂) = L (net θ₁) ∧
      IsMinOn (fun θ ↦ L (net θ)) Set.univ θ₂ := by
  obtain ⟨θ₂, hθ₂⟩ := hnet (fun i r ↦ (net θ₁ i r).comp (T i).toContMDiffMap)
  have hnet_ne : net θ₂ ≠ net θ₁ := hθ₂.symm ▸ hnsym
  have hθ_ne : θ₂ ≠ θ₁ := fun h ↦ hnet_ne (congrArg net h)
  have hL_eq : L (net θ₂) = L (net θ₁) := by
    rw [hθ₂, hL]
  refine ⟨θ₂, hθ_ne, hnet_ne, hL_eq, fun θ hθ ↦ ?_⟩
  change L (net θ₂) ≤ L (net θ)
  rw [hL_eq]
  exact hmin hθ

end GenericNetworkTwin

section SoftDistortionTwin

variable {m k d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ E (H i)} {M : Fin (m + 1) → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)] [∀ i, CompactSpace (M i)]
  [∀ i, (I i).Boundaryless] [∀ i, T2Space (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, Bundle.RiemannianBundle (TangentSpace (I i) : M i → Type _)]
  [∀ i, IsContinuousRiemannianBundle E (TangentSpace (I i) : M i → Type _)]
  [∀ i, IsContMDiffRiemannianBundle (I i) ∞ E (TangentSpace (I i) : M i → Type _)]

/-- Specialization of `theorem_generic_network_symmetry_twin_minimizer` to
`softGeodesicDistortionLoss`: any non-symmetric global minimizer `θ₁` of a generic neural network
trained under `softGeodesicDistortionLoss` has a distinct symmetry-twin global minimizer
`θ₂ ≠ θ₁` with `net θ₂ ≠ net θ₁`. -/
theorem softGeodesicDistortionLoss_generic_network_symmetry_twin {Θ : Type*}
    (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (net : Θ → ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) (hnet : Function.Surjective net)
    {θ₁ : Θ}
    (hmin : IsMinOn (fun θ ↦ softGeodesicDistortionLoss B (net θ)) Set.univ θ₁)
    (hnsym : (fun i r ↦ (net θ₁ i r).comp (T i).toContMDiffMap) ≠ net θ₁) :
    ∃ θ₂ : Θ, θ₂ ≠ θ₁ ∧ net θ₂ ≠ net θ₁ ∧
      softGeodesicDistortionLoss B (net θ₂) = softGeodesicDistortionLoss B (net θ₁) ∧
      IsMinOn (fun θ ↦ softGeodesicDistortionLoss B (net θ)) Set.univ θ₂ :=
  theorem_generic_network_symmetry_twin_minimizer T (softGeodesicDistortionLoss B)
    (softGeodesicDistortionLoss_comp_isometry B T) net hnet hmin hnsym

end SoftDistortionTwin

/-! ### 3. Feature-Level and Generic Neural Network Global-Optimum Ambiguity -/

section FeatureAmbiguity

variable {m k d s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ E (H i)} {M : Fin (m + 1) → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)] [∀ i, CompactSpace (M i)]
  [∀ i, (I i).Boundaryless] [∀ i, T2Space (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, Bundle.RiemannianBundle (TangentSpace (I i) : M i → Type _)]
  [∀ i, IsContinuousRiemannianBundle E (TangentSpace (I i) : M i → Type _)]
  [∀ i, IsContMDiffRiemannianBundle (I i) ∞ E (TangentSpace (I i) : M i → Type _)]

omit [∀ i, (I i).Boundaryless] [∀ i, T2Space (M i)]
  [∀ i, IsContMDiffRiemannianBundle (I i) ∞ E (TangentSpace (I i) : M i → Type _)] in
private lemma integrable_smooth_mul_zero (f g : C^∞⟮I 0, M 0; ℝ⟯) :
    Integrable (fun x ↦ f x * g x) (TauCeti.riemannianVolume (I 0) (M 0)) :=
  ((map_continuous f).mul (map_continuous g)).integrable_of_compactSpace

private lemma proj_mul_transpose_eq_one_of_orthonormal_cols
    (B₀ : SpectralEigenbasis (I 0) (M 0) k) (F₀ : Fin d → C^∞⟮I 0, M 0; ℝ⟯) (hkd : k ≤ d)
    (hproj : ∀ r : Fin d, ∀ h : r.1 < k, ∀ c : Fin k,
      ∫ x, B₀.eigfun c x * F₀ r x ∂TauCeti.riemannianVolume (I 0) (M 0) =
        if c = ⟨r.1, h⟩ then 1 else 0)
    (hperp : ∀ r : Fin d, ¬ r.1 < k → ∀ c : Fin k,
      ∫ x, B₀.eigfun c x * F₀ r x ∂TauCeti.riemannianVolume (I 0) (M 0) = 0) :
    spectralProj B₀ F₀ * (spectralProj B₀ F₀)ᵀ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hentry : ∀ c : Fin k, ∀ r : Fin d,
      spectralProj B₀ F₀ c r = if h : r.1 < k then (if c = ⟨r.1, h⟩ then 1 else 0) else 0 :=
    fun c r ↦ by
      rw [spectralProj_apply]
      by_cases hr : r.1 < k
      · simp only [hr, ↓reduceDIte]
        exact hproj r hr c
      · simp only [hr, ↓reduceDIte]
        exact hperp r hr c
  simp_rw [Matrix.transpose_apply, hentry]
  have hterm : ∀ r : Fin d,
      (if h : r.1 < k then (if a = ⟨r.1, h⟩ then (1 : ℝ) else 0) else 0) *
        (if h : r.1 < k then (if b = ⟨r.1, h⟩ then 1 else 0) else 0) =
      if r = ⟨a.1, Nat.lt_of_lt_of_le a.2 hkd⟩ then (if a = b then 1 else 0) else 0 := fun r ↦ by
    by_cases hr : r.1 < k
    · simp only [hr, ↓reduceDIte]
      by_cases hreq : r = ⟨a.1, Nat.lt_of_lt_of_le a.2 hkd⟩
      · subst hreq
        by_cases hab : a = b
        · subst hab
          simp
        · have hne : b ≠ ⟨a.1, hr⟩ := fun h ↦ hab (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
          simp [hab, hne]
      · have hne : a ≠ ⟨r.1, hr⟩ := fun h ↦ hreq (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
        simp [hreq, hne]
    · have hreq : r ≠ ⟨a.1, Nat.lt_of_lt_of_le a.2 hkd⟩ := fun h ↦ hr (h ▸ a.2)
      simp [hr, hreq]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

private lemma exists_base_features_proj_mul_transpose [Nonempty (M 0)]
    (o₀ : TauCeti.Manifold.Orientation (I 0) (M 0) (Fin 2))
    (T₀ : TauCeti.RiemannianIsometry (I 0) (I 0) (M 0) (M 0))
    (hT₀ : IsOrientationReversingSymmetry o₀ T₀) (B₀ : SpectralEigenbasis (I 0) (M 0) k)
    (hkd : k ≤ d) (hd : 0 < d) :
    ∃ F₀ : Fin d → C^∞⟮I 0, M 0; ℝ⟯,
      spectralProj B₀ F₀ * (spectralProj B₀ F₀)ᵀ = 1 ∧
      ∃ r₀ : Fin d, ((F₀ r₀ : M 0 → ℝ) ∘ T₀) ≠ F₀ r₀ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨g, hg⟩ := hT₀.exists_smoothFun_comp_ne
    refine ⟨fun _ ↦ g, ?_, ⟨0, hd⟩, hg⟩
    ext a _
    exact Fin.elim0 a
  · by_cases ha : ∃ a : Fin k, ((B₀.eigfun a : M 0 → ℝ) ∘ T₀) ≠ B₀.eigfun a
    · obtain ⟨a₀, ha₀⟩ := ha
      let F₀ : Fin d → C^∞⟮I 0, M 0; ℝ⟯ :=
        fun r ↦ if h : r.1 < k then B₀.eigfun ⟨r.1, h⟩ else 0
      refine ⟨F₀, proj_mul_transpose_eq_one_of_orthonormal_cols B₀ F₀ hkd
        (fun r hr c ↦ by simp [F₀, hr, B₀.orthonormal c ⟨r.1, hr⟩])
        (fun r hr c ↦ by simp [F₀, hr]),
        ⟨a₀.1, Nat.lt_of_lt_of_le a₀.2 hkd⟩, ?_⟩
      have hF : F₀ ⟨a₀.1, Nat.lt_of_lt_of_le a₀.2 hkd⟩ = B₀.eigfun a₀ := by simp [F₀, a₀.2]
      rwa [hF]
    · push Not at ha
      obtain ⟨g, hg⟩ := hT₀.exists_smoothFun_comp_ne
      let coeff : Fin k → ℝ :=
        fun a ↦ ∫ x, B₀.eigfun a x * g x ∂TauCeti.riemannianVolume (I 0) (M 0)
      let gProj : C^∞⟮I 0, M 0; ℝ⟯ := ∑ a : Fin k, coeff a • B₀.eigfun a
      let gPerp : C^∞⟮I 0, M 0; ℝ⟯ := g - gProj
      have hgProj_apply : ∀ x : M 0, gProj x = ∑ b : Fin k, coeff b * B₀.eigfun b x := fun x ↦ by
        dsimp only [gProj]
        induction (Finset.univ : Finset (Fin k)) using Finset.induction with
        | empty => simp
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb, ContMDiffMap.coe_add, Pi.add_apply,
            ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
      have horth : ∀ c : Fin k,
          ∫ x, B₀.eigfun c x * gPerp x ∂TauCeti.riemannianVolume (I 0) (M 0) = 0 := fun c ↦ by
        have hpt : ∀ x : M 0, B₀.eigfun c x * gPerp x =
            B₀.eigfun c x * g x - ∑ b : Fin k, coeff b * (B₀.eigfun c x * B₀.eigfun b x) :=
          fun x ↦ by
            rw [ContMDiffMap.coe_sub, Pi.sub_apply, hgProj_apply x, mul_sub, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
          integral_sub (integrable_smooth_mul_zero (B₀.eigfun c) g)
            (integrable_finsetSum _ fun b _ ↦
              (integrable_smooth_mul_zero (B₀.eigfun c) (B₀.eigfun b)).const_mul _),
          integral_finsetSum _ fun b _ ↦
            (integrable_smooth_mul_zero (B₀.eigfun c) (B₀.eigfun b)).const_mul _]
        simp_rw [integral_const_mul, B₀.orthonormal, mul_ite, mul_one, mul_zero]
        simp [coeff]
      have hgPerp_ne : ((gPerp : M 0 → ℝ) ∘ T₀) ≠ gPerp := fun heq ↦ by
        apply hg
        ext x
        have hx := congrFun heq x
        simp only [Function.comp_apply, gPerp, ContMDiffMap.coe_sub, Pi.sub_apply] at hx ⊢
        rw [hgProj_apply (T₀ x), hgProj_apply x] at hx
        have hsum_eq : (∑ b : Fin k, coeff b * B₀.eigfun b (T₀ x)) =
            ∑ b : Fin k, coeff b * B₀.eigfun b x :=
          Finset.sum_congr rfl fun b _ ↦ by
            have hb : B₀.eigfun b (T₀ x) = B₀.eigfun b x := congrFun (ha b) x
            rw [hb]
        rw [hsum_eq] at hx
        linarith
      let k0 : Fin k := ⟨0, hk0⟩
      let F₀ : Fin d → C^∞⟮I 0, M 0; ℝ⟯ := fun r ↦
        if h : r.1 < k then
          if r.1 = 0 then B₀.eigfun k0 + gPerp else B₀.eigfun ⟨r.1, h⟩
        else 0
      refine ⟨F₀, proj_mul_transpose_eq_one_of_orthonormal_cols B₀ F₀ hkd ?_ ?_, ⟨0, hd⟩, ?_⟩
      · intro r hr c
        by_cases hr0 : r.1 = 0
        · have hFr : F₀ r = B₀.eigfun k0 + gPerp := by
            simp only [F₀, hr0, ↓reduceIte, hk0, ↓reduceDIte]
          have hrk : (⟨r.1, hr⟩ : Fin k) = k0 := Fin.ext hr0
          have hpt : ∀ x : M 0, B₀.eigfun c x * F₀ r x =
              B₀.eigfun c x * B₀.eigfun k0 x + B₀.eigfun c x * gPerp x := fun x ↦ by
            rw [hFr, ContMDiffMap.coe_add, Pi.add_apply, mul_add]
          rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
            integral_add (integrable_smooth_mul_zero (B₀.eigfun c) (B₀.eigfun k0))
              (integrable_smooth_mul_zero (B₀.eigfun c) gPerp),
            B₀.orthonormal c k0, horth c, add_zero, hrk]
        · have hFr : F₀ r = B₀.eigfun ⟨r.1, hr⟩ := by simp [F₀, hr, hr0]
          rw [hFr, B₀.orthonormal c ⟨r.1, hr⟩]
      · intro r hr c
        simp [F₀, hr]
      · have hF0 : F₀ ⟨0, hd⟩ = B₀.eigfun k0 + gPerp := by simp [F₀, hk0]
        intro heq
        apply hgPerp_ne
        ext x
        have hx := congrFun heq x
        simp only [Function.comp_apply, hF0, ContMDiffMap.coe_add, Pi.add_apply] at hx
        have hb : B₀.eigfun k0 (T₀ x) = B₀.eigfun k0 x := congrFun (ha k0) x
        rw [hb] at hx
        exact add_left_cancel hx

/-- Symmetry ambiguity of unsupervised functional map losses at the feature level: on pairwise
isometric compact oriented Riemannian manifolds admitting orientation-reversing isometric
self-symmetries `T i` and compatible spectral bases `B i` of size `k ≤ d` (`0 < d`), there exist
at least two strictly distinct smooth feature assignments `F₁ ≠ F₂` that both achieve the global
minimum `0` of `surfmnetLoss`, `cyclicFMLoss`, `weaklySupervisedFMLoss`, and `heatKernelFMLoss`. -/
theorem theorem_symmetry_ambiguity_features [∀ i, Nonempty (M i)]
    (o : ∀ i, TauCeti.Manifold.Orientation (I i) (M i) (Fin 2))
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (hT : ∀ i, IsOrientationReversingSymmetry (o i) (T i))
    (Φ : ∀ i j, TauCeti.RiemannianIsometry (I i) (I j) (M i) (M j))
    (hΦ₀ : Φ 0 0 = TauCeti.RiemannianIsometry.refl (I 0) (M 0))
    (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (hB : ∀ i a, (B i).eigval a = (B 0).eigval a ∧
      ∀ x, (B i).eigfun a (Φ 0 i x) = (B 0).eigfun a x)
    (t : Fin s → ℝ) (hkd : k ≤ d) (hd : 0 < d) :
    ∃ F₁ F₂ : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯,
      F₁ ≠ F₂ ∧ surfmnetLoss B F₁ = 0 ∧ surfmnetLoss B F₂ = 0 ∧
      cyclicFMLoss B F₁ = 0 ∧ cyclicFMLoss B F₂ = 0 ∧
      weaklySupervisedFMLoss B F₁ = 0 ∧ weaklySupervisedFMLoss B F₂ = 0 ∧
      heatKernelFMLoss B t F₁ = 0 ∧ heatKernelFMLoss B t F₂ = 0 := by
  obtain ⟨F₀, hA, r₀, hr₀⟩ :=
    exists_base_features_proj_mul_transpose (o 0) (T 0) (hT 0) (B 0) hkd hd
  let F₁ : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯ := fun i r ↦ (F₀ r).comp (Φ 0 i).symm.toContMDiffMap
  let F₂ : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯ := fun i r ↦ (F₁ i r).comp (T i).toContMDiffMap
  have hproj : ∀ i, spectralProj (B i) (F₁ i) = spectralProj (B 0) F₀ := fun i ↦ by
    have hmp := (Φ 0 i).measurePreserving_riemannianVolume
    have hemb := (Φ 0 i).toDiffeomorph.toHomeomorph.measurableEmbedding
    ext a r
    rw [spectralProj_apply, spectralProj_apply]
    have hpt : ∀ x : M 0, (B i).eigfun a (Φ 0 i x) * F₁ i r (Φ 0 i x) =
        (B 0).eigfun a x * F₀ r x := fun x ↦ by
      have hval : F₁ i r (Φ 0 i x) = F₀ r x := by
        change F₀ r ((Φ 0 i).symm (Φ 0 i x)) = F₀ r x
        rw [(Φ 0 i).symm_apply_apply]
      rw [hval, (hB i a).2 x]
    rw [← hmp.integral_comp hemb (fun y ↦ (B i).eigfun a y * F₁ i r y)]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hmul : ∀ i r, spectralMulMat (B i) (F₁ i r) = spectralMulMat (B 0) (F₀ r) := fun i r ↦ by
    have hmp := (Φ 0 i).measurePreserving_riemannianVolume
    have hemb := (Φ 0 i).toDiffeomorph.toHomeomorph.measurableEmbedding
    ext a b
    rw [spectralMulMat_apply, spectralMulMat_apply]
    have hpt : ∀ x : M 0,
        (B i).eigfun a (Φ 0 i x) * (F₁ i r (Φ 0 i x) * (B i).eigfun b (Φ 0 i x)) =
          (B 0).eigfun a x * (F₀ r x * (B 0).eigfun b x) := fun x ↦ by
      have hval : F₁ i r (Φ 0 i x) = F₀ r x := by
        change F₀ r ((Φ 0 i).symm (Φ 0 i x)) = F₀ r x
        rw [(Φ 0 i).symm_apply_apply]
      rw [hval, (hB i a).2 x, (hB i b).2 x]
    rw [← hmp.integral_comp hemb (fun y ↦ (B i).eigfun a y * (F₁ i r y * (B i).eigfun b y))]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hfmap : ∀ i j, fmapBetween (B i) (B j) (F₁ i) (F₁ j) = 1 := fun i j ↦ by
    rw [fmapBetween_eq_mul_pinv, hproj i, hproj j,
      pinv_eq_transpose_of_mul_transpose_eq_one hA, hA]
  have heig : ∀ i, Matrix.diagonal (B i).eigval = Matrix.diagonal (B 0).eigval := fun i ↦ by
    congr 1
    ext a
    exact (hB i a).1
  have hheat : ∀ i τ, heatKernelMat (B i) τ = heatKernelMat (B 0) τ := fun i τ ↦ by
    rw [heatKernelMat_def, heatKernelMat_def]
    congr 1
    ext a
    rw [(hB i a).1]
  have hsurfm1 : surfmnetLoss B F₁ = 0 := by
    rw [surfmnetLoss_def]
    simp [hfmap, heig, hmul]
  have hcyc1 : cyclicFMLoss B F₁ = 0 := by
    rw [cyclicFMLoss_def]
    simp [hfmap, heig]
  have hweak1 : weaklySupervisedFMLoss B F₁ = 0 := by
    rw [weaklySupervisedFMLoss_def]
    simp [hfmap, heig]
  have hheat1 : heatKernelFMLoss B t F₁ = 0 := by
    rw [heatKernelFMLoss_def]
    simp [hfmap, hheat]
  refine ⟨F₁, F₂, ?_, hsurfm1, ?_, hcyc1, ?_, hweak1, ?_, hheat1, ?_⟩
  · intro heq
    apply hr₀
    ext x
    have hx := congrArg (fun F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯ ↦ F 0 r₀ x) heq
    have hF1 : F₁ 0 r₀ x = F₀ r₀ x := by
      change F₀ r₀ ((Φ 0 0).symm x) = F₀ r₀ x
      rw [hΦ₀, RiemannianIsometry.symm_refl, RiemannianIsometry.refl_apply]
    have hF2 : F₂ 0 r₀ x = F₀ r₀ (T 0 x) := by
      change F₀ r₀ ((Φ 0 0).symm (T 0 x)) = F₀ r₀ (T 0 x)
      rw [hΦ₀, RiemannianIsometry.symm_refl, RiemannianIsometry.refl_apply]
    rw [hF1, hF2] at hx
    exact hx.symm
  · rw [surfmnetLoss_comp_isometry B T F₁, hsurfm1]
  · rw [cyclicFMLoss_comp_isometry B T F₁, hcyc1]
  · rw [weaklySupervisedFMLoss_comp_isometry B T F₁, hweak1]
  · rw [heatKernelFMLoss_comp_isometry B T t F₁, hheat1]

/-- Parameter-space global-optimum symmetry ambiguity for generic neural networks: on pairwise
isometric compact oriented Riemannian manifolds admitting orientation-reversing isometric
self-symmetries `T i` and compatible spectral bases `B i` of size `k ≤ d` (`0 < d`), any generic
neural network `net : Θ → ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯` (`Function.Surjective net`) admits at
least two distinct parameter configurations `θ₁ ≠ θ₂` producing distinct feature families
`net θ₁ ≠ net θ₂` that both attain the global minimum (`IsMinOn` on `Set.univ`, with optimal value
`0`) of `surfmnetLoss`, `cyclicFMLoss`, `weaklySupervisedFMLoss`, and `heatKernelFMLoss`. -/
theorem theorem_generic_network_two_global_optima [∀ i, Nonempty (M i)]
    (o : ∀ i, TauCeti.Manifold.Orientation (I i) (M i) (Fin 2))
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (hT : ∀ i, IsOrientationReversingSymmetry (o i) (T i))
    (Φ : ∀ i j, TauCeti.RiemannianIsometry (I i) (I j) (M i) (M j))
    (hΦ₀ : Φ 0 0 = TauCeti.RiemannianIsometry.refl (I 0) (M 0))
    (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (hB : ∀ i a, (B i).eigval a = (B 0).eigval a ∧
      ∀ x, (B i).eigfun a (Φ 0 i x) = (B 0).eigfun a x)
    (t : Fin s → ℝ) (hkd : k ≤ d) (hd : 0 < d)
    {Θ : Type*} (net : Θ → ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) (hnet : Function.Surjective net) :
    ∃ θ₁ θ₂ : Θ,
      θ₁ ≠ θ₂ ∧ net θ₁ ≠ net θ₂ ∧
      IsMinOn (fun θ ↦ surfmnetLoss B (net θ)) Set.univ θ₁ ∧
      IsMinOn (fun θ ↦ surfmnetLoss B (net θ)) Set.univ θ₂ ∧
      IsMinOn (fun θ ↦ cyclicFMLoss B (net θ)) Set.univ θ₁ ∧
      IsMinOn (fun θ ↦ cyclicFMLoss B (net θ)) Set.univ θ₂ ∧
      IsMinOn (fun θ ↦ weaklySupervisedFMLoss B (net θ)) Set.univ θ₁ ∧
      IsMinOn (fun θ ↦ weaklySupervisedFMLoss B (net θ)) Set.univ θ₂ ∧
      IsMinOn (fun θ ↦ heatKernelFMLoss B t (net θ)) Set.univ θ₁ ∧
      IsMinOn (fun θ ↦ heatKernelFMLoss B t (net θ)) Set.univ θ₂ := by
  obtain ⟨F₁, F₂, hFne, hs₁, hs₂, hc₁, hc₂, hw₁, hw₂, hh₁, hh₂⟩ :=
    theorem_symmetry_ambiguity_features o T hT Φ hΦ₀ B hB t hkd hd
  obtain ⟨θ₁, hθ₁⟩ := hnet F₁
  obtain ⟨θ₂, hθ₂⟩ := hnet F₂
  have hnet_ne : net θ₁ ≠ net θ₂ := by
    rwa [hθ₁, hθ₂]
  have hθ_ne : θ₁ ≠ θ₂ := fun h ↦ hnet_ne (congrArg net h)
  refine ⟨θ₁, θ₂, hθ_ne, hnet_ne,
    fun θ _ ↦ ?_, fun θ _ ↦ ?_, fun θ _ ↦ ?_, fun θ _ ↦ ?_,
    fun θ _ ↦ ?_, fun θ _ ↦ ?_, fun θ _ ↦ ?_, fun θ _ ↦ ?_⟩
  · change surfmnetLoss B (net θ₁) ≤ surfmnetLoss B (net θ)
    rw [hθ₁, hs₁]
    exact surfmnetLoss_nonneg B (net θ)
  · change surfmnetLoss B (net θ₂) ≤ surfmnetLoss B (net θ)
    rw [hθ₂, hs₂]
    exact surfmnetLoss_nonneg B (net θ)
  · change cyclicFMLoss B (net θ₁) ≤ cyclicFMLoss B (net θ)
    rw [hθ₁, hc₁]
    exact cyclicFMLoss_nonneg B (net θ)
  · change cyclicFMLoss B (net θ₂) ≤ cyclicFMLoss B (net θ)
    rw [hθ₂, hc₂]
    exact cyclicFMLoss_nonneg B (net θ)
  · change weaklySupervisedFMLoss B (net θ₁) ≤ weaklySupervisedFMLoss B (net θ)
    rw [hθ₁, hw₁]
    exact weaklySupervisedFMLoss_nonneg B (net θ)
  · change weaklySupervisedFMLoss B (net θ₂) ≤ weaklySupervisedFMLoss B (net θ)
    rw [hθ₂, hw₂]
    exact weaklySupervisedFMLoss_nonneg B (net θ)
  · change heatKernelFMLoss B t (net θ₁) ≤ heatKernelFMLoss B t (net θ)
    rw [hθ₁, hh₁]
    exact heatKernelFMLoss_nonneg B t (net θ)
  · change heatKernelFMLoss B t (net θ₂) ≤ heatKernelFMLoss B t (net θ)
    rw [hθ₂, hh₂]
    exact heatKernelFMLoss_nonneg B t (net θ)

end FeatureAmbiguity

end Papers.arxiv_2204_13453

end

end
