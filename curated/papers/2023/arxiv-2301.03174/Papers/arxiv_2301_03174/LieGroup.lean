module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Liqun Qi, Xiangke Wang, Chunfeng Cui, "Augmented Quaternion and Augmented Unit Quaternion
   Optimization", arXiv:2301.03174 (v1), https://arxiv.org/abs/2301.03174. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2301_03174.Algebra
public import TauCeti.Geometry.Manifold.PullbackGroupoid

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lie Group Structure and Identity Tangent Space of Augmented Unit Quaternions

Real-analytic (`C^ω`) and smooth (`C^∞`) 6-dimensional manifold and Lie group structures on the
augmented unit quaternions `AugmentedUnitQuaternion` (`𝔸𝕌`), together with the identification of
its tangent space at the identity `T_e(𝔸𝕌)` with the 6-dimensional space of augmented vector
quaternions `AugmentedVectorQuaternion` (`𝔸𝕍`), from `main.tex`
(`arXiv:2301.03174v1`, Sections 3 and 4), proved under standard Lean axioms:

* **Main declarations**: `quatEuclideanEquiv`, `norm_quatEuclideanEquiv_sq`,
  `quatEuclideanEquiv_mem_sphere_iff`, `unitQuatSphereHomeomorph`,
  `AugmentedUnitQuaternion.instTopologicalSpace`, `AugmentedUnitQuaternion.isInducing_toAQ`,
  `AugmentedUnitQuaternion.isEmbedding_toAQ`, `AugmentedUnitQuaternion.isClosed_range_toAQ`,
  `AugmentedUnitQuaternion.sphereProdHomeomorph`, `AugmentedUnitQuaternion.ModelSpace`,
  `AugmentedUnitQuaternion.ModelVectorSpace`, `AugmentedUnitQuaternion.modelAUQ`,
  `AugmentedUnitQuaternion.finrank_modelVectorSpace`,
  `AugmentedUnitQuaternion.finrank_tangentSpace`, `AugmentedUnitQuaternion.instChartedSpace`,
  `AugmentedUnitQuaternion.instIsManifoldOmega`, `AugmentedUnitQuaternion.isManifold_infty`,
  `AugmentedUnitQuaternion.sphereProdDiffeomorph`, `AugmentedUnitQuaternion.contMDiff_toAQ`,
  `AugmentedUnitQuaternion.contMDiff_mk_auq`, `AugmentedUnitQuaternion.contMDiff_mul_auq`,
  `AugmentedUnitQuaternion.contMDiff_inv_auq`, `AugmentedUnitQuaternion.contMDiff_div_auq`,
  `AugmentedUnitQuaternion.instLieGroupOmega`, `AugmentedUnitQuaternion.thm_auq_lieGroup`,
  `AugmentedUnitQuaternion.hasDerivAt_toAQ_mem_avq`,
  `AugmentedUnitQuaternion.hasDerivAt_toAQ_eq_half_ofVec`,
  `AugmentedUnitQuaternion.kinematicCurve`, `AugmentedUnitQuaternion.avqCurve`,
  `AugmentedUnitQuaternion.range_mvfderiv_toAQ_one`,
  `AugmentedUnitQuaternion.tangentSpaceOneEquivAVQ`.
* **Source correspondence** (`arXiv:2301.03174v1`):
  Section 3 (Theorem 3.6) and Section 4 (`T_e(𝔸𝕌) = 𝔸𝕍`, Eq. (17)).
-/

public section

namespace Papers.arxiv_2301_03174

open scoped ContDiff Manifold Quaternion RealInnerProductSpace

/-- Continuous `ℝ`-linear equivalence `ℍ[ℝ] ≃L[ℝ] EuclideanSpace ℝ (Fin 4)` induced by the
component isometric equivalence `Quaternion.linearIsometryEquivTuple`. -/
noncomputable def quatEuclideanEquiv : ℍ[ℝ] ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv

/-- Explicit definition of `quatEuclideanEquiv`. -/
theorem quatEuclideanEquiv_def :
    quatEuclideanEquiv = Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv := by rfl

/-- Evaluation of `quatEuclideanEquiv` via `Quaternion.linearIsometryEquivTuple`. -/
theorem quatEuclideanEquiv_apply (q : ℍ[ℝ]) :
    quatEuclideanEquiv q = Quaternion.linearIsometryEquivTuple q := by rfl

/-- Evaluation of `quatEuclideanEquiv.symm` via `Quaternion.linearIsometryEquivTuple.symm`. -/
theorem quatEuclideanEquiv_symm_apply (u : EuclideanSpace ℝ (Fin 4)) :
    quatEuclideanEquiv.symm u = Quaternion.linearIsometryEquivTuple.symm u := by rfl

/-- `quatEuclideanEquiv` preserves Euclidean norms. -/
@[simp, grind =] theorem norm_quatEuclideanEquiv (q : ℍ[ℝ]) : ‖quatEuclideanEquiv q‖ = ‖q‖ :=
  Quaternion.linearIsometryEquivTuple.norm_map q

/-- The squared Euclidean norm of `quatEuclideanEquiv q` equals `Quaternion.normSq q`. -/
theorem norm_quatEuclideanEquiv_sq (q : ℍ[ℝ]) :
    ‖quatEuclideanEquiv q‖ ^ 2 = Quaternion.normSq q := by
  rw [norm_quatEuclideanEquiv, sq, ← Quaternion.normSq_eq_norm_mul_self]

/-- `quatEuclideanEquiv` preserves real inner products. -/
@[simp, grind =] theorem inner_quatEuclideanEquiv (p q : ℍ[ℝ]) :
    ⟪quatEuclideanEquiv p, quatEuclideanEquiv q⟫ = ⟪p, q⟫ :=
  Quaternion.linearIsometryEquivTuple.inner_map_map p q

/-- `quatEuclideanEquiv q` lies on the unit 3-sphere in `ℝ⁴` iff `Quaternion.normSq q = 1`. -/
theorem quatEuclideanEquiv_mem_sphere_iff (q : ℍ[ℝ]) :
    quatEuclideanEquiv q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      Quaternion.normSq q = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_quatEuclideanEquiv_sq]

/-- Any point `u` on the unit 3-sphere in `ℝ⁴` pulls back to a unit quaternion. -/
@[simp, grind =] theorem normSq_quatEuclideanEquiv_symm_of_mem_sphere
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Quaternion.normSq (quatEuclideanEquiv.symm u.val) = 1 := by
  rw [← quatEuclideanEquiv_mem_sphere_iff, quatEuclideanEquiv.apply_symm_apply]
  exact u.prop

/-- Homeomorphism between the subtype of unit quaternions `{ q : ℍ[ℝ] // Quaternion.normSq q = 1 }`
and the unit 3-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`. -/
noncomputable def unitQuatSphereHomeomorph :
    { q : ℍ[ℝ] // Quaternion.normSq q = 1 } ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun q := ⟨quatEuclideanEquiv q.val, (quatEuclideanEquiv_mem_sphere_iff q.val).mpr q.prop⟩
  invFun u := ⟨quatEuclideanEquiv.symm u.val, normSq_quatEuclideanEquiv_symm_of_mem_sphere u⟩
  left_inv q := Subtype.ext (quatEuclideanEquiv.symm_apply_apply q.val)
  right_inv u := Subtype.ext (quatEuclideanEquiv.apply_symm_apply u.val)
  continuous_toFun :=
    Continuous.subtype_mk (quatEuclideanEquiv.continuous.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (quatEuclideanEquiv.symm.continuous.comp continuous_subtype_val) _

/-- Underlying ambient vector of `unitQuatSphereHomeomorph q`. -/
@[simp, grind =] theorem coe_unitQuatSphereHomeomorph
    (q : { q : ℍ[ℝ] // Quaternion.normSq q = 1 }) :
    (unitQuatSphereHomeomorph q : EuclideanSpace ℝ (Fin 4)) = quatEuclideanEquiv q.val := by rfl

private noncomputable def aqCleFinSeven : AugmentedQuaternion ≃L[ℝ] (Fin 7 → ℝ) :=
  have : FiniteDimensional ℝ AugmentedQuaternion :=
    FiniteDimensional.of_finrank_pos (by rw [AugmentedQuaternion.finrank_eq_seven]; norm_num)
  AugmentedQuaternion.linearEquivFinSeven.toContinuousLinearEquiv

private noncomputable def aqQuatCLM : AugmentedQuaternion →L[ℝ] ℍ[ℝ] :=
  LinearMap.mkContinuous ⟨⟨AugmentedQuaternion.quat, AugmentedQuaternion.add_quat⟩,
    AugmentedQuaternion.smul_quat⟩ 1 fun x ↦ by
      change ‖x.quat‖ ≤ 1 * ‖x‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg x.quat) (norm_nonneg x),
        AugmentedQuaternion.norm_sq_eq, sq, ← Quaternion.normSq_eq_norm_mul_self]
      linarith [sq_nonneg ‖x.trans‖]

private noncomputable def aqTransCLM : AugmentedQuaternion →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous ⟨⟨AugmentedQuaternion.trans, AugmentedQuaternion.add_trans⟩,
    AugmentedQuaternion.smul_trans⟩ 1 fun x ↦ by
      change ‖x.trans‖ ≤ 1 * ‖x‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg x.trans) (norm_nonneg x),
        AugmentedQuaternion.norm_sq_eq]
      linarith [(Quaternion.normSq_nonneg : 0 ≤ Quaternion.normSq x.quat)]

private noncomputable def aqMakeCLM :
    ℍ[ℝ] × EuclideanSpace ℝ (Fin 3) →L[ℝ] AugmentedQuaternion :=
  LinearMap.mkContinuous ⟨⟨fun p ↦ ⟨p.1, p.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 2 fun p ↦ by
    change ‖(⟨p.1, p.2⟩ : AugmentedQuaternion)‖ ≤ 2 * ‖p‖
    have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg p)),
      AugmentedQuaternion.norm_sq_eq, Quaternion.normSq_eq_norm_mul_self, ← sq]
    dsimp only; nlinarith [norm_nonneg p.1, norm_nonneg p.2]

private noncomputable def aqEuclidProdCLE :
    AugmentedQuaternion ≃L[ℝ] EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.equivOfInverse
    ((quatEuclideanEquiv.toContinuousLinearMap.comp aqQuatCLM).prod aqTransCLM)
    (aqMakeCLM.comp (quatEuclideanEquiv.symm.toContinuousLinearMap.prodMap
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))))
    (fun x ↦ by ext1; exacts [quatEuclideanEquiv.symm_apply_apply x.quat, rfl])
    (fun p ↦ by ext1; exacts [quatEuclideanEquiv.apply_symm_apply p.1, rfl])

@[simp] private theorem aqEuclidProdCLE_apply (x : AugmentedQuaternion) :
    aqEuclidProdCLE x = (quatEuclideanEquiv x.quat, x.trans) := rfl

@[simp] private theorem aqEuclidProdCLE_symm_apply
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3)) :
    aqEuclidProdCLE.symm p = ⟨quatEuclideanEquiv.symm p.1, p.2⟩ := rfl

namespace AugmentedUnitQuaternion

/-- Subspace topology on `AugmentedUnitQuaternion` induced by `toAQ : 𝔸𝕌 → 𝔸`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace AugmentedUnitQuaternion :=
  TopologicalSpace.induced toAQ inferInstance

/-- The coercion `toAQ : AugmentedUnitQuaternion → AugmentedQuaternion` is topologically
inducing. -/
theorem isInducing_toAQ : Topology.IsInducing toAQ := ⟨rfl⟩

/-- Continuity of the coercion `toAQ : AugmentedUnitQuaternion → AugmentedQuaternion`. -/
@[fun_prop] theorem continuous_toAQ : Continuous toAQ := isInducing_toAQ.continuous

/-- The coercion `toAQ : AugmentedUnitQuaternion → AugmentedQuaternion` is a topological
embedding. -/
theorem isEmbedding_toAQ : Topology.IsEmbedding toAQ := ⟨isInducing_toAQ, toAQ_injective⟩

/-- Hausdorff (`T2Space`) topology on `AugmentedUnitQuaternion`. -/
instance instT2Space : T2Space AugmentedUnitQuaternion := isEmbedding_toAQ.t2Space

/-- Exact range `{ x : AugmentedQuaternion | Quaternion.normSq x.quat = 1 }` of `toAQ`. -/
theorem range_toAQ :
    Set.range toAQ = { x : AugmentedQuaternion | Quaternion.normSq x.quat = 1 } := by
  ext x; refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.normSq_eq, fun hx ↦ ⟨⟨x.quat, x.trans, hx⟩, rfl⟩⟩

/-- The image of `AugmentedUnitQuaternion` in `AugmentedQuaternion` is closed. -/
theorem isClosed_range_toAQ : IsClosed (Set.range toAQ) := by
  rw [range_toAQ]
  exact isClosed_singleton.preimage (Quaternion.continuous_normSq.comp aqQuatCLM.continuous)

/-- The coercion `toAQ : AugmentedUnitQuaternion → AugmentedQuaternion` is a closed embedding. -/
theorem isClosedEmbedding_toAQ : Topology.IsClosedEmbedding toAQ :=
  ⟨isEmbedding_toAQ, isClosed_range_toAQ⟩

/-- Explicit homeomorphism `𝔸𝕌 ≃ₜ S³ × ℝ³` identifying `x = [p, t]` with
`(quatEuclideanEquiv p, t) ∈ Metric.sphere 0 1 × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def sphereProdHomeomorph :
    AugmentedUnitQuaternion ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3) where
  toFun x :=
    (⟨quatEuclideanEquiv x.quat, (quatEuclideanEquiv_mem_sphere_iff x.quat).mpr x.normSq_eq⟩,
      x.trans)
  invFun p :=
    ⟨quatEuclideanEquiv.symm p.1.val, p.2, normSq_quatEuclideanEquiv_symm_of_mem_sphere p.1⟩
  left_inv x := by ext1; exacts [quatEuclideanEquiv.symm_apply_apply x.quat, rfl]
  right_inv p := by ext1; exacts [Subtype.ext (quatEuclideanEquiv.apply_symm_apply p.1.val), rfl]
  continuous_toFun :=
    (Continuous.subtype_mk
      (quatEuclideanEquiv.continuous.comp (aqQuatCLM.continuous.comp continuous_toAQ)) _).prodMk
      (aqTransCLM.continuous.comp continuous_toAQ)
  continuous_invFun := by
    rw [isInducing_toAQ.continuous_iff]
    exact aqEuclidProdCLE.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- Ambient `ℝ⁴` value of the `S³` component of `sphereProdHomeomorph x`. -/
@[simp, grind =] theorem coe_fst_sphereProdHomeomorph (x : AugmentedUnitQuaternion) :
    ((sphereProdHomeomorph x).1 : EuclideanSpace ℝ (Fin 4)) = quatEuclideanEquiv x.quat := by rfl

/-- Translation `ℝ³` component of `sphereProdHomeomorph x`. -/
@[simp, grind =] theorem snd_sphereProdHomeomorph (x : AugmentedUnitQuaternion) :
    (sphereProdHomeomorph x).2 = x.trans := by rfl

/-- Quaternion component of `sphereProdHomeomorph.symm p`. -/
@[simp, grind =] theorem quat_sphereProdHomeomorph_symm
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3)) :
    (sphereProdHomeomorph.symm p).quat = quatEuclideanEquiv.symm p.1.val := by rfl

/-- Translation component of `sphereProdHomeomorph.symm p`. -/
@[simp, grind =] theorem trans_sphereProdHomeomorph_symm
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3)) :
    (sphereProdHomeomorph.symm p).trans = p.2 := by rfl

/-- Six-dimensional topological model space `ℝ³ × ℝ³` of `AugmentedUnitQuaternion`. -/
abbrev ModelSpace : Type := ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))

/-- Six-dimensional normed model vector space `ℝ³ × ℝ³` of `AugmentedUnitQuaternion`. -/
abbrev ModelVectorSpace : Type := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)

/-- Six-dimensional boundaryless model with corners `(𝓡 3).prod (𝓡 3)` on `ModelSpace`. -/
noncomputable abbrev modelAUQ : ModelWithCorners ℝ ModelVectorSpace ModelSpace := (𝓡 3).prod (𝓡 3)

/-- The normed model vector space of `AugmentedUnitQuaternion` has real dimension `6`. -/
theorem finrank_modelVectorSpace : Module.finrank ℝ ModelVectorSpace = 6 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]

/-- Smooth 6-dimensional charted-space structure on `AugmentedUnitQuaternion` pulled back from
`S³ × ℝ³` via `sphereProdHomeomorph`. -/
noncomputable instance instChartedSpace : ChartedSpace ModelSpace AugmentedUnitQuaternion :=
  sphereProdHomeomorph.pullbackChartedSpace

/-- Every tangent space of `AugmentedUnitQuaternion` has real vector-space dimension `6`. -/
theorem finrank_tangentSpace (x : AugmentedUnitQuaternion) :
    Module.finrank ℝ (TangentSpace modelAUQ x) = 6 :=
  (tangentSpaceCastModel modelAUQ x).toLinearEquiv.finrank_eq.trans finrank_modelVectorSpace

/-- Real-analytic (`C^ω`) 6-dimensional manifold structure on `AugmentedUnitQuaternion`. -/
instance instIsManifoldOmega : IsManifold modelAUQ ω AugmentedUnitQuaternion :=
  sphereProdHomeomorph.pullback_isManifold modelAUQ ω

/-- Smooth (`C^∞`) 6-dimensional manifold structure on `AugmentedUnitQuaternion`. -/
theorem isManifold_infty : IsManifold modelAUQ ∞ AugmentedUnitQuaternion := inferInstance

/-- Upgrade of `sphereProdHomeomorph` to a `C^n` diffeomorphism `𝔸𝕌 ≃ₘ^n S³ × ℝ³` for any
regularity `n : ℕ∞ω` (including `n = ω` and `n = ∞`). -/
noncomputable def sphereProdDiffeomorph (n : ℕ∞ω) :
    AugmentedUnitQuaternion ≃ₘ^n⟮modelAUQ, modelAUQ⟯
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3)) :=
  sphereProdHomeomorph.pullbackDiffeomorph modelAUQ n

/-- Underlying function of `sphereProdDiffeomorph n` is `sphereProdHomeomorph`. -/
@[simp, grind =] theorem coe_sphereProdDiffeomorph (n : ℕ∞ω) :
    ⇑(sphereProdDiffeomorph n) = sphereProdHomeomorph :=
  sphereProdHomeomorph.coe_pullbackDiffeomorph modelAUQ n

/-- Underlying inverse of `sphereProdDiffeomorph n` is `sphereProdHomeomorph.symm`. -/
@[simp, grind =] theorem coe_sphereProdDiffeomorph_symm (n : ℕ∞ω) :
    ⇑(sphereProdDiffeomorph n).symm = sphereProdHomeomorph.symm :=
  sphereProdHomeomorph.coe_pullbackDiffeomorph_symm modelAUQ n

/-- Underlying homeomorphism of `sphereProdDiffeomorph n` is `sphereProdHomeomorph`. -/
@[simp] theorem sphereProdDiffeomorph_toHomeomorph (n : ℕ∞ω) :
    (sphereProdDiffeomorph n).toHomeomorph = sphereProdHomeomorph :=
  sphereProdHomeomorph.pullbackDiffeomorph_toHomeomorph modelAUQ n

private theorem fact_finrank_euclid_four :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The ambient inclusion `toAQ : AugmentedUnitQuaternion → AugmentedQuaternion` is `C^m` for
every regularity `m : ℕ∞ω`. -/
theorem contMDiff_toAQ_of_any (m : ℕ∞ω) : ContMDiff modelAUQ 𝓘(ℝ, AugmentedQuaternion) m toAQ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := fact_finrank_euclid_four
  have hΦ : ContMDiff modelAUQ modelAUQ m (sphereProdDiffeomorph m) :=
    (sphereProdDiffeomorph m).contMDiff
  have h12 := ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
    (m := m)).comp hΦ.fst).prodMk_space hΦ.snd
  have heq : toAQ = fun x ↦ aqEuclidProdCLE.symm
      (((sphereProdDiffeomorph m x).1 : EuclideanSpace ℝ (Fin 4)),
        (sphereProdDiffeomorph m x).2) := by
    funext x; ext1 <;> simp [coe_sphereProdDiffeomorph]
  rw [heq]; exact aqEuclidProdCLE.symm.contDiff.contMDiff.comp h12

/-- Real-analyticity (`C^ω`) of the ambient inclusion `toAQ : 𝔸𝕌 → 𝔸`. -/
theorem contMDiff_toAQ : ContMDiff modelAUQ 𝓘(ℝ, AugmentedQuaternion) ω toAQ :=
  contMDiff_toAQ_of_any ω

/-- Smoothness (`C^∞`) of the ambient inclusion `toAQ : 𝔸𝕌 → 𝔸`. -/
theorem contMDiff_infty_toAQ : ContMDiff modelAUQ 𝓘(ℝ, AugmentedQuaternion) ∞ toAQ :=
  contMDiff_toAQ_of_any ∞

/-- Any `C^m` manifold map `f : M → AugmentedQuaternion` whose quaternion component has unit
reduced norm lifts to a `C^m` map `M → AugmentedUnitQuaternion`. -/
theorem contMDiff_mk_auq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ∞ω} [IsManifold I m M]
    {f : M → AugmentedQuaternion} (hf : ContMDiff I 𝓘(ℝ, AugmentedQuaternion) m f)
    (hnorm : ∀ z, Quaternion.normSq (f z).quat = 1) :
    ContMDiff I modelAUQ m
      (fun z ↦ (⟨(f z).quat, (f z).trans, hnorm z⟩ : AugmentedUnitQuaternion)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := fact_finrank_euclid_four
  have hq : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) m (fun z ↦ quatEuclideanEquiv (f z).quat) :=
    ((quatEuclideanEquiv.toContinuousLinearMap.comp aqQuatCLM).contDiff.contMDiff).comp hf
  have hsph := hq.codRestrict_sphere (n := 3)
    (fun z ↦ (quatEuclideanEquiv_mem_sphere_iff _).mpr (hnorm z))
  have ht : ContMDiff I (𝓡 3) m (fun z ↦ (f z).trans) := (aqTransCLM.contDiff.contMDiff).comp hf
  have hlift := (sphereProdDiffeomorph m).symm.contMDiff.comp (hsph.prodMk ht)
  have heq : (fun z ↦ (⟨(f z).quat, (f z).trans, hnorm z⟩ : AugmentedUnitQuaternion)) =
      (sphereProdDiffeomorph m).symm ∘
        fun z ↦ (Set.codRestrict (fun z ↦ quatEuclideanEquiv (f z).quat)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (fun z ↦ (quatEuclideanEquiv_mem_sphere_iff _).mpr (hnorm z)) z, (f z).trans) := by
    funext z; ext1 <;> simp [coe_sphereProdDiffeomorph_symm]
  rw [heq]; exact hlift

/-- Real-analyticity (`C^ω`) of group multiplication `(x, y) ↦ x * y` on
`AugmentedUnitQuaternion`. -/
theorem contMDiff_mul_auq :
    ContMDiff (modelAUQ.prod modelAUQ) modelAUQ ω
      (fun p : AugmentedUnitQuaternion × AugmentedUnitQuaternion ↦ p.1 * p.2) := by
  have hp : ContMDiff (modelAUQ.prod modelAUQ)
      𝓘(ℝ, AugmentedQuaternion × AugmentedQuaternion) ω
      (fun p : AugmentedUnitQuaternion × AugmentedUnitQuaternion ↦ (toAQ p.1, toAQ p.2)) :=
    (contMDiff_toAQ.comp contMDiff_fst).prodMk_space (contMDiff_toAQ.comp contMDiff_snd)
  have hmul : ContMDiff (modelAUQ.prod modelAUQ) 𝓘(ℝ, AugmentedQuaternion) ω
      (fun p : AugmentedUnitQuaternion × AugmentedUnitQuaternion ↦ toAQ p.1 * toAQ p.2) :=
    AugmentedQuaternion.contDiff_omega_mul.contMDiff.comp hp
  exact contMDiff_mk_auq hmul fun p ↦ by
    rw [AugmentedQuaternion.mul_quat, Quaternion.normSq.map_mul, toAQ_quat, toAQ_quat,
      p.1.normSq_eq, p.2.normSq_eq, mul_one]

/-- Smoothness (`C^∞`) of group multiplication `(x, y) ↦ x * y` on `AugmentedUnitQuaternion`. -/
theorem contMDiff_infty_mul_auq :
    ContMDiff (modelAUQ.prod modelAUQ) modelAUQ ∞
      (fun p : AugmentedUnitQuaternion × AugmentedUnitQuaternion ↦ p.1 * p.2) :=
  contMDiff_mul_auq.of_le le_top

/-- Real-analyticity (`C^ω`) of group inversion `x ↦ x⁻¹` on `AugmentedUnitQuaternion`. -/
theorem contMDiff_inv_auq :
    ContMDiff modelAUQ modelAUQ ω (fun x : AugmentedUnitQuaternion ↦ x⁻¹) := by
  have hinv := AugmentedQuaternion.contDiff_omega_conjInv.contMDiff.comp contMDiff_toAQ
  have hnorm : ∀ x : AugmentedUnitQuaternion, Quaternion.normSq (toAQ x).conjInv.quat = 1 :=
    fun x ↦ by rw [AugmentedQuaternion.conjInv_quat, Quaternion.normSq_star, toAQ_quat, x.normSq_eq]
  have hres := contMDiff_mk_auq hinv hnorm
  have heq : (fun x : AugmentedUnitQuaternion ↦ x⁻¹) =
      fun x ↦ ⟨(toAQ x).conjInv.quat, (toAQ x).conjInv.trans, hnorm x⟩ := by
    funext x; ext1 <;> simp
  rw [heq]; exact hres

/-- Smoothness (`C^∞`) of group inversion `x ↦ x⁻¹` on `AugmentedUnitQuaternion`. -/
theorem contMDiff_infty_inv_auq :
    ContMDiff modelAUQ modelAUQ ∞ (fun x : AugmentedUnitQuaternion ↦ x⁻¹) :=
  contMDiff_inv_auq.of_le le_top

/-- Real-analytic multiplication typeclass on `AugmentedUnitQuaternion`. -/
instance instContMDiffMulOmega : ContMDiffMul modelAUQ ω AugmentedUnitQuaternion :=
  ⟨contMDiff_mul_auq⟩

/-- Real-analytic (`C^ω`) Lie group structure on `AugmentedUnitQuaternion`. -/
instance instLieGroupOmega : LieGroup modelAUQ ω AugmentedUnitQuaternion :=
  ⟨contMDiff_inv_auq⟩

/-- Smooth (`C^∞`) Lie group structure on `AugmentedUnitQuaternion` under augmented quaternion
multiplication. -/
theorem thm_auq_lieGroup : LieGroup modelAUQ ∞ AugmentedUnitQuaternion := inferInstance

/-- Topological group structure on `AugmentedUnitQuaternion` induced by its Lie group
structure. -/
theorem isTopologicalGroup : IsTopologicalGroup AugmentedUnitQuaternion :=
  topologicalGroup_of_lieGroup modelAUQ ω

/-- Real-analyticity (`C^ω`) of the division map `F(x, y) = x * y⁻¹` on
`AugmentedUnitQuaternion × AugmentedUnitQuaternion`. -/
theorem contMDiff_div_auq :
    ContMDiff (modelAUQ.prod modelAUQ) modelAUQ ω
      (fun p : AugmentedUnitQuaternion × AugmentedUnitQuaternion ↦ p.1 * p.2⁻¹) :=
  contMDiff_fst.mul contMDiff_snd.inv

/-- Smoothness (`C^∞`) of the division map `F(x, y) = x * y⁻¹` on
`AugmentedUnitQuaternion × AugmentedUnitQuaternion`. -/
theorem contMDiff_infty_div_auq :
    ContMDiff (modelAUQ.prod modelAUQ) modelAUQ ∞
      (fun p : AugmentedUnitQuaternion × AugmentedUnitQuaternion ↦ p.1 * p.2⁻¹) :=
  contMDiff_div_auq.of_le le_top

/-- Along any curve `γ : ℝ → AugmentedUnitQuaternion`, an ambient velocity `v` of `toAQ ∘ γ` at
`τ₀` satisfies `⟪(γ τ₀).quat, v.quat⟫ = 0`. -/
theorem inner_quat_hasDerivAt_toAQ_eq_zero {γ : ℝ → AugmentedUnitQuaternion}
    {v : AugmentedQuaternion} {τ₀ : ℝ} (hγ : HasDerivAt (toAQ ∘ γ) v τ₀) :
    ⟪(γ τ₀).quat, v.quat⟫ = 0 := by
  have hq : HasDerivAt (fun τ ↦ (γ τ).quat) v.quat τ₀ :=
    aqQuatCLM.hasFDerivAt.comp_hasDerivAt τ₀ hγ
  have hinner := HasDerivAt.inner ℝ hq hq
  have hconst : (fun τ ↦ ⟪(γ τ).quat, (γ τ).quat⟫) = fun _ ↦ (1 : ℝ) := by
    ext τ; rw [Quaternion.inner_self, (γ τ).normSq_eq]
  rw [hconst] at hinner
  have h0 := hinner.unique (hasDerivAt_const τ₀ (1 : ℝ))
  rw [real_inner_comm (γ τ₀).quat v.quat] at h0; linarith

/-- Any differentiable curve `γ : ℝ → AugmentedUnitQuaternion` with `γ 0 = 1` and ambient
derivative `HasDerivAt (toAQ ∘ γ) v 0` has velocity `v ∈ AugmentedVectorQuaternion`
(`v.quat.re = 0`). -/
theorem hasDerivAt_toAQ_mem_avq {γ : ℝ → AugmentedUnitQuaternion} {v : AugmentedQuaternion}
    (hγ0 : γ 0 = 1) (hγ : HasDerivAt (toAQ ∘ γ) v 0) :
    v ∈ AugmentedVectorQuaternion := by
  have h := inner_quat_hasDerivAt_toAQ_eq_zero hγ
  simp only [hγ0, one_quat, Quaternion.inner_def, one_mul, QuaternionAlgebra.re_star,
    zero_mul, add_zero] at h
  exact h

/-- Kinematic velocity decomposition at the identity: if `γ 0 = 1` and
`HasDerivAt (toAQ ∘ γ) v 0`, then `v = [(1 / 2) • ofVec w, v.trans]` with angular velocity
`w = (2 : ℝ) • v.quat.vecPart`. -/
theorem hasDerivAt_toAQ_eq_half_ofVec {γ : ℝ → AugmentedUnitQuaternion}
    {v : AugmentedQuaternion} (hγ0 : γ 0 = 1) (hγ : HasDerivAt (toAQ ∘ γ) v 0) :
    v = ⟨(1 / 2 : ℝ) • Quaternion.ofVec ((2 : ℝ) • v.quat.vecPart), v.trans⟩ := by
  have hre : v.quat.re = 0 := hasDerivAt_toAQ_mem_avq hγ0 hγ
  ext1
  · rw [Quaternion.ofVec_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      Quaternion.ofVec_def, ← hre, Quaternion.mkVec_re_vecPart]
  · rfl

/-- Unit-norm identity for the normalized axis-angle curve `axisAngleQuat (‖w‖⁻¹ • w) (φ ‖w‖ / 2)`
for arbitrary (possibly zero) angular velocity `w ∈ ℝ³`. -/
theorem normSq_axisAngleQuat_normalize (w : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    Quaternion.normSq (Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (φ * (‖w‖ / 2))) = 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact Quaternion.normSq_axisAngleQuat
      (by rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg w),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]) _

/-- Smooth kinematic curve `τ ↦ [axisAngleQuat (‖w‖⁻¹ • w) (τ ‖w‖ / 2), τ • v_t]` in `𝔸𝕌` with
initial point `1`, angular velocity `w`, and translational velocity `v_t`. -/
noncomputable def kinematicCurve (w v_t : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    AugmentedUnitQuaternion :=
  ⟨Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2)), τ • v_t,
    normSq_axisAngleQuat_normalize w τ⟩

/-- Explicit formula for `kinematicCurve`. -/
theorem kinematicCurve_def (w v_t : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    kinematicCurve w v_t τ =
      ⟨Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2)), τ • v_t,
        normSq_axisAngleQuat_normalize w τ⟩ := by rfl

/-- Initial condition `kinematicCurve w v_t 0 = 1`. -/
@[simp, grind =] theorem kinematicCurve_zero (w v_t : EuclideanSpace ℝ (Fin 3)) :
    kinematicCurve w v_t 0 = 1 := by ext1 <;> simp [kinematicCurve_def]

/-- Smoothness (`ContMDiff 𝓘(ℝ, ℝ) modelAUQ ∞`) of `kinematicCurve w v_t`. -/
theorem contMDiff_kinematicCurve (w v_t : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff 𝓘(ℝ, ℝ) modelAUQ ∞ (kinematicCurve w v_t) := by
  have haq : ContDiff ℝ ∞
      (fun τ : ℝ ↦ (⟨Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2)), τ • v_t⟩ :
        AugmentedQuaternion)) := by
    rw [← aqCleFinSeven.comp_contDiff_iff, contDiff_pi]; intro i
    change ContDiff ℝ ∞ (fun τ : ℝ ↦ AugmentedQuaternion.linearEquivFinSeven
      ⟨Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2)), τ • v_t⟩ i)
    fin_cases i
    · change ContDiff ℝ ∞ (fun τ : ℝ ↦ (Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2))).re)
      simp_rw [Quaternion.re_axisAngleQuat]; fun_prop
    · change ContDiff ℝ ∞ (fun τ : ℝ ↦ (Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2))).imI)
      simp_rw [Quaternion.axisAngleQuat_def, Quaternion.imI_mkVec, PiLp.smul_apply, smul_eq_mul]
      fun_prop
    · change ContDiff ℝ ∞ (fun τ : ℝ ↦ (Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2))).imJ)
      simp_rw [Quaternion.axisAngleQuat_def, Quaternion.imJ_mkVec, PiLp.smul_apply, smul_eq_mul]
      fun_prop
    · change ContDiff ℝ ∞ (fun τ : ℝ ↦ (Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2))).imK)
      simp_rw [Quaternion.axisAngleQuat_def, Quaternion.imK_mkVec, PiLp.smul_apply, smul_eq_mul]
      fun_prop
    · change ContDiff ℝ ∞ (fun τ : ℝ ↦ τ * v_t 0); fun_prop
    · change ContDiff ℝ ∞ (fun τ : ℝ ↦ τ * v_t 1); fun_prop
    · change ContDiff ℝ ∞ (fun τ : ℝ ↦ τ * v_t 2); fun_prop
  exact contMDiff_mk_auq haq.contMDiff (normSq_axisAngleQuat_normalize w)

private theorem half_norm_mul_inv_norm_mul (w : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    Real.cos (0 * (‖w‖ / 2)) * (1 * (‖w‖ / 2)) * (‖w‖⁻¹ * w j) = (1 / 2 : ℝ) * w j := by
  rw [zero_mul, Real.cos_zero, one_mul, one_mul]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw; field_simp [hnw]

/-- The ambient velocity of `kinematicCurve w v_t` at `τ = 0` is `[(1 / 2) • ofVec w, v_t]`. -/
theorem hasDerivAt_toAQ_kinematicCurve (w v_t : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (toAQ ∘ kinematicCurve w v_t) ⟨(1 / 2 : ℝ) • Quaternion.ofVec w, v_t⟩ 0 := by
  let v₀ : AugmentedQuaternion := ⟨(1 / 2 : ℝ) • Quaternion.ofVec w, v_t⟩
  have harg : HasDerivAt (fun τ : ℝ ↦ τ * (‖w‖ / 2)) (1 * (‖w‖ / 2)) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul_const (‖w‖ / 2)
  have hpi : HasDerivAt (fun τ : ℝ ↦ aqCleFinSeven (toAQ (kinematicCurve w v_t τ)))
      (aqCleFinSeven v₀) 0 := by
    rw [hasDerivAt_pi]; intro i
    change HasDerivAt
      (fun τ : ℝ ↦ AugmentedQuaternion.linearEquivFinSeven (toAQ (kinematicCurve w v_t τ)) i)
      (AugmentedQuaternion.linearEquivFinSeven v₀ i) 0
    fin_cases i
    · simp_rw [kinematicCurve_def]
      change HasDerivAt (fun τ : ℝ ↦ (Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2))).re)
        ((1 / 2 : ℝ) * (Quaternion.ofVec w).re) 0
      simp_rw [Quaternion.re_axisAngleQuat]; rw [Quaternion.re_ofVec, mul_zero]
      have hc := harg.cos
      have hc0 : -Real.sin (0 * (‖w‖ / 2)) * (1 * (‖w‖ / 2)) = 0 := by simp
      rwa [hc0] at hc
    · simp_rw [kinematicCurve_def]
      change HasDerivAt (fun τ : ℝ ↦ (Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2))).imI)
        ((1 / 2 : ℝ) * (Quaternion.ofVec w).imI) 0
      simp_rw [Quaternion.axisAngleQuat_def, Quaternion.imI_mkVec]
      rw [Quaternion.ofVec_def, Quaternion.imI_mkVec]
      have hs := harg.sin.mul_const (‖w‖⁻¹ * w 0)
      rwa [half_norm_mul_inv_norm_mul w 0] at hs
    · simp_rw [kinematicCurve_def]
      change HasDerivAt (fun τ : ℝ ↦ (Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2))).imJ)
        ((1 / 2 : ℝ) * (Quaternion.ofVec w).imJ) 0
      simp_rw [Quaternion.axisAngleQuat_def, Quaternion.imJ_mkVec]
      rw [Quaternion.ofVec_def, Quaternion.imJ_mkVec]
      have hs := harg.sin.mul_const (‖w‖⁻¹ * w 1)
      rwa [half_norm_mul_inv_norm_mul w 1] at hs
    · simp_rw [kinematicCurve_def]
      change HasDerivAt (fun τ : ℝ ↦ (Quaternion.axisAngleQuat (‖w‖⁻¹ • w) (τ * (‖w‖ / 2))).imK)
        ((1 / 2 : ℝ) * (Quaternion.ofVec w).imK) 0
      simp_rw [Quaternion.axisAngleQuat_def, Quaternion.imK_mkVec]
      rw [Quaternion.ofVec_def, Quaternion.imK_mkVec]
      have hs := harg.sin.mul_const (‖w‖⁻¹ * w 2)
      rwa [half_norm_mul_inv_norm_mul w 2] at hs
    · change HasDerivAt (fun τ : ℝ ↦ τ * v_t 0) (v_t 0) 0
      have ht := (hasDerivAt_id (0 : ℝ)).mul_const (v_t 0); rwa [one_mul] at ht
    · change HasDerivAt (fun τ : ℝ ↦ τ * v_t 1) (v_t 1) 0
      have ht := (hasDerivAt_id (0 : ℝ)).mul_const (v_t 1); rwa [one_mul] at ht
    · change HasDerivAt (fun τ : ℝ ↦ τ * v_t 2) (v_t 2) 0
      have ht := (hasDerivAt_id (0 : ℝ)).mul_const (v_t 2); rwa [one_mul] at ht
  have hcomp : HasDerivAt
      ((fun y ↦ aqCleFinSeven.symm y) ∘ fun τ ↦ aqCleFinSeven (toAQ (kinematicCurve w v_t τ)))
      (aqCleFinSeven.symm (aqCleFinSeven v₀)) 0 :=
    aqCleFinSeven.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
  have h1 : aqCleFinSeven.symm (aqCleFinSeven v₀) = v₀ := aqCleFinSeven.symm_apply_apply v₀
  have h2 : ((fun y ↦ aqCleFinSeven.symm y) ∘
      fun τ ↦ aqCleFinSeven (toAQ (kinematicCurve w v_t τ))) = toAQ ∘ kinematicCurve w v_t :=
    funext fun τ ↦ aqCleFinSeven.symm_apply_apply _
  rwa [h1, h2] at hcomp

/-- Smooth curve in `𝔸𝕌` realizing an arbitrary augmented vector quaternion
`v ∈ AugmentedVectorQuaternion` as its ambient velocity at `τ = 0`. -/
noncomputable def avqCurve (v : AugmentedVectorQuaternion) : ℝ → AugmentedUnitQuaternion :=
  kinematicCurve ((2 : ℝ) • v.1.quat.vecPart) v.1.trans

/-- Explicit definition of `avqCurve`. -/
theorem avqCurve_def (v : AugmentedVectorQuaternion) :
    avqCurve v = kinematicCurve ((2 : ℝ) • v.1.quat.vecPart) v.1.trans := by rfl

/-- Initial condition `avqCurve v 0 = 1`. -/
@[simp, grind =] theorem avqCurve_zero (v : AugmentedVectorQuaternion) : avqCurve v 0 = 1 :=
  kinematicCurve_zero _ _

/-- Smoothness (`ContMDiff 𝓘(ℝ, ℝ) modelAUQ ∞`) of `avqCurve v`. -/
theorem contMDiff_avqCurve (v : AugmentedVectorQuaternion) :
    ContMDiff 𝓘(ℝ, ℝ) modelAUQ ∞ (avqCurve v) :=
  contMDiff_kinematicCurve _ _

/-- Every `v : AugmentedVectorQuaternion` is the velocity at `τ = 0` of the smooth curve
`avqCurve v` through `1 : AugmentedUnitQuaternion`. -/
theorem hasDerivAt_toAQ_avqCurve (v : AugmentedVectorQuaternion) :
    HasDerivAt (toAQ ∘ avqCurve v) (v : AugmentedQuaternion) 0 := by
  have h := hasDerivAt_toAQ_kinematicCurve ((2 : ℝ) • v.1.quat.vecPart) v.1.trans
  have hv : (⟨(1 / 2 : ℝ) • Quaternion.ofVec ((2 : ℝ) • v.1.quat.vecPart), v.1.trans⟩ :
      AugmentedQuaternion) = (v : AugmentedQuaternion) := by
    ext1
    · rw [Quaternion.ofVec_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
        Quaternion.ofVec_def, ← v.2, Quaternion.mkVec_re_vecPart]
    · rfl
  rwa [← avqCurve_def, hv] at h

/-- The vector-valued differential `mvfderiv modelAUQ toAQ 1` has range equal to
`AugmentedVectorQuaternion` (`𝔸𝕍`). -/
theorem range_mvfderiv_toAQ_one :
    LinearMap.range (mvfderiv modelAUQ toAQ (1 : AugmentedUnitQuaternion)).toLinearMap =
      AugmentedVectorQuaternion := by
  have hcast : ∀ (p : AugmentedUnitQuaternion), p = 1 → ∀ ξ : TangentSpace modelAUQ p,
      ∃ ξ' : TangentSpace modelAUQ 1, mvfderiv modelAUQ toAQ 1 ξ' = mvfderiv modelAUQ toAQ p ξ := by
    rintro _ rfl ξ; exact ⟨ξ, rfl⟩
  have hle : AugmentedVectorQuaternion ≤
      LinearMap.range (mvfderiv modelAUQ toAQ (1 : AugmentedUnitQuaternion)).toLinearMap := by
    intro y hy
    let v : AugmentedVectorQuaternion := ⟨y, hy⟩
    have hmdiff_γ : MDifferentiableAt 𝓘(ℝ, ℝ) modelAUQ (avqCurve v) 0 :=
      (contMDiff_avqCurve v 0).mdifferentiableAt (by simp)
    have hmdiff_toAQ : MDifferentiableAt modelAUQ 𝓘(ℝ, AugmentedQuaternion) toAQ 1 :=
      (contMDiff_toAQ 1).mdifferentiableAt (by simp)
    have hcomp := mvfderiv_comp_of_eq (I := modelAUQ) (I' := 𝓘(ℝ, ℝ)) (x := (0 : ℝ))
      hmdiff_toAQ hmdiff_γ (avqCurve_zero v)
    let u₀ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1
    rcases hcast (avqCurve v 0) (avqCurve_zero v) (mfderiv 𝓘(ℝ, ℝ) modelAUQ (avqCurve v) 0 u₀)
      with ⟨ξ', hξ'⟩
    refine ⟨ξ', ?_⟩
    have happ := congrArg (fun L ↦ L u₀) hcomp
    simp only [ContinuousLinearMap.comp_apply] at happ
    have hu₀ : (NormedSpace.fromTangentSpace (0 : ℝ)) u₀ = (1 : ℝ) :=
      (NormedSpace.fromTangentSpace (0 : ℝ)).apply_symm_apply 1
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hu₀, (hasDerivAt_toAQ_avqCurve v).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at happ
    exact hξ'.trans happ.symm
  have : FiniteDimensional ℝ (TangentSpace modelAUQ (1 : AugmentedUnitQuaternion)) :=
    (tangentSpaceCastModel modelAUQ
      (1 : AugmentedUnitQuaternion)).toLinearEquiv.symm.finiteDimensional
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rw [AugmentedVectorQuaternion.finrank_eq_six,
    ← finrank_tangentSpace (1 : AugmentedUnitQuaternion)]
  exact LinearMap.finrank_range_le _

/-- Injectivity of the differential `mvfderiv modelAUQ toAQ 1` at the identity. -/
theorem injective_mvfderiv_toAQ_one :
    Function.Injective (mvfderiv modelAUQ toAQ (1 : AugmentedUnitQuaternion)) := by
  have : FiniteDimensional ℝ (TangentSpace modelAUQ (1 : AugmentedUnitQuaternion)) :=
    (tangentSpaceCastModel modelAUQ
      (1 : AugmentedUnitQuaternion)).toLinearEquiv.symm.finiteDimensional
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot]
  have h := LinearMap.finrank_range_add_finrank_ker
    (mvfderiv modelAUQ toAQ (1 : AugmentedUnitQuaternion)).toLinearMap
  rw [range_mvfderiv_toAQ_one, AugmentedVectorQuaternion.finrank_eq_six,
    finrank_tangentSpace (1 : AugmentedUnitQuaternion)] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Injectivity of `mfderiv modelAUQ 𝓘(ℝ, AugmentedQuaternion) toAQ 1` at the identity. -/
theorem injective_mfderiv_toAQ_one :
    Function.Injective
      (mfderiv modelAUQ 𝓘(ℝ, AugmentedQuaternion) toAQ (1 : AugmentedUnitQuaternion)) := by
  intro ξ₁ ξ₂ h; apply injective_mvfderiv_toAQ_one; simp [mvfderiv, h]

/-- Explicit `ℝ`-linear isomorphism `T_e(𝔸𝕌) ≃ₗ[ℝ] 𝔸𝕍` induced by the differential of `toAQ` at
`1 : AugmentedUnitQuaternion`. -/
noncomputable def tangentSpaceOneEquivAVQ :
    TangentSpace modelAUQ (1 : AugmentedUnitQuaternion) ≃ₗ[ℝ] AugmentedVectorQuaternion :=
  (LinearEquiv.ofInjective
    (mvfderiv modelAUQ toAQ (1 : AugmentedUnitQuaternion)).toLinearMap
    injective_mvfderiv_toAQ_one).trans
    (LinearEquiv.ofEq _ _ range_mvfderiv_toAQ_one)

/-- Forward evaluation of `tangentSpaceOneEquivAVQ`: its ambient value in `AugmentedQuaternion`
is `mvfderiv modelAUQ toAQ 1 ξ`. -/
@[simp, grind =] theorem coe_tangentSpaceOneEquivAVQ_apply
    (ξ : TangentSpace modelAUQ (1 : AugmentedUnitQuaternion)) :
    ((tangentSpaceOneEquivAVQ ξ : AugmentedVectorQuaternion) : AugmentedQuaternion) =
      mvfderiv modelAUQ toAQ (1 : AugmentedUnitQuaternion) ξ := by rfl

/-- Inverse evaluation of `tangentSpaceOneEquivAVQ` under `mvfderiv modelAUQ toAQ 1`. -/
@[simp, grind =] theorem mvfderiv_toAQ_one_symm (v : AugmentedVectorQuaternion) :
    mvfderiv modelAUQ toAQ (1 : AugmentedUnitQuaternion) (tangentSpaceOneEquivAVQ.symm v) =
      (v : AugmentedQuaternion) := by
  rw [← coe_tangentSpaceOneEquivAVQ_apply, LinearEquiv.apply_symm_apply]

/-- Inverse evaluation of `tangentSpaceOneEquivAVQ` under `mfderiv`: `mfderiv` at `1` maps
`tangentSpaceOneEquivAVQ.symm v` to `(v : AugmentedQuaternion)` in the ambient tangent space. -/
theorem mfderiv_toAQ_one_symm (v : AugmentedVectorQuaternion) :
    NormedSpace.fromTangentSpace (toAQ (1 : AugmentedUnitQuaternion))
      (mfderiv modelAUQ 𝓘(ℝ, AugmentedQuaternion) toAQ 1 (tangentSpaceOneEquivAVQ.symm v)) =
      (v : AugmentedQuaternion) :=
  mvfderiv_toAQ_one_symm v

/-- Range of `mfderiv modelAUQ 𝓘(ℝ, AugmentedQuaternion) toAQ 1` identified in
`AugmentedQuaternion` via `NormedSpace.fromTangentSpace`. -/
theorem range_mfderiv_toAQ_one :
    Submodule.map
      (NormedSpace.fromTangentSpace (toAQ (1 : AugmentedUnitQuaternion))).toLinearMap
      (LinearMap.range (mfderiv modelAUQ 𝓘(ℝ, AugmentedQuaternion) toAQ 1).toLinearMap) =
      AugmentedVectorQuaternion := by
  rw [← LinearMap.range_comp]; exact range_mvfderiv_toAQ_one

end AugmentedUnitQuaternion

end Papers.arxiv_2301_03174
