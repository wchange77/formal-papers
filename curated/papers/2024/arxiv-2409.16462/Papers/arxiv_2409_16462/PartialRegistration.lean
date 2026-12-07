module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Bernal and Jim Lawrence, "Partial Elastic Shape Registration of 3D Surfaces using Dynamic
Programming", arXiv:2409.16462v1, https://arxiv.org/abs/2409.16462v1 (2023 NIST Technical Note
2274, DOI: 10.6028/NIST.TN.2274). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2409_16462.Examples
public import Papers.arxiv_2409_16462.RigidAlignment
public import Papers.arxiv_2409_16462.ShapeFunction

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Slice-Preserving Homeomorphisms, Discrete DP Energy, and Benchmark Registration

Formalization of Section 5 ("Computation of Homeomorphism for Partial Registration of Surfaces
using Dynamic Programming", lines 522–652) together with the zero-distance registration bridges to
the three Section 8 benchmark surface families (lines 922–1235) of Javier Bernal and Jim Lawrence,
*Partial Elastic Shape Registration of 3D Surfaces using Dynamic Programming*
(`arXiv:2409.16462v1`).

## Main declarations

- **Slice-preserving homeomorphism subgroup `Σ₁ ⊆ Σ₀(unitSquare)` (Section 5)**:
  - `Papers.arxiv_2409_16462.IsSlicePreservingHomeo`,
    `Papers.arxiv_2409_16462.isSlicePreservingHomeo_def`,
    `Papers.arxiv_2409_16462.isSlicePreservingHomeo_iff`,
    `Papers.arxiv_2409_16462.isSlicePreservingHomeo_id`,
    `Papers.arxiv_2409_16462.IsSlicePreservingHomeo.mem_sigma0`,
    `Papers.arxiv_2409_16462.IsSlicePreservingHomeo.comp`,
    `Papers.arxiv_2409_16462.IsSlicePreservingHomeo.exists_inv`,
    `Papers.arxiv_2409_16462.IsSlicePreservingHomeo.image_frontier`,
    `Papers.arxiv_2409_16462.isSlicePreservingHomeo_quadraticReparamWitness`.
- **Jacobian reduction and 1D slice diffeomorphisms `h_t` (Section 5)**:
  - `Papers.arxiv_2409_16462.IsSlicePreservingHomeo.fderivWithin_snd_one_zero`,
    `Papers.arxiv_2409_16462.IsSlicePreservingHomeo.fderivWithin_snd_zero_one`,
    `Papers.arxiv_2409_16462.IsSlicePreservingHomeo.jacobianDet_eq_fst`.
  - `Papers.arxiv_2409_16462.sliceMap`, `Papers.arxiv_2409_16462.sliceMap_def`,
    `Papers.arxiv_2409_16462.sliceMap_zero`, `Papers.arxiv_2409_16462.sliceMap_one`,
    `Papers.arxiv_2409_16462.hasDerivWithinAt_sliceMap`,
    `Papers.arxiv_2409_16462.derivWithin_sliceMap`,
    `Papers.arxiv_2409_16462.derivWithin_sliceMap_pos`,
    `Papers.arxiv_2409_16462.strictMonoOn_sliceMap`,
    `Papers.arxiv_2409_16462.bijOn_sliceMap`.
- **Partial elastic shape distances over `Σ₁` and continuous Fubini decoupling (Section 5)**:
  - `Papers.arxiv_2409_16462.partialElasticShapeDistNoRot`,
    `Papers.arxiv_2409_16462.partialElasticShapeDistNoRot_def`,
    `Papers.arxiv_2409_16462.partialElasticShapeDist`,
    `Papers.arxiv_2409_16462.partialElasticShapeDist_def`,
    `Papers.arxiv_2409_16462.elasticShapeDistNoRot_le_partialElasticShapeDistNoRot`,
    `Papers.arxiv_2409_16462.elasticShapeDist_le_partialElasticShapeDist`,
    `Papers.arxiv_2409_16462.setIntegral_norm_sq_reparamAct_sliceMap`.
- **Discrete Section 5 trapezoidal energy `E(h_j)`, `E`, and slicewise optimality decoupling**:
  - `Papers.arxiv_2409_16462.discreteSliceDeriv`,
    `Papers.arxiv_2409_16462.discreteSliceDeriv_def`,
    `Papers.arxiv_2409_16462.discreteSliceDeriv_interior`,
    `Papers.arxiv_2409_16462.discreteSliceDeriv_last_eq_zero`,
    `Papers.arxiv_2409_16462.discreteSlicePointErr`,
    `Papers.arxiv_2409_16462.discreteSlicePointErr_def`,
    `Papers.arxiv_2409_16462.discreteSliceReparamEnergy`,
    `Papers.arxiv_2409_16462.discreteSliceReparamEnergy_def`,
    `Papers.arxiv_2409_16462.discreteSliceReparamEnergy_eq_weightedSum`,
    `Papers.arxiv_2409_16462.discreteSliceReparamEnergy_eq_discreteSliceEnergy`,
    `Papers.arxiv_2409_16462.discreteTotalReparamEnergy`,
    `Papers.arxiv_2409_16462.discreteTotalReparamEnergy_def`,
    `Papers.arxiv_2409_16462.discreteTotalReparamEnergy_eq_weightedSum`,
    `Papers.arxiv_2409_16462.discreteTotalReparamEnergy_le_of_slice_le`,
    `Papers.arxiv_2409_16462.slice_isMinOn_iff_discreteTotalReparamEnergy_isMinOn`.
- **Exact zero-distance registration for Section 8 benchmark surface pairs**:
  - `Papers.arxiv_2409_16462.surfaceShapeFunction_smul_pos`,
    `Papers.arxiv_2409_16462.surfaceShapeFunction_sineSurfaceType1_eq_rotate`,
    `Papers.arxiv_2409_16462.elasticShapeDist_sineSurface`,
    `Papers.arxiv_2409_16462.partialElasticShapeDist_sineSurface`,
    `Papers.arxiv_2409_16462.elasticShapeDist_sineSurface_unitArea`,
    `Papers.arxiv_2409_16462.surfaceShapeFunction_helicoidSurfaceType1_eq_rotate`,
    `Papers.arxiv_2409_16462.elasticShapeDist_helicoidSurface`,
    `Papers.arxiv_2409_16462.partialElasticShapeDist_helicoidSurface`,
    `Papers.arxiv_2409_16462.elasticShapeDist_helicoidSurface_unitArea`,
    `Papers.arxiv_2409_16462.surfaceShapeFunction_cosSinSurfaceType1_eq_rotate`,
    `Papers.arxiv_2409_16462.elasticShapeDist_cosSinSurface`,
    `Papers.arxiv_2409_16462.partialElasticShapeDist_cosSinSurface`,
    `Papers.arxiv_2409_16462.elasticShapeDist_cosSinSurface_unitArea`.

## Source correspondence

Corresponds to Section 5 (`paper_shape_3d_surf.tex`, lines 522–652) and the exact zero-distance
claims of Section 8 (`paper_shape_3d_surf.tex`, lines 922–1235) of `arXiv:2409.16462v1`:
- Subgroup `Σ₁ ⊆ Σ₀([0, 1] × [0, 1])`, boundary invariance via Theorem 2, Jacobian determinant
  reduction `∂(u, v)/∂(r, t) = ∂u/∂r`, 1D slice diffeomorphisms `h_t(r) = u(r, t)`, partial
  elastic shape distances over `Σ₁`, and continuous slicewise Fubini decoupling (lines 531–610,
  622–624).
- Forward-difference derivative `h_j'(r_i)` with `h_j'(r_M) = h_j'(r_1)`, trapezoidal slice energy
  `E(h_j)` and total energy `E`, equivalence with the `Δr̃_i` / `Δt̃_j` weighted sums of Section 7,
  and exact equivalence between independent slicewise minimization of `E(h_j)` and minimization of
  `E` (lines 611–636, 807–816).
- Exact zero elastic shape distance and zero partial elastic shape distance between the type 2 and
  type 1 sine, helicoid, and cosine-sine benchmark surface pairs and their unit-area rescalings
  (lines 952–954, 1095–1096, 1219–1220).
-/

public section

open MeasureTheory Set Topology

namespace Papers.arxiv_2409_16462

/-! ### 1. The Subgroup `Σ₁ ⊆ Σ₀(unitSquare)` of Slice-Preserving Homeomorphisms -/

/-- Predicate `h ∈ Σ₁` on `unitSquare`: `h` is an orientation-preserving `C¹` homeomorphism of
`unitSquare` that preserves every horizontal `t`-slice (`(h p).2 = p.2` on `unitSquare`) and fixes
the left and right vertical boundaries `h (0, t) = (0, t)` and `h (1, t) = (1, t)` for all
`t ∈ [0, 1]`. -/
def IsSlicePreservingHomeo (h : ℝ × ℝ → ℝ × ℝ) : Prop :=
  IsOrientationPreservingC1Homeo unitSquare h ∧
    (∀ p ∈ unitSquare, (h p).2 = p.2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, h (0, t) = (0, t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, h (1, t) = (1, t))

/-- Definitional expansion of `IsSlicePreservingHomeo`. -/
lemma isSlicePreservingHomeo_def (h : ℝ × ℝ → ℝ × ℝ) :
    IsSlicePreservingHomeo h ↔
      IsOrientationPreservingC1Homeo unitSquare h ∧
        (∀ p ∈ unitSquare, (h p).2 = p.2) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, h (0, t) = (0, t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, h (1, t) = (1, t)) :=
  Iff.rfl

@[simp, grind =]
lemma isSlicePreservingHomeo_iff {h : ℝ × ℝ → ℝ × ℝ} :
    IsSlicePreservingHomeo h ↔
      IsOrientationPreservingC1Homeo unitSquare h ∧
        (∀ p ∈ unitSquare, (h p).2 = p.2) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, h (0, t) = (0, t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, h (1, t) = (1, t)) :=
  Iff.rfl

/-- Inclusion `Σ₁ ⊆ Σ₀(unitSquare)`. -/
theorem IsSlicePreservingHomeo.mem_sigma0 {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsSlicePreservingHomeo h) :
    IsOrientationPreservingC1Homeo unitSquare h :=
  hh.1

/-- The identity map belongs to `Σ₁`. -/
theorem isSlicePreservingHomeo_id : IsSlicePreservingHomeo id :=
  ⟨isOrientationPreservingC1Homeo_id uniqueDiffOn_unitSquare,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `Σ₁` is closed under composition. -/
theorem IsSlicePreservingHomeo.comp {h₁ h₂ : ℝ × ℝ → ℝ × ℝ}
    (hh₁ : IsSlicePreservingHomeo h₁) (hh₂ : IsSlicePreservingHomeo h₂) :
    IsSlicePreservingHomeo (h₁ ∘ h₂) := by
  obtain ⟨_, hbij₂, _, _⟩ := (isOrientationPreservingC1Homeo_iff _ _).mp hh₂.1
  refine ⟨hh₁.1.comp hh₂.1 uniqueDiffOn_unitSquare, ?_, ?_, ?_⟩
  · intro p hp
    change (h₁ (h₂ p)).2 = p.2
    rw [hh₁.2.1 (h₂ p) (hbij₂.mapsTo hp), hh₂.2.1 p hp]
  · intro t ht
    change h₁ (h₂ (0, t)) = (0, t)
    rw [hh₂.2.2.1 t ht, hh₁.2.2.1 t ht]
  · intro t ht
    change h₁ (h₂ (1, t)) = (1, t)
    rw [hh₂.2.2.2 t ht, hh₁.2.2.2 t ht]

/-- Every `h ∈ Σ₁` admits a two-sided inverse `hInv ∈ Σ₁` on `unitSquare`, so `Σ₁` forms a
subgroup of `Σ₀(unitSquare)`. -/
theorem IsSlicePreservingHomeo.exists_inv {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsSlicePreservingHomeo h) :
    ∃ hInv : ℝ × ℝ → ℝ × ℝ, LeftInvOn hInv h unitSquare ∧ RightInvOn hInv h unitSquare ∧
      IsSlicePreservingHomeo hInv := by
  obtain ⟨hInv, hL, hR, hhInv⟩ := hh.1.exists_inv uniqueDiffOn_unitSquare
  obtain ⟨_, hbijInv, _, _⟩ := (isOrientationPreservingC1Homeo_iff _ _).mp hhInv
  refine ⟨hInv, hL, hR, hhInv, ?_, ?_, ?_⟩
  · intro q hq
    have hp : hInv q ∈ unitSquare := hbijInv.mapsTo hq
    have h1 := hh.2.1 (hInv q) hp
    rw [hR hq] at h1
    exact h1.symm
  · intro t ht
    have h0t : ((0 : ℝ), t) ∈ unitSquare := mem_unitSquare.mpr ⟨left_mem_Icc.mpr zero_le_one, ht⟩
    have h := hL h0t
    rwa [hh.2.2.1 t ht] at h
  · intro t ht
    have h1t : ((1 : ℝ), t) ∈ unitSquare := mem_unitSquare.mpr ⟨right_mem_Icc.mpr zero_le_one, ht⟩
    have h := hL h1t
    rwa [hh.2.2.2 t ht] at h

/-- Every `h ∈ Σ₁` maps the topological frontier of `unitSquare` onto itself. -/
theorem IsSlicePreservingHomeo.image_frontier {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsSlicePreservingHomeo h) :
    h '' frontier unitSquare = frontier unitSquare := by
  obtain ⟨hc, hbij, _, _⟩ := (isOrientationPreservingC1Homeo_iff _ _).mp hh.1
  have hfr := image_frontier_eq_frontier_image_of_isCompact
    isCompact_unitSquare hc.continuousOn hbij.injOn
  rwa [hbij.image_eq] at hfr

/-- `quadraticReparamWitness` is a non-identity element of `Σ₁`, witnessing that the
slice-preserving subgroup contains nontrivial reparametrizations. -/
theorem isSlicePreservingHomeo_quadraticReparamWitness :
    IsSlicePreservingHomeo quadraticReparamWitness ∧ quadraticReparamWitness ≠ id :=
  ⟨⟨isOrientationPreservingC1Homeo_quadraticReparamWitness.1,
    fun p _ ↦ by rw [quadraticReparamWitness_def],
    fun t _ ↦ by rw [quadraticReparamWitness_def]; ext <;> norm_num,
    fun t _ ↦ by rw [quadraticReparamWitness_def]; ext <;> norm_num⟩,
    isOrientationPreservingC1Homeo_quadraticReparamWitness.2⟩

/-! ### 2. Jacobian Simplification and 1D Slice Diffeomorphisms `h_t` -/

private lemma fderivWithin_snd_comp_eq_snd {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsSlicePreservingHomeo h) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderivWithin ℝ h unitSquare p) =
      ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hdiff : DifferentiableWithinAt ℝ h unitSquare p := hh.1.differentiableOn p hp
  have hsnd_fderiv :
      fderivWithin ℝ (fun q : ℝ × ℝ ↦ (h q).2) unitSquare p =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderivWithin ℝ h unitSquare p) :=
    fderivWithin.snd (uniqueDiffOn_unitSquare p hp) hdiff
  have hcongr :
      fderivWithin ℝ (fun q : ℝ × ℝ ↦ (h q).2) unitSquare p =
        fderivWithin ℝ Prod.snd unitSquare p :=
    fderivWithin_congr (fun q hq ↦ hh.2.1 q hq) (hh.2.1 p hp)
  rw [← hsnd_fderiv, hcongr, fderivWithin_snd (uniqueDiffOn_unitSquare p hp)]

/-- For `h ∈ Σ₁` and `p ∈ unitSquare`, the `r`-partial of the second coordinate vanishes:
`(fderivWithin ℝ h unitSquare p (1, 0)).2 = 0`. -/
theorem IsSlicePreservingHomeo.fderivWithin_snd_one_zero {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsSlicePreservingHomeo h) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (fderivWithin ℝ h unitSquare p (1, 0)).2 = 0 := by
  have heq := DFunLike.congr_fun (fderivWithin_snd_comp_eq_snd hh hp) (1, 0)
  simpa using heq

/-- For `h ∈ Σ₁` and `p ∈ unitSquare`, the `t`-partial of the second coordinate equals `1`:
`(fderivWithin ℝ h unitSquare p (0, 1)).2 = 1`. -/
theorem IsSlicePreservingHomeo.fderivWithin_snd_zero_one {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsSlicePreservingHomeo h) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (fderivWithin ℝ h unitSquare p (0, 1)).2 = 1 := by
  have heq := DFunLike.congr_fun (fderivWithin_snd_comp_eq_snd hh hp) (0, 1)
  simpa using heq

/-- **Jacobian reduction for `Σ₁`**: for `h ∈ Σ₁` and `p ∈ unitSquare`, the Jacobian determinant
reduces to the `r`-partial derivative of the first coordinate,
`jacobianDet h unitSquare p = (fderivWithin ℝ h unitSquare p (1, 0)).1`. -/
theorem IsSlicePreservingHomeo.jacobianDet_eq_fst {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsSlicePreservingHomeo h) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    jacobianDet h unitSquare p = (fderivWithin ℝ h unitSquare p (1, 0)).1 := by
  rw [jacobianDet_eq_partials, hh.fderivWithin_snd_one_zero hp, hh.fderivWithin_snd_zero_one hp]
  ring

/-- The 1D slice map `r ↦ (h (r, t)).1` extracted from `h` at horizontal parameter `t`. -/
def sliceMap (h : ℝ × ℝ → ℝ × ℝ) (t r : ℝ) : ℝ :=
  (h (r, t)).1

/-- Definitional expansion of `sliceMap`. -/
lemma sliceMap_def (h : ℝ × ℝ → ℝ × ℝ) (t r : ℝ) :
    sliceMap h t r = (h (r, t)).1 := by
  rfl

/-- For `h ∈ Σ₁` and `t ∈ [0, 1]`, `sliceMap h t 0 = 0`. -/
theorem sliceMap_zero {h : ℝ × ℝ → ℝ × ℝ} (hh : IsSlicePreservingHomeo h)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sliceMap h t 0 = 0 := by
  rw [sliceMap_def, hh.2.2.1 t ht]

/-- For `h ∈ Σ₁` and `t ∈ [0, 1]`, `sliceMap h t 1 = 1`. -/
theorem sliceMap_one {h : ℝ × ℝ → ℝ × ℝ} (hh : IsSlicePreservingHomeo h)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sliceMap h t 1 = 1 := by
  rw [sliceMap_def, hh.2.2.2 t ht]

/-- For `h ∈ Σ₁`, `t ∈ [0, 1]`, and `r ∈ [0, 1]`, `sliceMap h t` has derivative within `[0, 1]`
at `r` equal to `jacobianDet h unitSquare (r, t)`. -/
theorem hasDerivWithinAt_sliceMap {h : ℝ × ℝ → ℝ × ℝ} (hh : IsSlicePreservingHomeo h)
    {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (sliceMap h t) (jacobianDet h unitSquare (r, t)) (Icc (0 : ℝ) 1) r := by
  have hp : (r, t) ∈ unitSquare := mem_unitSquare.mpr ⟨hr, ht⟩
  have hdiff : HasFDerivWithinAt h (fderivWithin ℝ h unitSquare (r, t)) unitSquare (r, t) :=
    (hh.1.differentiableOn (r, t) hp).hasFDerivWithinAt
  have hfst : HasFDerivWithinAt (fun p : ℝ × ℝ ↦ (h p).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderivWithin ℝ h unitSquare (r, t)))
      unitSquare (r, t) :=
    hdiff.fst
  have hemb : HasDerivWithinAt (fun s : ℝ ↦ (s, t)) (1, 0) (Icc (0 : ℝ) 1) r :=
    (hasDerivWithinAt_id r (Icc (0 : ℝ) 1)).prodMk (hasDerivWithinAt_const r (Icc (0 : ℝ) 1) t)
  have hmaps : MapsTo (fun s : ℝ ↦ (s, t)) (Icc (0 : ℝ) 1) unitSquare :=
    fun _ hs ↦ mem_unitSquare.mpr ⟨hs, ht⟩
  have hcomp := hfst.comp_hasDerivWithinAt r hemb hmaps
  rw [hh.jacobianDet_eq_fst hp]
  exact hcomp

/-- Formula for `derivWithin (sliceMap h t) (Icc 0 1) r` when `h ∈ Σ₁`. -/
theorem derivWithin_sliceMap {h : ℝ × ℝ → ℝ × ℝ} (hh : IsSlicePreservingHomeo h)
    {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin (sliceMap h t) (Icc (0 : ℝ) 1) r = jacobianDet h unitSquare (r, t) :=
  (hasDerivWithinAt_sliceMap hh ht hr).derivWithin (uniqueDiffOn_Icc_zero_one r hr)

/-- Strict positivity of the slice derivative `derivWithin (sliceMap h t) (Icc 0 1) r` for
`h ∈ Σ₁` and `r, t ∈ [0, 1]`. -/
theorem derivWithin_sliceMap_pos {h : ℝ × ℝ → ℝ × ℝ} (hh : IsSlicePreservingHomeo h)
    {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < derivWithin (sliceMap h t) (Icc (0 : ℝ) 1) r := by
  obtain ⟨_, _, hjac, _⟩ := (isOrientationPreservingC1Homeo_iff _ _).mp hh.1
  rw [derivWithin_sliceMap hh ht hr]
  exact hjac (r, t) (mem_unitSquare.mpr ⟨hr, ht⟩)

/-- Every slice map `sliceMap h t` of `h ∈ Σ₁` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_sliceMap {h : ℝ × ℝ → ℝ × ℝ} (hh : IsSlicePreservingHomeo h)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (sliceMap h t) (Icc (0 : ℝ) 1) := by
  obtain ⟨hc, _, hjac, _⟩ := (isOrientationPreservingC1Homeo_iff _ _).mp hh.1
  have hcont : ContinuousOn (sliceMap h t) (Icc (0 : ℝ) 1) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ (h p).1) unitSquare :=
      continuous_fst.comp_continuousOn hc.continuousOn
    exact hc1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr ↦ mem_unitSquare.mpr ⟨hr, ht⟩)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hcont
    (f' := fun r ↦ jacobianDet h unitSquare (r, t)) ?_ ?_
  · intro r hr
    have hrIcc : r ∈ Icc (0 : ℝ) 1 := interior_subset hr
    exact (hasDerivWithinAt_sliceMap hh ht hrIcc).mono interior_subset
  · intro r hr
    exact hjac (r, t) (mem_unitSquare.mpr ⟨interior_subset hr, ht⟩)

/-- For `h ∈ Σ₁` and `t ∈ [0, 1]`, `sliceMap h t` maps `[0, 1]` bijectively onto `[0, 1]`. -/
theorem bijOn_sliceMap {h : ℝ × ℝ → ℝ × ℝ} (hh : IsSlicePreservingHomeo h)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    BijOn (sliceMap h t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  obtain ⟨hc, _, _, _⟩ := (isOrientationPreservingC1Homeo_iff _ _).mp hh.1
  have hmono := strictMonoOn_sliceMap hh ht
  have hcont : ContinuousOn (sliceMap h t) (Icc (0 : ℝ) 1) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ (h p).1) unitSquare :=
      continuous_fst.comp_continuousOn hc.continuousOn
    exact hc1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr ↦ mem_unitSquare.mpr ⟨hr, ht⟩)
  have himg : sliceMap h t '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    rw [hcont.image_Icc_of_monotoneOn zero_le_one hmono.monotoneOn,
      sliceMap_zero hh ht, sliceMap_one hh ht]
  refine ⟨?_, hmono.injOn, ?_⟩
  · intro r hr
    rw [← himg]
    exact mem_image_of_mem _ hr
  · rw [SurjOn, himg]

/-! ### 3. Partial Elastic Shape Distance over `Σ₁` and Continuous Fubini Decoupling -/

/-- Partial elastic shape distance without rotations on `unitSquare`, defined as the infimum of
`shapeL2Dist unitSquare q₁ (reparamAct q₂ h unitSquare)` over `h ∈ Σ₁`. -/
noncomputable def partialElasticShapeDistNoRot
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf {d : ℝ | ∃ h : ℝ × ℝ → ℝ × ℝ, IsSlicePreservingHomeo h ∧
    d = shapeL2Dist unitSquare q₁ (reparamAct q₂ h unitSquare)}

/-- Definitional expansion of `partialElasticShapeDistNoRot`. -/
lemma partialElasticShapeDistNoRot_def (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    partialElasticShapeDistNoRot q₁ q₂ =
      sInf {d : ℝ | ∃ h : ℝ × ℝ → ℝ × ℝ, IsSlicePreservingHomeo h ∧
        d = shapeL2Dist unitSquare q₁ (reparamAct q₂ h unitSquare)} := by
  rfl

/-- Partial elastic shape distance over rotations `R ∈ SO(3)` and slice-preserving homeomorphisms
`h ∈ Σ₁` on `unitSquare`. -/
noncomputable def partialElasticShapeDist
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf {d : ℝ | ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∃ h : ℝ × ℝ → ℝ × ℝ, IsSlicePreservingHomeo h ∧
      d = shapeL2Dist unitSquare q₁ (fun p ↦ rotateVec R (reparamAct q₂ h unitSquare p))}

/-- Definitional expansion of `partialElasticShapeDist`. -/
lemma partialElasticShapeDist_def (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    partialElasticShapeDist q₁ q₂ =
      sInf {d : ℝ | ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ∃ h : ℝ × ℝ → ℝ × ℝ, IsSlicePreservingHomeo h ∧
          d = shapeL2Dist unitSquare q₁
            (fun p ↦ rotateVec R (reparamAct q₂ h unitSquare p))} := by
  rfl

/-- Nonnegativity of `partialElasticShapeDistNoRot`. -/
theorem partialElasticShapeDistNoRot_nonneg
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ partialElasticShapeDistNoRot q₁ q₂ := by
  refine le_csInf ⟨_, ⟨id, isSlicePreservingHomeo_id, rfl⟩⟩ ?_
  rintro d ⟨h, -, rfl⟩
  exact shapeL2Dist_nonneg _ _ _

/-- Nonnegativity of `partialElasticShapeDist`. -/
theorem partialElasticShapeDist_nonneg
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ partialElasticShapeDist q₁ q₂ := by
  refine le_csInf ⟨_, ⟨1, id, isSlicePreservingHomeo_id, rfl⟩⟩ ?_
  rintro d ⟨R, h, -, rfl⟩
  exact shapeL2Dist_nonneg _ _ _

/-- Upper bound on `partialElasticShapeDist` for any candidate `R ∈ SO(3)` and `h ∈ Σ₁`. -/
theorem partialElasticShapeDist_le
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsSlicePreservingHomeo h) :
    partialElasticShapeDist q₁ q₂ ≤
      shapeL2Dist unitSquare q₁ (fun p ↦ rotateVec R (reparamAct q₂ h unitSquare p)) := by
  refine csInf_le ⟨0, ?_⟩ ⟨R, h, hh, rfl⟩
  rintro d ⟨R', h', -, rfl⟩
  exact shapeL2Dist_nonneg _ _ _

/-- Optimizing over `Σ₁ ⊆ Σ₀(unitSquare)` without rotations yields an upper bound on the full
rotation-free elastic shape distance `elasticShapeDistNoRot`. -/
theorem elasticShapeDistNoRot_le_partialElasticShapeDistNoRot
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDistNoRot unitSquare q₁ q₂ ≤ partialElasticShapeDistNoRot q₁ q₂ := by
  refine le_csInf ⟨_, ⟨id, isSlicePreservingHomeo_id, rfl⟩⟩ ?_
  rintro d ⟨h, hh, rfl⟩
  exact elasticShapeDistNoRot_le q₁ q₂ hh.mem_sigma0

/-- **Upper-bound theorem for partial elastic shape registration**: optimizing over `R ∈ SO(3)` and
`h ∈ Σ₁` yields an upper bound on `elasticShapeDist unitSquare q₁ q₂` over `R ∈ SO(3)` and
`h ∈ Σ₀(unitSquare)`. -/
theorem elasticShapeDist_le_partialElasticShapeDist
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDist unitSquare q₁ q₂ ≤ partialElasticShapeDist q₁ q₂ := by
  refine le_csInf ⟨_, ⟨1, id, isSlicePreservingHomeo_id, rfl⟩⟩ ?_
  rintro d ⟨R, h, hh, rfl⟩
  exact elasticShapeDist_le q₁ q₂ R hh.mem_sigma0

/-- **Continuous slicewise Fubini decoupling for `Σ₁`**: for `h ∈ Σ₁` with square-integrable
residual on `unitSquare`, the double integral `∬_{unitSquare} ‖q₁ - (q₂, h)‖²` decouples into an
iterated integral over `t ∈ [0, 1]` of 1D curve-registration integrals along `sliceMap h t`. -/
theorem setIntegral_norm_sq_reparamAct_sliceMap
    {q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsSlicePreservingHomeo h)
    (hint : IntegrableOn (fun p ↦ ‖q₁ p - reparamAct q₂ h unitSquare p‖ ^ 2) unitSquare) :
    ∫ p in unitSquare, ‖q₁ p - reparamAct q₂ h unitSquare p‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1,
        ‖q₁ (r, t) - Real.sqrt (derivWithin (sliceMap h t) (Icc (0 : ℝ) 1) r) •
          q₂ (sliceMap h t r, t)‖ ^ 2 := by
  rw [setIntegral_unitSquare_eq_intervalIntegral hint]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (zero_le_one' ℝ)] using ht
  have hr' : r ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (zero_le_one' ℝ)] using hr
  have hp : (r, t) ∈ unitSquare := mem_unitSquare.mpr ⟨hr', ht'⟩
  have hpt : h (r, t) = (sliceMap h t r, t) :=
    Prod.ext (sliceMap_def h t r).symm (hh.2.1 (r, t) hp)
  rw [reparamAct_def, hpt, ← derivWithin_sliceMap hh ht' hr']

/-! ### 4. Discrete Section 5 Trapezoidal Energy `E(h_j)`, `E`, and Slicewise Decoupling -/

/-- Forward-difference derivative approximation of nodal values `hj : Fin (M + 2) → ℝ` on nodes
`r : Fin (M + 2) → ℝ`: `(hj (i + 1) - hj i) / (r (i + 1) - r i)` for `i < M + 1`, and
`(hj 1 - hj 0) / (r 1 - r 0)` at the right endpoint `i = Fin.last (M + 1)`. -/
noncomputable def discreteSliceDeriv {M : ℕ} (r : Fin (M + 2) → ℝ) (hj : Fin (M + 2) → ℝ)
    (i : Fin (M + 2)) : ℝ :=
  if hi : (i : ℕ) < M + 1 then
    (hj ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩ - hj i) /
      (r ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩ - r i)
  else
    (hj 1 - hj 0) / (r 1 - r 0)

/-- Definitional expansion of `discreteSliceDeriv`. -/
lemma discreteSliceDeriv_def {M : ℕ} (r : Fin (M + 2) → ℝ) (hj : Fin (M + 2) → ℝ)
    (i : Fin (M + 2)) :
    discreteSliceDeriv r hj i =
      if hi : (i : ℕ) < M + 1 then
        (hj ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩ - hj i) /
          (r ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩ - r i)
      else
        (hj 1 - hj 0) / (r 1 - r 0) := by
  rfl

/-- At every node `i.castSucc` (`i : Fin (M + 1)`), `discreteSliceDeriv` is the forward difference
`(hj i.succ - hj i.castSucc) / partitionStep r i`. -/
theorem discreteSliceDeriv_interior {M : ℕ} (r : Fin (M + 2) → ℝ) (hj : Fin (M + 2) → ℝ)
    (i : Fin (M + 1)) :
    discreteSliceDeriv r hj i.castSucc =
      (hj i.succ - hj i.castSucc) / partitionStep r i := by
  have hi : (i.castSucc : ℕ) < M + 1 := i.2
  rw [discreteSliceDeriv_def, dite_eq_left hi, partitionStep_def]
  have hsucc : (⟨(i.castSucc : ℕ) + 1, Nat.add_lt_add_right hi 1⟩ : Fin (M + 2)) = i.succ :=
    Fin.ext (by simp)
  rw [hsucc]

/-- Boundary convention identifying `discreteSliceDeriv` at the final node `Fin.last (M + 1)`
with its value at node `0`. -/
@[simp]
theorem discreteSliceDeriv_last_eq_zero {M : ℕ} (r : Fin (M + 2) → ℝ) (hj : Fin (M + 2) → ℝ) :
    discreteSliceDeriv r hj (Fin.last (M + 1)) = discreteSliceDeriv r hj 0 := by
  have hlast : ¬ ((Fin.last (M + 1) : ℕ) < M + 1) := by simp
  have h0 : ((0 : Fin (M + 2)) : ℕ) < M + 1 := Nat.zero_lt_succ M
  rw [discreteSliceDeriv_def, dite_eq_right hlast, discreteSliceDeriv_def, dite_eq_left h0]
  rfl

/-- Pointwise squared slice registration residual
`‖q₁j i - √(dh i) • q₂jInterp i‖²` at node `i : Fin (M + 2)`. -/
noncomputable def discreteSlicePointErr {M : ℕ}
    (q₁j q₂jInterp : Fin (M + 2) → EuclideanSpace ℝ (Fin 3))
    (dh : Fin (M + 2) → ℝ) (i : Fin (M + 2)) : ℝ :=
  ‖q₁j i - Real.sqrt (dh i) • q₂jInterp i‖ ^ 2

/-- Definitional expansion of `discreteSlicePointErr`. -/
lemma discreteSlicePointErr_def {M : ℕ}
    (q₁j q₂jInterp : Fin (M + 2) → EuclideanSpace ℝ (Fin 3))
    (dh : Fin (M + 2) → ℝ) (i : Fin (M + 2)) :
    discreteSlicePointErr q₁j q₂jInterp dh i =
      ‖q₁j i - Real.sqrt (dh i) • q₂jInterp i‖ ^ 2 := by
  rfl

/-- Composite trapezoidal slice reparametrization energy
`(1 / 2) * ∑ i, partitionStep r i * (E_{i+1} + E_i)` for pointwise residuals
`E_i = discreteSlicePointErr q₁j q₂jInterp dh i`. -/
noncomputable def discreteSliceReparamEnergy {M : ℕ} (r : Fin (M + 2) → ℝ)
    (q₁j q₂jInterp : Fin (M + 2) → EuclideanSpace ℝ (Fin 3))
    (dh : Fin (M + 2) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (M + 1), partitionStep r i *
    (discreteSlicePointErr q₁j q₂jInterp dh i.succ +
      discreteSlicePointErr q₁j q₂jInterp dh i.castSucc)

/-- Definitional expansion of `discreteSliceReparamEnergy`. -/
lemma discreteSliceReparamEnergy_def {M : ℕ} (r : Fin (M + 2) → ℝ)
    (q₁j q₂jInterp : Fin (M + 2) → EuclideanSpace ℝ (Fin 3))
    (dh : Fin (M + 2) → ℝ) :
    discreteSliceReparamEnergy r q₁j q₂jInterp dh =
      (1 / 2 : ℝ) * ∑ i : Fin (M + 1), partitionStep r i *
        (discreteSlicePointErr q₁j q₂jInterp dh i.succ +
          discreteSlicePointErr q₁j q₂jInterp dh i.castSucc) := by
  rfl

/-- Equivalence between the composite trapezoidal slice energy `discreteSliceReparamEnergy` and the
`trapezoidalWeight`-weighted nodal sum `∑ i, trapezoidalWeight r i * E_i`. -/
theorem discreteSliceReparamEnergy_eq_weightedSum {M : ℕ} (r : Fin (M + 2) → ℝ)
    (q₁j q₂jInterp : Fin (M + 2) → EuclideanSpace ℝ (Fin 3))
    (dh : Fin (M + 2) → ℝ) :
    discreteSliceReparamEnergy r q₁j q₂jInterp dh =
      ∑ i : Fin (M + 2),
        trapezoidalWeight r i * discreteSlicePointErr q₁j q₂jInterp dh i := by
  rw [discreteSliceReparamEnergy_def, ← compositeTrapSum_eq_weightedSum r
    (discreteSlicePointErr q₁j q₂jInterp dh)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact identity equating `discreteSliceReparamEnergy r q₁j q₂jInterp dh` with
`discreteSliceEnergy r q₁j (fun i ↦ √(dh i) • q₂jInterp i)`. -/
theorem discreteSliceReparamEnergy_eq_discreteSliceEnergy {M : ℕ} (r : Fin (M + 2) → ℝ)
    (q₁j q₂jInterp : Fin (M + 2) → EuclideanSpace ℝ (Fin 3))
    (dh : Fin (M + 2) → ℝ) :
    discreteSliceReparamEnergy r q₁j q₂jInterp dh =
      discreteSliceEnergy r q₁j (fun i ↦ Real.sqrt (dh i) • q₂jInterp i) := by
  rw [discreteSliceReparamEnergy_eq_weightedSum, discreteSliceEnergy_def]
  rfl

/-- Composite trapezoidal total reparametrization energy
`(1 / 2) * ∑ j, partitionStep t j * (sliceE j.succ + sliceE j.castSucc)`. -/
noncomputable def discreteTotalReparamEnergy {N : ℕ} (t : Fin (N + 2) → ℝ)
    (sliceE : Fin (N + 2) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (N + 1), partitionStep t j * (sliceE j.succ + sliceE j.castSucc)

/-- Definitional expansion of `discreteTotalReparamEnergy`. -/
lemma discreteTotalReparamEnergy_def {N : ℕ} (t : Fin (N + 2) → ℝ)
    (sliceE : Fin (N + 2) → ℝ) :
    discreteTotalReparamEnergy t sliceE =
      (1 / 2 : ℝ) * ∑ j : Fin (N + 1), partitionStep t j * (sliceE j.succ + sliceE j.castSucc) := by
  rfl

/-- Equivalence between the composite trapezoidal total energy `discreteTotalReparamEnergy` and the
`trapezoidalWeight`-weighted sum `∑ j, trapezoidalWeight t j * sliceE j`. -/
theorem discreteTotalReparamEnergy_eq_weightedSum {N : ℕ} (t : Fin (N + 2) → ℝ)
    (sliceE : Fin (N + 2) → ℝ) :
    discreteTotalReparamEnergy t sliceE =
      ∑ j : Fin (N + 2), trapezoidalWeight t j * sliceE j := by
  rw [discreteTotalReparamEnergy_def, ← compositeTrapSum_eq_weightedSum t sliceE]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Slicewise minimization decoupling (forward direction)**: for any unit partition `t` of
`[0, 1]`, pointwise slice inequalities `sliceE_opt j ≤ sliceE j` for all `j` imply
`discreteTotalReparamEnergy t sliceE_opt ≤ discreteTotalReparamEnergy t sliceE`. -/
theorem discreteTotalReparamEnergy_le_of_slice_le {N : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : IsUnitPartition t) {sliceE_opt sliceE : Fin (N + 2) → ℝ}
    (hslice : ∀ j : Fin (N + 2), sliceE_opt j ≤ sliceE j) :
    discreteTotalReparamEnergy t sliceE_opt ≤ discreteTotalReparamEnergy t sliceE := by
  rw [discreteTotalReparamEnergy_eq_weightedSum, discreteTotalReparamEnergy_eq_weightedSum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hslice j) (trapezoidalWeight_pos ht.1 j).le

/-- **Exact equivalence of slicewise and total discrete minimization**: for a unit partition `t`
of `[0, 1]`, constraint sets `S : Fin (N + 2) → Set α`, and costs `cost : Fin (N + 2) → α → ℝ`,
a tuple `h_opt` with `∀ j, h_opt j ∈ S j` minimizes
`discreteTotalReparamEnergy t (fun j ↦ cost j (h j))` over `{h | ∀ j, h j ∈ S j}` if and only if
each `h_opt j` independently minimizes `cost j` over `S j`. -/
theorem slice_isMinOn_iff_discreteTotalReparamEnergy_isMinOn {N : ℕ} {α : Type*}
    {t : Fin (N + 2) → ℝ} (ht : IsUnitPartition t)
    (S : Fin (N + 2) → Set α) (cost : Fin (N + 2) → α → ℝ)
    {h_opt : Fin (N + 2) → α} (hmem : ∀ j, h_opt j ∈ S j) :
    (∀ j : Fin (N + 2), IsMinOn (cost j) (S j) (h_opt j)) ↔
      IsMinOn (fun h : Fin (N + 2) → α ↦ discreteTotalReparamEnergy t (fun j ↦ cost j (h j)))
        {h : Fin (N + 2) → α | ∀ j, h j ∈ S j} h_opt := by
  classical
  constructor
  · intro hmin h hh
    exact discreteTotalReparamEnergy_le_of_slice_le ht (fun j ↦ hmin j (hh j))
  · intro hmin j x hx
    let h' : Fin (N + 2) → α := Function.update h_opt j x
    have hh' : h' ∈ {h : Fin (N + 2) → α | ∀ k, h k ∈ S k} := by
      intro k
      by_cases hk : k = j
      · subst hk
        simpa [h'] using hx
      · simpa [h', hk] using hmem k
    have hle :
        discreteTotalReparamEnergy t (fun k ↦ cost k (h_opt k)) ≤
          discreteTotalReparamEnergy t (fun k ↦ cost k (h' k)) :=
      hmin hh'
    rw [discreteTotalReparamEnergy_eq_weightedSum, discreteTotalReparamEnergy_eq_weightedSum] at hle
    have hsub :
        0 ≤ ∑ k : Fin (N + 2),
          (trapezoidalWeight t k * cost k (h' k) - trapezoidalWeight t k * cost k (h_opt k)) := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hsingle :
        ∑ k : Fin (N + 2),
          (trapezoidalWeight t k * cost k (h' k) - trapezoidalWeight t k * cost k (h_opt k)) =
            trapezoidalWeight t j * (cost j x - cost j (h_opt j)) := by
      rw [Finset.sum_eq_single j]
      · simp only [h', Function.update_self]
        ring
      · intro k _ hkj
        simp [h', hkj]
      · intro hj_abs
        exact absurd (Finset.mem_univ j) hj_abs
    rw [hsingle] at hsub
    have hw_pos : 0 < trapezoidalWeight t j := trapezoidalWeight_pos ht.1 j
    have hdiff_nonneg : 0 ≤ cost j x - cost j (h_opt j) :=
      nonneg_of_mul_nonneg_right hsub hw_pos
    change cost j (h_opt j) ≤ cost j x
    linarith

/-! ### 5. Exact Zero-Distance Registration for Section 8 Benchmark Surface Pairs -/

/-- Scaling a surface parametrization `c` by a positive scalar `s > 0` scales its shape function by
`s` at every unique-derivative point `p ∈ D` where `c` is differentiable within `D`. -/
theorem surfaceShapeFunction_smul_pos {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} {s : ℝ} (hs : 0 < s)
    (hc : DifferentiableWithinAt ℝ c D p) (hD : UniqueDiffWithinAt ℝ D p) :
    surfaceShapeFunction (fun x ↦ s • c x) D p = s • surfaceShapeFunction c D p := by
  have hfn : (fun x ↦ s • c x) = s • c := rfl
  have hU : partialU (fun x ↦ s • c x) D p = s • partialU c D p := by
    rw [partialU_def, partialU_def, hfn, fderivWithin_const_smul hD hc,
      FunLike.coe_smul, Pi.smul_apply]
  have hV : partialV (fun x ↦ s • c x) D p = s • partialV c D p := by
    rw [partialV_def, partialV_def, hfn, fderivWithin_const_smul hD hc,
      FunLike.coe_smul, Pi.smul_apply]
  have hN : normalVec (fun x ↦ s • c x) D p = (s ^ 2) • normalVec c D p := by
    rw [normalVec_def, hU, hV, euclidCross_smul_left, euclidCross_smul_right, smul_smul, ← sq,
      ← normalVec_def]
  rw [surfaceShapeFunction_def, surfaceShapeFunction_def, hN]
  by_cases hn : normalVec c D p = 0
  · simp [hn]
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg s), Real.sqrt_mul (sq_nonneg s),
      Real.sqrt_sq hs.le, mul_inv, smul_smul, smul_smul]
    congr 1
    field_simp [hs.ne']

/-- General zero-distance lemma: if `c₂` is smooth (`ContDiff ℝ ⊤`) and
`c₁ p = rotateVec R (c₂ p)` for all `p`, then `surfaceShapeFunction c₁ unitSquare` equals
`rotateVec R` applied to `surfaceShapeFunction c₂ unitSquare` on `unitSquare`, and both
`elasticShapeDist` and `partialElasticShapeDist` between them vanish. -/
theorem elasticShapeDist_and_partial_eq_zero_of_rotate
    {c₁ c₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₂ : ContDiff ℝ ⊤ c₂) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hrot : ∀ p : ℝ × ℝ, c₁ p = rotateVec R (c₂ p)) :
    (∀ p ∈ unitSquare,
      surfaceShapeFunction c₁ unitSquare p =
        rotateVec R (surfaceShapeFunction c₂ unitSquare p)) ∧
    elasticShapeDist unitSquare
      (surfaceShapeFunction c₂ unitSquare) (surfaceShapeFunction c₁ unitSquare) = 0 ∧
    partialElasticShapeDist
      (surfaceShapeFunction c₂ unitSquare) (surfaceShapeFunction c₁ unitSquare) = 0 := by
  have hfn : c₁ = fun x ↦ rotateVec R (c₂ x) := funext hrot
  have hq : ∀ p ∈ unitSquare,
      surfaceShapeFunction c₁ unitSquare p =
        rotateVec R (surfaceShapeFunction c₂ unitSquare p) := by
    intro p hp
    rw [hfn]
    exact surfaceShapeFunction_rotate R
      (hc₂.differentiable (by simp) p).differentiableWithinAt (uniqueDiffOn_unitSquare p hp)
  have hl2 :
      shapeL2Dist unitSquare (surfaceShapeFunction c₂ unitSquare)
        (fun p ↦ rotateVec R⁻¹
          (reparamAct (surfaceShapeFunction c₁ unitSquare) id unitSquare p)) = 0 := by
    rw [shapeL2Dist_def]
    have hzero : EqOn
        (fun p ↦ ‖surfaceShapeFunction c₂ unitSquare p -
          rotateVec R⁻¹
            (reparamAct (surfaceShapeFunction c₁ unitSquare) id unitSquare p)‖ ^ 2)
        (fun _ ↦ 0) unitSquare := by
      intro p hp
      change ‖surfaceShapeFunction c₂ unitSquare p -
        rotateVec R⁻¹ (reparamAct (surfaceShapeFunction c₁ unitSquare) id unitSquare p)‖ ^ 2 = 0
      rw [reparamAct_id _ (uniqueDiffOn_unitSquare p hp), hq p hp, rotateVec_inv_apply,
        sub_self, norm_zero, sq, mul_zero]
    rw [setIntegral_congr_fun measurableSet_unitSquare hzero, integral_zero, Real.sqrt_zero]
  have hpart_le :
      partialElasticShapeDist
        (surfaceShapeFunction c₂ unitSquare) (surfaceShapeFunction c₁ unitSquare) ≤ 0 := by
    have hle := partialElasticShapeDist_le
      (surfaceShapeFunction c₂ unitSquare) (surfaceShapeFunction c₁ unitSquare) R⁻¹
      isSlicePreservingHomeo_id
    rwa [hl2] at hle
  have hpart_eq :
      partialElasticShapeDist
        (surfaceShapeFunction c₂ unitSquare) (surfaceShapeFunction c₁ unitSquare) = 0 :=
    le_antisymm hpart_le (partialElasticShapeDist_nonneg _ _)
  have hel_eq :
      elasticShapeDist unitSquare
        (surfaceShapeFunction c₂ unitSquare) (surfaceShapeFunction c₁ unitSquare) = 0 :=
    le_antisymm
      ((elasticShapeDist_le_partialElasticShapeDist _ _).trans hpart_eq.le)
      (elasticShapeDist_nonneg uniqueDiffOn_unitSquare _ _)
  exact ⟨hq, hel_eq, hpart_eq⟩

/-- On `unitSquare`, the shape function of `sineSurfaceType1 k` equals `cyclicPermRot` applied to
the shape function of `sineSurfaceType2 k`. -/
theorem surfaceShapeFunction_sineSurfaceType1_eq_rotate (k : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    surfaceShapeFunction (sineSurfaceType1 k) unitSquare p =
      rotateVec cyclicPermRot (surfaceShapeFunction (sineSurfaceType2 k) unitSquare p) := by
  refine (elasticShapeDist_and_partial_eq_zero_of_rotate
    (contDiff_sineSurfaceType2 k) cyclicPermRot (fun q ↦ ?_)).1 p hp
  rw [rotateVec_def, coe_cyclicPermRot, cyclicPermRotMatrix_mul_sineSurfaceType2]

/-- Exact zero `elasticShapeDist` on `unitSquare` between `sineSurfaceType2 k` and
`sineSurfaceType1 k`. -/
theorem elasticShapeDist_sineSurface (k : ℕ) :
    elasticShapeDist unitSquare
      (surfaceShapeFunction (sineSurfaceType2 k) unitSquare)
      (surfaceShapeFunction (sineSurfaceType1 k) unitSquare) = 0 := by
  refine (elasticShapeDist_and_partial_eq_zero_of_rotate
    (contDiff_sineSurfaceType2 k) cyclicPermRot (fun q ↦ ?_)).2.1
  rw [rotateVec_def, coe_cyclicPermRot, cyclicPermRotMatrix_mul_sineSurfaceType2]

/-- Exact zero `partialElasticShapeDist` between `sineSurfaceType2 k` and `sineSurfaceType1 k`. -/
theorem partialElasticShapeDist_sineSurface (k : ℕ) :
    partialElasticShapeDist
      (surfaceShapeFunction (sineSurfaceType2 k) unitSquare)
      (surfaceShapeFunction (sineSurfaceType1 k) unitSquare) = 0 := by
  refine (elasticShapeDist_and_partial_eq_zero_of_rotate
    (contDiff_sineSurfaceType2 k) cyclicPermRot (fun q ↦ ?_)).2.2
  rw [rotateVec_def, coe_cyclicPermRot, cyclicPermRotMatrix_mul_sineSurfaceType2]

/-- Exact zero `elasticShapeDist` and `partialElasticShapeDist` between the unit-area rescaled
sine surfaces `(√A)⁻¹ • sineSurfaceType2 k` and `(√A)⁻¹ • sineSurfaceType1 k` for any `A ∈ ℝ`. -/
theorem elasticShapeDist_sineSurface_unitArea (k : ℕ) (A : ℝ) :
    elasticShapeDist unitSquare
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • sineSurfaceType2 k p) unitSquare)
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • sineSurfaceType1 k p) unitSquare) = 0 ∧
    partialElasticShapeDist
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • sineSurfaceType2 k p) unitSquare)
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • sineSurfaceType1 k p) unitSquare) = 0 := by
  have hc₂ : ContDiff ℝ ⊤ (fun p ↦ (Real.sqrt A)⁻¹ • sineSurfaceType2 k p) :=
    (contDiff_sineSurfaceType2 k).const_smul (Real.sqrt A)⁻¹
  exact (elasticShapeDist_and_partial_eq_zero_of_rotate hc₂ cyclicPermRot (fun q ↦ by
    rw [rotateVec_smul, rotateVec_def, coe_cyclicPermRot,
      cyclicPermRotMatrix_mul_sineSurfaceType2])).2

/-- On `unitSquare`, the shape function of `helicoidSurfaceType1 k` equals `cyclicPermRot` applied
to the shape function of `helicoidSurfaceType2 k`. -/
theorem surfaceShapeFunction_helicoidSurfaceType1_eq_rotate (k : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    surfaceShapeFunction (helicoidSurfaceType1 k) unitSquare p =
      rotateVec cyclicPermRot (surfaceShapeFunction (helicoidSurfaceType2 k) unitSquare p) := by
  refine (elasticShapeDist_and_partial_eq_zero_of_rotate
    (contDiff_helicoidSurfaceType2 k) cyclicPermRot (fun q ↦ ?_)).1 p hp
  rw [rotateVec_def, coe_cyclicPermRot, cyclicPermRotMatrix_mul_helicoidSurfaceType2]

/-- Exact zero `elasticShapeDist` on `unitSquare` between `helicoidSurfaceType2 k` and
`helicoidSurfaceType1 k`. -/
theorem elasticShapeDist_helicoidSurface (k : ℕ) :
    elasticShapeDist unitSquare
      (surfaceShapeFunction (helicoidSurfaceType2 k) unitSquare)
      (surfaceShapeFunction (helicoidSurfaceType1 k) unitSquare) = 0 := by
  refine (elasticShapeDist_and_partial_eq_zero_of_rotate
    (contDiff_helicoidSurfaceType2 k) cyclicPermRot (fun q ↦ ?_)).2.1
  rw [rotateVec_def, coe_cyclicPermRot, cyclicPermRotMatrix_mul_helicoidSurfaceType2]

/-- Exact zero `partialElasticShapeDist` between `helicoidSurfaceType2 k` and
`helicoidSurfaceType1 k`. -/
theorem partialElasticShapeDist_helicoidSurface (k : ℕ) :
    partialElasticShapeDist
      (surfaceShapeFunction (helicoidSurfaceType2 k) unitSquare)
      (surfaceShapeFunction (helicoidSurfaceType1 k) unitSquare) = 0 := by
  refine (elasticShapeDist_and_partial_eq_zero_of_rotate
    (contDiff_helicoidSurfaceType2 k) cyclicPermRot (fun q ↦ ?_)).2.2
  rw [rotateVec_def, coe_cyclicPermRot, cyclicPermRotMatrix_mul_helicoidSurfaceType2]

/-- Exact zero `elasticShapeDist` and `partialElasticShapeDist` between the unit-area rescaled
helicoid surfaces `(√A)⁻¹ • helicoidSurfaceType2 k` and `(√A)⁻¹ • helicoidSurfaceType1 k` for any
`A ∈ ℝ`. -/
theorem elasticShapeDist_helicoidSurface_unitArea (k : ℕ) (A : ℝ) :
    elasticShapeDist unitSquare
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • helicoidSurfaceType2 k p) unitSquare)
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • helicoidSurfaceType1 k p) unitSquare) = 0 ∧
    partialElasticShapeDist
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • helicoidSurfaceType2 k p) unitSquare)
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • helicoidSurfaceType1 k p) unitSquare) =
        0 := by
  have hc₂ : ContDiff ℝ ⊤ (fun p ↦ (Real.sqrt A)⁻¹ • helicoidSurfaceType2 k p) :=
    (contDiff_helicoidSurfaceType2 k).const_smul (Real.sqrt A)⁻¹
  exact (elasticShapeDist_and_partial_eq_zero_of_rotate hc₂ cyclicPermRot (fun q ↦ by
    rw [rotateVec_smul, rotateVec_def, coe_cyclicPermRot,
      cyclicPermRotMatrix_mul_helicoidSurfaceType2])).2

/-- On `unitSquare`, the shape function of `cosSinSurfaceType1` equals `cyclicPermRot` applied to
the shape function of `cosSinSurfaceType2`. -/
theorem surfaceShapeFunction_cosSinSurfaceType1_eq_rotate {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    surfaceShapeFunction cosSinSurfaceType1 unitSquare p =
      rotateVec cyclicPermRot (surfaceShapeFunction cosSinSurfaceType2 unitSquare p) := by
  refine (elasticShapeDist_and_partial_eq_zero_of_rotate
    contDiff_cosSinSurfaceType2 cyclicPermRot (fun q ↦ ?_)).1 p hp
  rw [rotateVec_def, coe_cyclicPermRot, cyclicPermRotMatrix_mul_cosSinSurfaceType2]

/-- Exact zero `elasticShapeDist` on `unitSquare` between `cosSinSurfaceType2` and
`cosSinSurfaceType1`. -/
theorem elasticShapeDist_cosSinSurface :
    elasticShapeDist unitSquare
      (surfaceShapeFunction cosSinSurfaceType2 unitSquare)
      (surfaceShapeFunction cosSinSurfaceType1 unitSquare) = 0 := by
  refine (elasticShapeDist_and_partial_eq_zero_of_rotate
    contDiff_cosSinSurfaceType2 cyclicPermRot (fun q ↦ ?_)).2.1
  rw [rotateVec_def, coe_cyclicPermRot, cyclicPermRotMatrix_mul_cosSinSurfaceType2]

/-- Exact zero `partialElasticShapeDist` between `cosSinSurfaceType2` and `cosSinSurfaceType1`. -/
theorem partialElasticShapeDist_cosSinSurface :
    partialElasticShapeDist
      (surfaceShapeFunction cosSinSurfaceType2 unitSquare)
      (surfaceShapeFunction cosSinSurfaceType1 unitSquare) = 0 := by
  refine (elasticShapeDist_and_partial_eq_zero_of_rotate
    contDiff_cosSinSurfaceType2 cyclicPermRot (fun q ↦ ?_)).2.2
  rw [rotateVec_def, coe_cyclicPermRot, cyclicPermRotMatrix_mul_cosSinSurfaceType2]

/-- Exact zero `elasticShapeDist` and `partialElasticShapeDist` between the unit-area rescaled
cosine-sine surfaces `(√A)⁻¹ • cosSinSurfaceType2` and `(√A)⁻¹ • cosSinSurfaceType1` for any
`A ∈ ℝ`. -/
theorem elasticShapeDist_cosSinSurface_unitArea (A : ℝ) :
    elasticShapeDist unitSquare
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • cosSinSurfaceType2 p) unitSquare)
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • cosSinSurfaceType1 p) unitSquare) = 0 ∧
    partialElasticShapeDist
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • cosSinSurfaceType2 p) unitSquare)
      (surfaceShapeFunction (fun p ↦ (Real.sqrt A)⁻¹ • cosSinSurfaceType1 p) unitSquare) = 0 := by
  have hc₂ : ContDiff ℝ ⊤ (fun p ↦ (Real.sqrt A)⁻¹ • cosSinSurfaceType2 p) :=
    contDiff_cosSinSurfaceType2.const_smul (Real.sqrt A)⁻¹
  exact (elasticShapeDist_and_partial_eq_zero_of_rotate hc₂ cyclicPermRot (fun q ↦ by
    rw [rotateVec_smul, rotateVec_def, coe_cyclicPermRot,
      cyclicPermRotMatrix_mul_cosSinSurfaceType2])).2

end Papers.arxiv_2409_16462
