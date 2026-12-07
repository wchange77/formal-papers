module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Louis Antonsanti, Joan Glaunès,
   Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark, "Partial Matching in the Space of
   Varifolds", arXiv:2103.12441 (v1), https://arxiv.org/abs/2103.12441. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# LDDMM Admissible Velocity Spaces and Carathéodory Diffeomorphic Flows

Formalization of the Large Deformation Diffeomorphic Metric Mapping (LDDMM) velocity spaces and
Carathéodory diffeomorphic flows used in `arXiv:2103.12441v1`, Section 2.4,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_12441.IsAdmissibleVelocitySpace`: Hilbert space `V` of smooth vector fields
  on `EuclideanSpace ℝ (Fin d)` continuously embedded in $C^2_b(\mathbb{R}^d, \mathbb{R}^d)$.
* `Papers.arxiv_2103_12441.velocityEvalCLM`, `Papers.arxiv_2103_12441.velocityFDerivCLM`:
  continuous linear pointwise evaluation and spatial differential maps on `V`.
* `Papers.arxiv_2103_12441.VelocitySpace`, `Papers.arxiv_2103_12441.velocityEnergy`:
  square-integrable time-dependent velocity space $L_V^2 = L^2([0, 1], V)$ and kinetic energy.
* `Papers.arxiv_2103_12441.velocityFlow`, `Papers.arxiv_2103_12441.velocityFlowFDeriv`,
  `Papers.arxiv_2103_12441.reverseVelocity`, `Papers.arxiv_2103_12441.flowEndpointDiffeomorph`:
  Carathéodory flow $\phi_t^v$, spatial Fréchet derivative, time-reversal inverse, and endpoint
  $C^1$-diffeomorphism $\phi_1^v$.

## Source correspondence

In `template.tex` (`arXiv:2103.12441v1`), Section 2.4
(lines 314–324): Hilbert space $V$ of smooth vector fields, space $L_V^2$ of
square-integrable time-dependent velocity fields, kinetic energy $\int_0^1 \|v_t\|_V^2 \, dt$, and
endpoint diffeomorphism $\phi_1^v$ of $\partial_t \phi_t^v = v_t \circ \phi_t^v$, $\phi_0^v =
\mathrm{id}$.
-/

public section

namespace Papers.arxiv_2103_12441

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Admissible Hilbert spaces of smooth vector fields -/

/-- A Hilbert space `V` of smooth vector fields on `EuclideanSpace ℝ (Fin d)` with pointwise
vector-space operations and continuous embedding into $C^2_b(\mathbb{R}^d, \mathbb{R}^d)$. -/
class IsAdmissibleVelocitySpace (d : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))] : Prop where
  /-- Pointwise addition of vector fields. -/
  add_apply (u w : V) (x : EuclideanSpace ℝ (Fin d)) : (u + w) x = u x + w x
  /-- Pointwise scalar multiplication of vector fields. -/
  smul_apply (c : ℝ) (u : V) (x : EuclideanSpace ℝ (Fin d)) : (c • u) x = c • u x
  /-- Smoothness of every vector field in `V`. -/
  smooth_apply (u : V) :
    ContDiff ℝ (⊤ : ℕ∞) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  /-- Uniform $C^2$ operator bound controlled by the Hilbert norm on `V`. -/
  exists_c2_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : V) (x : EuclideanSpace ℝ (Fin d)),
      ‖u x‖ ≤ C * ‖u‖ ∧
      ‖fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖ ≤ C * ‖u‖ ∧
      ‖iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖ ≤ C * ‖u‖

section AdmissibleAPI

variable (d : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
  [IsAdmissibleVelocitySpace d V]

/-- Canonical $C^2$ embedding constant of an admissible velocity Hilbert space `V`. -/
def velocityBound : ℝ :=
  Classical.choose (IsAdmissibleVelocitySpace.exists_c2_bound (d := d) (V := V))

/-- Nonnegativity of `velocityBound d V`. -/
theorem velocityBound_nonneg : 0 ≤ velocityBound d V :=
  (Classical.choose_spec (IsAdmissibleVelocitySpace.exists_c2_bound (d := d) (V := V))).1

variable {d V}

/-- Pointwise norm bound on a vector field `u : V`. -/
theorem norm_velocity_apply_le (u : V) (x : EuclideanSpace ℝ (Fin d)) :
    ‖u x‖ ≤ velocityBound d V * ‖u‖ :=
  ((Classical.choose_spec (IsAdmissibleVelocitySpace.exists_c2_bound (d := d) (V := V))).2 u x).1

/-- Operator-norm bound on `fderiv ℝ u x` for `u : V`. -/
theorem norm_velocity_fderiv_le (u : V) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖ ≤
      velocityBound d V * ‖u‖ :=
  ((Classical.choose_spec
    (IsAdmissibleVelocitySpace.exists_c2_bound (d := d) (V := V))).2 u x).2.1

/-- Operator-norm bound on `iteratedFDeriv ℝ 2 u x` for `u : V`. -/
theorem norm_velocity_iteratedFDeriv_two_le (u : V) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖ ≤
      velocityBound d V * ‖u‖ :=
  ((Classical.choose_spec
    (IsAdmissibleVelocitySpace.exists_c2_bound (d := d) (V := V))).2 u x).2.2

private lemma velocity_zero_apply (x : EuclideanSpace ℝ (Fin d)) : (0 : V) x = 0 := by
  simpa using IsAdmissibleVelocitySpace.smul_apply (d := d) (0 : ℝ) (0 : V) x

private lemma velocity_neg_apply (u : V) (x : EuclideanSpace ℝ (Fin d)) : (-u) x = -(u x) := by
  simpa using IsAdmissibleVelocitySpace.smul_apply (d := d) (-1 : ℝ) u x

private lemma velocity_sub_apply (u w : V) (x : EuclideanSpace ℝ (Fin d)) :
    (u - w) x = u x - w x := by
  rw [sub_eq_add_neg, IsAdmissibleVelocitySpace.add_apply, velocity_neg_apply, sub_eq_add_neg]

private lemma differentiable_velocity (u : V) :
    Differentiable ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  ((IsAdmissibleVelocitySpace.smooth_apply (d := d) u).of_le
    (WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero

private lemma contDiff_fderiv_velocity (u : V) :
    ContDiff ℝ (1 : ℕ∞ω)
      (fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :=
  (IsAdmissibleVelocitySpace.smooth_apply (d := d) u).fderiv_right (m := 1)
    (WithTop.coe_le_coe.mpr le_top)

private lemma norm_fderiv_fderiv_velocity_le (u : V) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) x‖ ≤
      velocityBound d V * ‖u‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let e0I := continuousMultilinearCurryFin0 ℝ E E
  let e1I := continuousMultilinearCurryFin1 ℝ E E
  have h1 : fderiv ℝ (u : E → E) =
      ⇑e1I.toContinuousLinearEquiv ∘ iteratedFDeriv ℝ 1 (u : E → E) := by
    funext y; apply ContinuousLinearMap.ext; intro w
    change (fderiv ℝ (u : E → E) y) w = e1I (iteratedFDeriv ℝ 1 (u : E → E) y) w
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_succ_apply_left]
    have hz : iteratedFDeriv ℝ 0 (u : E → E) =
        ⇑e0I.symm.toContinuousLinearEquiv ∘ (u : E → E) := rfl
    rw [hz, e0I.symm.toContinuousLinearEquiv.comp_fderiv]
    have hs : (Fin.snoc (0 : Fin 0 → E) w : Fin 1 → E) 0 = w := by simp
    rw [hs]; rfl
  rw [h1, e1I.toContinuousLinearEquiv.comp_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (velocityBound_nonneg d V) (norm_nonneg u)) fun z ↦ ?_
  have h2 := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (f := (u : E → E)) (n := 1)) x
  rw [Function.comp_apply] at h2
  calc ‖(e1I.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          fderiv ℝ (iteratedFDeriv ℝ 1 (u : E → E)) x) z‖
      = ‖e1I ((fderiv ℝ (iteratedFDeriv ℝ 1 (u : E → E)) x) z)‖ := rfl
    _ = ‖(fderiv ℝ (iteratedFDeriv ℝ 1 (u : E → E)) x) z‖ := e1I.norm_map _
    _ ≤ ‖fderiv ℝ (iteratedFDeriv ℝ 1 (u : E → E)) x‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
    _ = ‖iteratedFDeriv ℝ 2 (u : E → E) x‖ * ‖z‖ := by rw [h2, LinearIsometryEquiv.norm_map]
    _ ≤ velocityBound d V * ‖u‖ * ‖z‖ := by
        gcongr; exact norm_velocity_iteratedFDeriv_two_le u x

/-- Uniform global Lipschitz estimate for `u : V`. -/
theorem norm_velocity_sub_le (u : V) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖u x - u y‖ ≤ velocityBound d V * ‖u‖ * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
    (fun z _ ↦ (differentiable_velocity u z).differentiableWithinAt)
    (fun z _ ↦ by rw [fderivWithin_univ]; exact norm_velocity_fderiv_le u z)
    (mem_univ y) (mem_univ x)

/-- Uniform global Lipschitz estimate for `fderiv ℝ u` when `u : V`. -/
theorem norm_velocity_fderiv_sub_le (u : V) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x -
      fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y‖ ≤
        velocityBound d V * ‖u‖ * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
    (fun z _ ↦ ((contDiff_fderiv_velocity u).differentiable one_ne_zero z).differentiableWithinAt)
    (fun z _ ↦ by rw [fderivWithin_univ]; exact norm_fderiv_fderiv_velocity_le u z)
    (mem_univ y) (mem_univ x)

private lemma norm_velocity_taylor_rem_le (u : V) (x h : EuclideanSpace ℝ (Fin d)) :
    ‖u (x + h) - u x - fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x h‖ ≤
      velocityBound d V * ‖u‖ * ‖h‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : E →L[ℝ] E := fderiv ℝ (u : E → E) x
  let g : E → E := fun z ↦ u z - L z
  have hdiff : ∀ z ∈ closedBall x ‖h‖,
      HasFDerivWithinAt g (fderiv ℝ (u : E → E) z - L) (closedBall x ‖h‖) z :=
    fun z _ ↦ (((differentiable_velocity u z).hasFDerivAt).sub L.hasFDerivAt).hasFDerivWithinAt
  have hbnd : ∀ z ∈ closedBall x ‖h‖,
      ‖fderiv ℝ (u : E → E) z - L‖ ≤ velocityBound d V * ‖u‖ * ‖h‖ := fun z hz ↦
    (norm_velocity_fderiv_sub_le u z x).trans (mul_le_mul_of_nonneg_left
      (by rwa [mem_closedBall, dist_eq_norm] at hz)
      (mul_nonneg (velocityBound_nonneg d V) (norm_nonneg u)))
  have hxh : x + h ∈ closedBall x ‖h‖ := by simp [mem_closedBall, dist_eq_norm]
  have hg := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbnd
    (convex_closedBall x ‖h‖) (mem_closedBall_self (norm_nonneg h)) hxh
  have hge : g (x + h) - g x = u (x + h) - u x - L h := by simp only [g, map_add]; abel
  rw [hge, add_sub_cancel_left] at hg
  simpa only [sq, mul_assoc] using hg

variable (d V)

/-- Pointwise evaluation `u ↦ u x` as a continuous linear map on `V`. -/
def velocityEvalCLM (x : EuclideanSpace ℝ (Fin d)) : V →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u x
      map_add' := fun u w ↦ IsAdmissibleVelocitySpace.add_apply u w x
      map_smul' := fun c u ↦ IsAdmissibleVelocitySpace.smul_apply c u x }
    (velocityBound d V) (fun u ↦ norm_velocity_apply_le u x)

@[simp]
theorem velocityEvalCLM_apply (x : EuclideanSpace ℝ (Fin d)) (u : V) :
    velocityEvalCLM d V x u = u x := by rfl

/-- Spatial Fréchet derivative evaluation `u ↦ fderiv ℝ u x` as a continuous linear map on `V`. -/
def velocityFDerivCLM (x : EuclideanSpace ℝ (Fin d)) :
    V →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
      map_add' := fun u w ↦ by
        have hcoe : ((u + w : V) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
            (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) +
              (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
          funext (IsAdmissibleVelocitySpace.add_apply u w)
        rw [hcoe, fderiv_add (differentiable_velocity u x) (differentiable_velocity w x)]
      map_smul' := fun c u ↦ by
        have hcoe : ((c • u : V) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
            c • (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
          funext (IsAdmissibleVelocitySpace.smul_apply c u)
        rw [hcoe, RingHom.id_apply, fderiv_const_smul (differentiable_velocity u x)] }
    (velocityBound d V) (fun u ↦ norm_velocity_fderiv_le u x)

@[simp]
theorem velocityFDerivCLM_apply (x : EuclideanSpace ℝ (Fin d)) (u : V) :
    velocityFDerivCLM d V x u =
      fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x := by rfl

end AdmissibleAPI

/-! ### Square-integrable time-dependent velocity space $L_V^2$ -/

/-- Space $L_V^2 = L^2([0, 1], V)$ of square-integrable time-dependent velocity fields. -/
abbrev VelocitySpace (V : Type*) [NormedAddCommGroup V] : Type _ :=
  MeasureTheory.Lp V 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Kinetic energy $\int_0^1 \|v_t\|_V^2 \, dt$ of a time-dependent velocity field. -/
def velocityEnergy {V : Type*} [NormedAddCommGroup V] (v : VelocitySpace V) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, ‖v t‖ ^ 2

theorem velocityEnergy_def {V : Type*} [NormedAddCommGroup V] (v : VelocitySpace V) :
    velocityEnergy v = ∫ t in Set.Icc (0 : ℝ) 1, ‖v t‖ ^ 2 := by rfl

/-- The kinetic energy on `VelocitySpace V` equals the squared $L^2$ norm. -/
theorem velocityEnergy_eq_norm_sq {V : Type*} [NormedAddCommGroup V] (v : VelocitySpace V) :
    velocityEnergy v = ‖v‖ ^ 2 := by
  have hsq_int : Integrable (fun t ↦ ‖v t‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (Lp.memLp v).integrable_norm_pow two_ne_zero
  have hfin : (∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (‖v t‖ ^ 2)) ≠ ⊤ := by
    have hlt := hsq_int.2
    rw [HasFiniteIntegral] at hlt
    refine (lt_of_eq_of_lt (lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)) hlt).ne
    rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _), eNorm_eq_nnNorm]
    congr 1; ext; simp
  rw [velocityEnergy_def, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int.1]
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.toReal_eq_toReal_iff' hfin (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top v))]
  rw [← ENNReal.rpow_natCast,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable v),
    eLpNorm', ← ENNReal.rpow_mul]
  have hmul : (1 / (2 : ENNReal).toReal) * ((2 : ℕ) : ℝ) = 1 := by simp
  rw [hmul, ENNReal.rpow_one]
  refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have h2 : (2 : ENNReal).toReal = 2 := by simp
  rw [h2, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Interval-integral form $\int_0^1 \|v_t\|_V^2 \, dt = \|v\|_{L_V^2}^2$. -/
theorem intervalIntegral_norm_sq_eq_norm_sq {V : Type*} [NormedAddCommGroup V]
    (v : VelocitySpace V) :
    (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) = ‖v‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← velocityEnergy_def, velocityEnergy_eq_norm_sq]

/-- Every `v : VelocitySpace V` is Bochner integrable on `[0, 1]`. -/
theorem integrableOn_velocity {V : Type*} [NormedAddCommGroup V] (v : VelocitySpace V) :
    IntegrableOn v (Set.Icc (0 : ℝ) 1) :=
  (Lp.memLp v).integrable one_le_two

private lemma intervalIntegrable_mul_continuousOn {k u : ℝ → ℝ} {r : ℝ}
    (hk : IntegrableOn k (Set.Icc (0 : ℝ) 1)) (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ k s * u s) volume 0 r := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hprod : IntegrableOn (fun s ↦ k s * u s) (Set.Icc (0 : ℝ) 1) := by
    refine (hk.norm.mul_const (max B 0)).mono'
      (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hB s hs).trans (le_max_left B 0)) (norm_nonneg _)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
    (hprod.mono_set (Icc_subset_Icc_right hr.2))

/-- Cauchy–Schwarz $L^1$–$L^2$ bound $\int_a^b \|v_s\|_V \, ds \le \sqrt{b - a} \, \|v\|_{L_V^2}$
on subintervals $[a, b] \subseteq [0, 1]$. -/
theorem intervalIntegral_norm_le_sqrt_mul_norm {V : Type*} [NormedAddCommGroup V]
    (v : VelocitySpace V) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ s in a..b, ‖v s‖) ≤ Real.sqrt (b - a) * ‖v‖ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  rcases (norm_nonneg v).eq_or_lt with hv0 | hv_pos
  · have hvz : v = 0 := norm_eq_zero.mp hv0.symm
    subst hvz
    have hae : ∀ᵐ s ∂volume, s ∈ uIoc a b → ‖(0 : VelocitySpace V) s‖ = 0 := by
      have h0 := (ae_restrict_iff' measurableSet_Icc).mp
        (Lp.coeFn_zero V 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
      filter_upwards [h0] with s hs hsu
      rw [uIoc_of_le hab] at hsu
      rw [hs ⟨ha.trans hsu.1.le, hsu.2.trans hb⟩, Pi.zero_apply, norm_zero]
    rw [intervalIntegral.integral_congr_ae hae]; simp
  · have hδ : 0 < b - a := sub_pos.mpr hlt
    have hsq : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr hδ
    let r : ℝ := Real.sqrt (b - a) / ‖v‖
    have hr : 0 < r := div_pos hsq hv_pos
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
    have hnorm_all : IntegrableOn (fun s ↦ ‖v s‖) (Set.Icc (0 : ℝ) 1) :=
      (integrableOn_velocity v).norm
    have hint1 : IntervalIntegrable (fun s ↦ ‖v s‖) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hnorm_all.mono_set hsub)
    have hsq_all : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
      (Lp.memLp v).integrable_norm_pow two_ne_zero
    have hint2 : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hsq_all.mono_set hsub)
    have hint2_01 : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hsq_all
    have hpt : ∀ s ∈ Set.Icc a b, ‖v s‖ ≤ (r / 2) * ‖v s‖ ^ 2 + r⁻¹ / 2 := by
      intro s _
      have hnonneg : 0 ≤ (r / 2) * (‖v s‖ - r⁻¹) ^ 2 := by positivity
      have hexp : (r / 2) * ‖v s‖ ^ 2 + r⁻¹ / 2 - ‖v s‖ = (r / 2) * (‖v s‖ - r⁻¹) ^ 2 := by
        field_simp [hr.ne']; ring
      linarith
    have hint_le := intervalIntegral.integral_mono_on hab hint1
      ((hint2.const_mul (r / 2)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add (hint2.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hmono_sq : (∫ s in a..b, ‖v s‖ ^ 2) ≤ ‖v‖ ^ 2 := by
      rw [← intervalIntegral_norm_sq_eq_norm_sq v]
      exact intervalIntegral.integral_mono_interval ha hab hb
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hint2_01
    have halg : (r / 2) * ‖v‖ ^ 2 + (b - a) * (r⁻¹ / 2) = Real.sqrt (b - a) * ‖v‖ := by
      dsimp only [r]
      have hsq2 : Real.sqrt (b - a) ^ 2 = b - a := Real.sq_sqrt hδ.le
      field_simp [hv_pos.ne', hsq.ne']
      nlinarith
    nlinarith

private lemma measurePreserving_one_sub_Icc :
    MeasurePreserving (fun s : ℝ ↦ 1 - s)
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hpre : (fun s : ℝ ↦ 1 - s) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  rwa [hpre] at hmp

/-- Time-reversed velocity field $t \mapsto -v_{1 - t}$ in $L_V^2$. -/
def reverseVelocity {V : Type*} [NormedAddCommGroup V] (v : VelocitySpace V) : VelocitySpace V :=
  (((Lp.memLp v).comp_measurePreserving measurePreserving_one_sub_Icc).neg).toLp
    (fun s ↦ -v (1 - s))

private lemma reverseVelocity_ae_eq {V : Type*} [NormedAddCommGroup V] (v : VelocitySpace V) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1),
      reverseVelocity v s = -v (1 - s) :=
  MemLp.coeFn_toLp _

private lemma reverseVelocity_reverseVelocity {V : Type*} [NormedAddCommGroup V]
    (v : VelocitySpace V) :
    reverseVelocity (reverseVelocity v) = v := by
  apply Lp.ext_iff.mpr
  have hmp := measurePreserving_one_sub_Icc.quasiMeasurePreserving
  filter_upwards [reverseVelocity_ae_eq (reverseVelocity v),
    hmp.ae (reverseVelocity_ae_eq v)] with s hs1 hs2
  have hs2' : reverseVelocity v (1 - s) = -v (1 - (1 - s)) := hs2
  rw [hs1, hs2', neg_neg, sub_sub_cancel]

/-! ### Carathéodory flow $\phi_t^v$ and endpoint $C^1$-diffeomorphism $\phi_1^v$ -/

section Flow

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
  [IsAdmissibleVelocitySpace d V]

private lemma isCaratheodoryLipschitzOn_velocity (v : VelocitySpace V) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ (v t) x) 0 1
      (fun t ↦ velocityBound d V * ‖v t‖) :=
  ⟨zero_le_one, ((integrableOn_velocity v).norm).const_mul _,
    Eventually.of_forall fun _ ↦ mul_nonneg (velocityBound_nonneg d V) (norm_nonneg _),
    fun x ↦ (velocityEvalCLM d V x).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable v),
    (velocityEvalCLM d V 0).integrable_comp (integrableOn_velocity v),
    Eventually.of_forall fun t x y ↦ norm_velocity_sub_le (v t) x y⟩

/-- Flow $\phi_t^v(x)$ on `EuclideanSpace ℝ (Fin d)` solving
$\partial_t \phi_t^v = v_t \circ \phi_t^v$ with $\phi_0^v = \mathrm{id}$. -/
def velocityFlow (v : VelocitySpace V) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (isCaratheodoryLipschitzOn_velocity v).forwardSol x t

@[simp]
theorem velocityFlow_zero (v : VelocitySpace V) (x : EuclideanSpace ℝ (Fin d)) :
    velocityFlow v 0 x = x :=
  (isCaratheodoryLipschitzOn_velocity v).forwardSol_initial x

/-- Time continuity of $t \mapsto \phi_t^v(x)$ on $[0, 1]$. -/
theorem continuousOn_velocityFlow_time (v : VelocitySpace V) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t ↦ velocityFlow v t x) (Set.Icc (0 : ℝ) 1) :=
  (isCaratheodoryLipschitzOn_velocity v).continuousOn_forwardSol x

/-- Duhamel / integral-equation representation $\phi_t^v(x) = x + \int_0^t v_s(\phi_s^v(x)) \, ds$
for $t \in [0, 1]$. -/
theorem velocityFlow_eq_add_intervalIntegral (v : VelocitySpace V)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      velocityFlow v t x = x + ∫ s in (0 : ℝ)..t, (v s) (velocityFlow v s x) :=
  (isCaratheodoryLipschitzOn_velocity v).forwardSol_eq_add_intervalIntegral x

/-- Almost-everywhere time derivative $\partial_t \phi_t^v(x) = v_t(\phi_t^v(x))$ on $[0, 1]$. -/
theorem ae_hasDerivAt_velocityFlow (v : VelocitySpace V) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1),
      HasDerivAt (fun s ↦ velocityFlow v s x) ((v t) (velocityFlow v t x)) t :=
  (isCaratheodoryLipschitzOn_velocity v).ae_hasDerivAt_forwardSol x

private lemma intervalIntegral_bound_le (v : VelocitySpace V) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, velocityBound d V * ‖v s‖) ≤ velocityBound d V * ‖v‖ := by
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((intervalIntegral_norm_le_sqrt_mul_norm v le_rfl ht.1 ht.2).trans
      (mul_le_of_le_one_left (norm_nonneg v) (Real.sqrt_le_one.mpr (by linarith [ht.2]))))
    (velocityBound_nonneg d V)

/-- Spatial Lipschitz bound $\|\phi_t^v(x) - \phi_t^v(y)\| \le e^{C \|v\|} \|x - y\|$ on
$[0, 1]$. -/
theorem norm_velocityFlow_sub_le (v : VelocitySpace V) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖velocityFlow v t x - velocityFlow v t y‖ ≤
      Real.exp (velocityBound d V * ‖v‖) * ‖x - y‖ := by
  have hc := isCaratheodoryLipschitzOn_velocity v
  have hb := ODE.norm_sub_le_of_eq_add_intervalIntegral hc
    (continuousOn_velocityFlow_time v x) (continuousOn_velocityFlow_time v y)
    (hc.integrableOn_comp (continuousOn_velocityFlow_time v y))
    (fun r hr ↦ by rw [velocityFlow_zero]; exact velocityFlow_eq_add_intervalIntegral v x r hr)
    (fun r hr ↦ by rw [velocityFlow_zero]; exact velocityFlow_eq_add_intervalIntegral v y r hr)
    t ht
  simp only [velocityFlow_zero, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero] at hb
  calc ‖velocityFlow v t x - velocityFlow v t y‖
      ≤ ‖x - y‖ * Real.exp (∫ s in (0 : ℝ)..t, velocityBound d V * ‖v s‖) := hb
    _ ≤ ‖x - y‖ * Real.exp (velocityBound d V * ‖v‖) := by
        gcongr; exact intervalIntegral_bound_le v ht
    _ = Real.exp (velocityBound d V * ‖v‖) * ‖x - y‖ := mul_comm _ _

private lemma continuous_fderiv_eval :
    Continuous (fun p : V × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (p.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C := velocityBound d V
  let M := C + C * ‖p₀.1‖ + 1
  have hM : 0 < M := by dsimp [M, C]; positivity [velocityBound_nonneg d V]
  refine ⟨ε / M, div_pos hε hM, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  rw [dist_eq_norm] at hp ⊢
  have hsplit : fderiv ℝ (p.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p.2 -
      fderiv ℝ (p₀.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p₀.2 =
      velocityFDerivCLM d V p.2 (p.1 - p₀.1) +
        (fderiv ℝ (p₀.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p.2 -
          fderiv ℝ (p₀.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p₀.2) := by
    rw [map_sub, velocityFDerivCLM_apply, velocityFDerivCLM_apply]; abel
  rw [hsplit]
  calc ‖velocityFDerivCLM d V p.2 (p.1 - p₀.1) +
          (fderiv ℝ (p₀.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p.2 -
            fderiv ℝ (p₀.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p₀.2)‖
      ≤ ‖velocityFDerivCLM d V p.2 (p.1 - p₀.1)‖ +
          ‖fderiv ℝ (p₀.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p.2 -
            fderiv ℝ (p₀.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p₀.2‖ :=
        norm_add_le _ _
    _ ≤ C * ‖p.1 - p₀.1‖ + C * ‖p₀.1‖ * ‖p.2 - p₀.2‖ := by
        gcongr
        · exact norm_velocity_fderiv_le (p.1 - p₀.1) p.2
        · exact norm_velocity_fderiv_sub_le p₀.1 p.2 p₀.2
    _ ≤ C * (ε / M) + C * ‖p₀.1‖ * (ε / M) := by
        have hC : 0 ≤ C := velocityBound_nonneg d V
        gcongr
        · exact hp.1.le
        · exact hp.2.le
    _ = (C + C * ‖p₀.1‖) * (ε / M) := by ring
    _ < M * (ε / M) := by
        refine mul_lt_mul_of_pos_right ?_ (div_pos hε hM)
        dsimp [M]; linarith
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma aestronglyMeasurable_fderiv_along_flow (v : VelocitySpace V)
    (x : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun s ↦ fderiv ℝ (v s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (velocityFlow v s x))
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  continuous_fderiv_eval.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable v).prodMk
      ((continuousOn_velocityFlow_time v x).aestronglyMeasurable measurableSet_Icc))

private lemma isCaratheodoryLipschitzOn_fderiv_flow (v : VelocitySpace V)
    (x : EuclideanSpace ℝ (Fin d)) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s (J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ↦
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
            (fderiv ℝ (v s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (velocityFlow v s x))) J)
      0 1
      (fun s ↦ ‖(ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
          (fderiv ℝ (v s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (velocityFlow v s x))‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A : ℝ → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := fun s ↦
    (ContinuousLinearMap.compL ℝ E E E) (fderiv ℝ (v s : E → E) (velocityFlow v s x))
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc (0 : ℝ) 1)) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fderiv_along_flow v x)
  have hA_norm : IntegrableOn (fun s ↦ ‖A s‖) (Icc (0 : ℝ) 1) := by
    refine (((integrableOn_velocity v).norm).const_mul (velocityBound d V)).mono'
      hA_meas.norm (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (velocityBound_nonneg d V) (norm_nonneg _)) fun J ↦ ?_
    exact ((fderiv ℝ (v s : E → E) (velocityFlow v s x)).opNorm_comp_le J).trans
      (mul_le_mul_of_nonneg_right (norm_velocity_fderiv_le (v s) _) (norm_nonneg J))
  have hlin := ODE.isCaratheodoryLipschitzOn_linear zero_le_one hA_meas hA_norm
    (integrableOn_zero (s := Icc (0 : ℝ) 1))
  simpa only [add_zero] using hlin

/-- Spatial Fréchet derivative $d_x \phi_t^v$ solving the linearized variational ODE along
$\phi_t^v(x)$. -/
def velocityFlowFDeriv (v : VelocitySpace V) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (isCaratheodoryLipschitzOn_fderiv_flow v x).forwardSol
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) t

@[simp]
theorem velocityFlowFDeriv_zero (v : VelocitySpace V) (x : EuclideanSpace ℝ (Fin d)) :
    velocityFlowFDeriv v 0 x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
  (isCaratheodoryLipschitzOn_fderiv_flow v x).forwardSol_initial _

/-- Time continuity of $t \mapsto d_x \phi_t^v$ on $[0, 1]$. -/
theorem continuousOn_velocityFlowFDeriv_time (v : VelocitySpace V)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t ↦ velocityFlowFDeriv v t x) (Set.Icc (0 : ℝ) 1) :=
  (isCaratheodoryLipschitzOn_fderiv_flow v x).continuousOn_forwardSol _

/-- Integral-equation representation of $d_x \phi_t^v$ on $[0, 1]$. -/
theorem velocityFlowFDeriv_eq_add_intervalIntegral (v : VelocitySpace V)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      velocityFlowFDeriv v t x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          ∫ s in (0 : ℝ)..t,
            (fderiv ℝ (v s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (velocityFlow v s x)).comp (velocityFlowFDeriv v s x) :=
  (isCaratheodoryLipschitzOn_fderiv_flow v x).forwardSol_eq_add_intervalIntegral _

/-- Operator-norm bound $\|d_x \phi_t^v\| \le e^{C \|v\|}$ on $[0, 1]$. -/
theorem norm_velocityFlowFDeriv_le (v : VelocitySpace V) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖velocityFlowFDeriv v t x‖ ≤ Real.exp (velocityBound d V * ‖v‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hk_int : IntegrableOn (fun s ↦ velocityBound d V * ‖v s‖) (Icc (0 : ℝ) 1) :=
    ((integrableOn_velocity v).norm).const_mul _
  have hle : ∀ r ∈ Icc (0 : ℝ) 1, ‖velocityFlowFDeriv v r x‖ ≤
      1 + ∫ s in (0 : ℝ)..r, (velocityBound d V * ‖v s‖) * ‖velocityFlowFDeriv v s x‖ := by
    intro r hr
    rw [velocityFlowFDeriv_eq_add_intervalIntegral v x r hr]
    refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1
      (Eventually.of_forall fun s _ ↦ ?_)
      (intervalIntegrable_mul_continuousOn hk_int
        (continuousOn_velocityFlowFDeriv_time v x).norm hr)
    exact ((fderiv ℝ (v s : E → E) (velocityFlow v s x)).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (norm_velocity_fderiv_le (v s) _) (norm_nonneg _))
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (continuousOn_velocityFlowFDeriv_time v x).norm hk_int
    (Eventually.of_forall fun _ ↦ mul_nonneg (velocityBound_nonneg d V) (norm_nonneg _)) hle t ht
  rw [one_mul] at hgr
  exact hgr.trans (Real.exp_le_exp.mpr (intervalIntegral_bound_le v ht))

/-- Spatial Lipschitz bound on $x \mapsto d_x \phi_t^v$ for $t \in [0, 1]$. -/
theorem norm_velocityFlowFDeriv_sub_le (v : VelocitySpace V) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖velocityFlowFDeriv v t x - velocityFlowFDeriv v t y‖ ≤
      (velocityBound d V * ‖v‖ * Real.exp (3 * (velocityBound d V * ‖v‖))) * ‖x - y‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let L := Real.exp (velocityBound d V * ‖v‖)
  let C := velocityBound d V
  have hk_int : IntegrableOn (fun s ↦ C * ‖v s‖) (Icc (0 : ℝ) 1) :=
    ((integrableOn_velocity v).norm).const_mul C
  have hcont_diff : ContinuousOn (fun r ↦ ‖velocityFlowFDeriv v r x - velocityFlowFDeriv v r y‖)
      (Icc (0 : ℝ) 1) :=
    ((continuousOn_velocityFlowFDeriv_time v x).sub (continuousOn_velocityFlowFDeriv_time v y)).norm
  have hle : ∀ r ∈ Icc (0 : ℝ) 1, ‖velocityFlowFDeriv v r x - velocityFlowFDeriv v r y‖ ≤
      (C * ‖v‖ * L ^ 2 * ‖x - y‖) +
        ∫ s in (0 : ℝ)..r, (C * ‖v s‖) * ‖velocityFlowFDeriv v s x - velocityFlowFDeriv v s y‖ := by
    intro r hr
    have hcx := isCaratheodoryLipschitzOn_fderiv_flow v x
    have hcy := isCaratheodoryLipschitzOn_fderiv_flow v y
    have hix : IntervalIntegrable
        (fun s ↦ (fderiv ℝ (v s : E → E) (velocityFlow v s x)).comp (velocityFlowFDeriv v s x))
        volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hcx.integrableOn_comp (continuousOn_velocityFlowFDeriv_time v x)).mono_set
          (Icc_subset_Icc_right hr.2))
    have hiy : IntervalIntegrable
        (fun s ↦ (fderiv ℝ (v s : E → E) (velocityFlow v s y)).comp (velocityFlowFDeriv v s y))
        volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hcy.integrableOn_comp (continuousOn_velocityFlowFDeriv_time v y)).mono_set
          (Icc_subset_Icc_right hr.2))
    have hsub_eq : velocityFlowFDeriv v r x - velocityFlowFDeriv v r y =
        ∫ s in (0 : ℝ)..r,
          ((fderiv ℝ (v s : E → E) (velocityFlow v s x)).comp (velocityFlowFDeriv v s x) -
            (fderiv ℝ (v s : E → E) (velocityFlow v s y)).comp (velocityFlowFDeriv v s y)) := by
      rw [velocityFlowFDeriv_eq_add_intervalIntegral v x r hr,
        velocityFlowFDeriv_eq_add_intervalIntegral v y r hr, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub hix hiy]
    have hint_gr := intervalIntegrable_mul_continuousOn hk_int hcont_diff hr
    have hint_rem : IntervalIntegrable
        (fun s ↦ (C * ‖v s‖) * (L ^ 2 * ‖x - y‖)) volume 0 r :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hk_int.mono_set (Icc_subset_Icc_right hr.2))).mul_const _
    rw [hsub_eq]
    have hpt : ∀ᵐ s ∂volume, s ∈ Ioc 0 r →
        ‖(fderiv ℝ (v s : E → E) (velocityFlow v s x)).comp (velocityFlowFDeriv v s x) -
          (fderiv ℝ (v s : E → E) (velocityFlow v s y)).comp (velocityFlowFDeriv v s y)‖ ≤
          (C * ‖v s‖) * (L ^ 2 * ‖x - y‖) +
            (C * ‖v s‖) * ‖velocityFlowFDeriv v s x - velocityFlowFDeriv v s y‖ := by
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hr.2⟩
      let Ax := fderiv ℝ (v s : E → E) (velocityFlow v s x)
      let Ay := fderiv ℝ (v s : E → E) (velocityFlow v s y)
      let Jx := velocityFlowFDeriv v s x
      let Jy := velocityFlowFDeriv v s y
      have hsplit : Ax.comp Jx - Ay.comp Jy = (Ax - Ay).comp Jy + Ax.comp (Jx - Jy) := by
        ext z; simp
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have hC0 : 0 ≤ C * ‖v s‖ := mul_nonneg (velocityBound_nonneg d V) (norm_nonneg _)
        calc ‖(Ax - Ay).comp Jy‖ ≤ ‖Ax - Ay‖ * ‖Jy‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (C * ‖v s‖ * ‖velocityFlow v s x - velocityFlow v s y‖) * L :=
              mul_le_mul (norm_velocity_fderiv_sub_le (v s) _ _)
                (norm_velocityFlowFDeriv_le v hs01 y) (norm_nonneg _)
                (mul_nonneg hC0 (norm_nonneg _))
          _ ≤ (C * ‖v s‖ * (L * ‖x - y‖)) * L := by
              have hL0 : 0 ≤ L := Real.exp_nonneg _
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_velocityFlow_sub_le v hs01 x y) hC0) hL0
          _ = (C * ‖v s‖) * (L ^ 2 * ‖x - y‖) := by ring
      · exact (Ax.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_right (norm_velocity_fderiv_le (v s) _) (norm_nonneg _))
    calc ‖∫ s in (0 : ℝ)..r,
            ((fderiv ℝ (v s : E → E) (velocityFlow v s x)).comp (velocityFlowFDeriv v s x) -
              (fderiv ℝ (v s : E → E) (velocityFlow v s y)).comp (velocityFlowFDeriv v s y))‖
        ≤ ∫ s in (0 : ℝ)..r,
            ((C * ‖v s‖) * (L ^ 2 * ‖x - y‖) +
              (C * ‖v s‖) * ‖velocityFlowFDeriv v s x - velocityFlowFDeriv v s y‖) :=
          intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt (hint_rem.add hint_gr)
      _ = (∫ s in (0 : ℝ)..r, C * ‖v s‖) * (L ^ 2 * ‖x - y‖) +
            ∫ s in (0 : ℝ)..r, (C * ‖v s‖) *
              ‖velocityFlowFDeriv v s x - velocityFlowFDeriv v s y‖ := by
          rw [intervalIntegral.integral_add hint_rem hint_gr, intervalIntegral.integral_mul_const]
      _ ≤ (C * ‖v‖) * (L ^ 2 * ‖x - y‖) +
            ∫ s in (0 : ℝ)..r, (C * ‖v s‖) *
              ‖velocityFlowFDeriv v s x - velocityFlowFDeriv v s y‖ := by
          gcongr; exact intervalIntegral_bound_le v hr
      _ = (C * ‖v‖ * L ^ 2 * ‖x - y‖) +
            ∫ s in (0 : ℝ)..r, (C * ‖v s‖) *
              ‖velocityFlowFDeriv v s x - velocityFlowFDeriv v s y‖ := by ring
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hcont_diff hk_int
    (Eventually.of_forall fun _ ↦ mul_nonneg (velocityBound_nonneg d V) (norm_nonneg _)) hle t ht
  calc ‖velocityFlowFDeriv v t x - velocityFlowFDeriv v t y‖
      ≤ (C * ‖v‖ * L ^ 2 * ‖x - y‖) * Real.exp (∫ s in (0 : ℝ)..t, C * ‖v s‖) := hgr
    _ ≤ (C * ‖v‖ * L ^ 2 * ‖x - y‖) * L := by
        have hpos : 0 ≤ C * ‖v‖ * L ^ 2 * ‖x - y‖ := by
          dsimp [C, L]; positivity [velocityBound_nonneg d V]
        gcongr; exact Real.exp_le_exp.mpr (intervalIntegral_bound_le v ht)
    _ = (C * ‖v‖ * Real.exp (3 * (C * ‖v‖))) * ‖x - y‖ := by
        dsimp [L]
        have hexp : Real.exp (C * ‖v‖) ^ 2 * Real.exp (C * ‖v‖) = Real.exp (3 * (C * ‖v‖)) := by
          rw [sq, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (C * ‖v‖ * Real.exp (C * ‖v‖) ^ 2 * ‖x - y‖) * Real.exp (C * ‖v‖)
            = C * ‖v‖ * (Real.exp (C * ‖v‖) ^ 2 * Real.exp (C * ‖v‖)) * ‖x - y‖ := by ring
          _ = (C * ‖v‖ * Real.exp (3 * (C * ‖v‖))) * ‖x - y‖ := by rw [hexp]

/-- Spatial Fréchet differentiability of `x ↦ velocityFlow v t x` for every `t ∈ [0, 1]`. -/
theorem hasFDerivAt_velocityFlow (v : VelocitySpace V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z ↦ velocityFlow v t z) (velocityFlowFDeriv v t x) x := by
  let E := EuclideanSpace ℝ (Fin d)
  let C := velocityBound d V
  let L := Real.exp (C * ‖v‖)
  have hk_int : IntegrableOn (fun s ↦ C * ‖v s‖) (Icc (0 : ℝ) 1) :=
    ((integrableOn_velocity v).norm).const_mul C
  have hrem_bound : ∀ h : E,
      ‖velocityFlow v t (x + h) - velocityFlow v t x - velocityFlowFDeriv v t x h‖ ≤
        (C * ‖v‖ * Real.exp (3 * (C * ‖v‖))) * ‖h‖ ^ 2 := by
    intro h
    let rem : ℝ → E := fun r ↦
      velocityFlow v r (x + h) - velocityFlow v r x - velocityFlowFDeriv v r x h
    have hrem_cont : ContinuousOn (fun r ↦ ‖rem r‖) (Icc (0 : ℝ) 1) :=
      (((continuousOn_velocityFlow_time v (x + h)).sub (continuousOn_velocityFlow_time v x)).sub
        (((ContinuousLinearMap.apply ℝ E h).continuous).comp_continuousOn
          (continuousOn_velocityFlowFDeriv_time v x))).norm
    have hle : ∀ r ∈ Icc (0 : ℝ) 1,
        ‖rem r‖ ≤ (C * ‖v‖ * L ^ 2 * ‖h‖ ^ 2) + ∫ s in (0 : ℝ)..r, (C * ‖v s‖) * ‖rem s‖ := by
      intro r hr
      have hc := isCaratheodoryLipschitzOn_velocity v
      have hcj := isCaratheodoryLipschitzOn_fderiv_flow v x
      have hi1 : IntervalIntegrable (fun s ↦ (v s) (velocityFlow v s (x + h))) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hc.integrableOn_comp (continuousOn_velocityFlow_time v (x + h))).mono_set
            (Icc_subset_Icc_right hr.2))
      have hi2 : IntervalIntegrable (fun s ↦ (v s) (velocityFlow v s x)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hc.integrableOn_comp (continuousOn_velocityFlow_time v x)).mono_set
            (Icc_subset_Icc_right hr.2))
      have hJ_all := hcj.integrableOn_comp (continuousOn_velocityFlowFDeriv_time v x)
      have hiJ : IntervalIntegrable
          (fun s ↦ (fderiv ℝ (v s : E → E) (velocityFlow v s x)).comp (velocityFlowFDeriv v s x))
          volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hJ_all.mono_set (Icc_subset_Icc_right hr.2))
      have hJh : velocityFlowFDeriv v r x h = h + ∫ s in (0 : ℝ)..r,
          fderiv ℝ (v s : E → E) (velocityFlow v s x) (velocityFlowFDeriv v s x h) := by
        have happ := congrArg (fun T : E →L[ℝ] E ↦ T h)
          (velocityFlowFDeriv_eq_add_intervalIntegral v x r hr)
        change velocityFlowFDeriv v r x h = h + (∫ s in (0 : ℝ)..r,
          (fderiv ℝ (v s : E → E) (velocityFlow v s x)).comp (velocityFlowFDeriv v s x)) h at happ
        rw [happ]
        congr 1
        exact ((ContinuousLinearMap.apply ℝ E h).intervalIntegral_comp_comm hiJ).symm
      have hJh_all : IntegrableOn
          (fun s ↦ fderiv ℝ (v s : E → E) (velocityFlow v s x) (velocityFlowFDeriv v s x h))
          (Icc (0 : ℝ) 1) :=
        (ContinuousLinearMap.apply ℝ E h).integrable_comp hJ_all
      have hiJh : IntervalIntegrable
          (fun s ↦ fderiv ℝ (v s : E → E) (velocityFlow v s x) (velocityFlowFDeriv v s x h))
          volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hJh_all.mono_set (Icc_subset_Icc_right hr.2))
      have hrem_eq : rem r = ∫ s in (0 : ℝ)..r,
          ((v s) (velocityFlow v s (x + h)) - (v s) (velocityFlow v s x) -
            fderiv ℝ (v s : E → E) (velocityFlow v s x) (velocityFlowFDeriv v s x h)) := by
        dsimp only [rem]
        rw [velocityFlow_eq_add_intervalIntegral v (x + h) r hr,
          velocityFlow_eq_add_intervalIntegral v x r hr, hJh]
        have hcancel : (x + h + ∫ s in (0 : ℝ)..r, (v s) (velocityFlow v s (x + h))) -
            (x + ∫ s in (0 : ℝ)..r, (v s) (velocityFlow v s x)) -
            (h + ∫ s in (0 : ℝ)..r,
              fderiv ℝ (v s : E → E) (velocityFlow v s x) (velocityFlowFDeriv v s x h)) =
            (∫ s in (0 : ℝ)..r, (v s) (velocityFlow v s (x + h))) -
              (∫ s in (0 : ℝ)..r, (v s) (velocityFlow v s x)) -
              (∫ s in (0 : ℝ)..r,
                fderiv ℝ (v s : E → E) (velocityFlow v s x) (velocityFlowFDeriv v s x h)) := by
          abel
        rw [hcancel, ← intervalIntegral.integral_sub hi1 hi2,
          ← intervalIntegral.integral_sub (hi1.sub hi2) hiJh]
      have hint_gr := intervalIntegrable_mul_continuousOn hk_int hrem_cont hr
      have hint_q : IntervalIntegrable (fun s ↦ (C * ‖v s‖) * (L ^ 2 * ‖h‖ ^ 2)) volume 0 r :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hk_int.mono_set (Icc_subset_Icc_right hr.2))).mul_const _
      have hpt : ∀ᵐ s ∂volume, s ∈ Ioc 0 r →
          ‖(v s) (velocityFlow v s (x + h)) - (v s) (velocityFlow v s x) -
            fderiv ℝ (v s : E → E) (velocityFlow v s x) (velocityFlowFDeriv v s x h)‖ ≤
            (C * ‖v s‖) * (L ^ 2 * ‖h‖ ^ 2) + (C * ‖v s‖) * ‖rem s‖ := by
        refine Eventually.of_forall fun s hs ↦ ?_
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hr.2⟩
        let y := velocityFlow v s x
        let k := velocityFlow v s (x + h) - velocityFlow v s x
        have hyk : velocityFlow v s (x + h) = y + k := by dsimp [y, k]; abel
        have hsplit : (v s) (velocityFlow v s (x + h)) - (v s) y -
            fderiv ℝ (v s : E → E) y (velocityFlowFDeriv v s x h) =
            ((v s) (y + k) - (v s) y - fderiv ℝ (v s : E → E) y k) +
              fderiv ℝ (v s : E → E) y (rem s) := by
          rw [hyk]
          dsimp only [rem, y, k]
          simp only [map_sub]; abel
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · calc ‖(v s) (y + k) - (v s) y - fderiv ℝ (v s : E → E) y k‖
              ≤ C * ‖v s‖ * ‖k‖ ^ 2 := norm_velocity_taylor_rem_le (v s) y k
            _ ≤ C * ‖v s‖ * (L * ‖h‖) ^ 2 := by
                have hC0 : 0 ≤ C * ‖v s‖ := mul_nonneg (velocityBound_nonneg d V) (norm_nonneg _)
                have hk_le : ‖k‖ ≤ L * ‖h‖ := by
                  simpa only [add_sub_cancel_left] using norm_velocityFlow_sub_le v hs01 (x + h) x
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hk_le 2) hC0
            _ = (C * ‖v s‖) * (L ^ 2 * ‖h‖ ^ 2) := by ring
        · exact ((fderiv ℝ (v s : E → E) y).le_opNorm (rem s)).trans
            (mul_le_mul_of_nonneg_right (norm_velocity_fderiv_le (v s) y) (norm_nonneg _))
      rw [hrem_eq]
      calc ‖∫ s in (0 : ℝ)..r,
              ((v s) (velocityFlow v s (x + h)) - (v s) (velocityFlow v s x) -
                fderiv ℝ (v s : E → E) (velocityFlow v s x) (velocityFlowFDeriv v s x h))‖
          ≤ ∫ s in (0 : ℝ)..r,
              ((C * ‖v s‖) * (L ^ 2 * ‖h‖ ^ 2) + (C * ‖v s‖) * ‖rem s‖) :=
            intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt (hint_q.add hint_gr)
        _ = (∫ s in (0 : ℝ)..r, C * ‖v s‖) * (L ^ 2 * ‖h‖ ^ 2) +
              ∫ s in (0 : ℝ)..r, (C * ‖v s‖) * ‖rem s‖ := by
            rw [intervalIntegral.integral_add hint_q hint_gr, intervalIntegral.integral_mul_const]
        _ ≤ (C * ‖v‖) * (L ^ 2 * ‖h‖ ^ 2) + ∫ s in (0 : ℝ)..r, (C * ‖v s‖) * ‖rem s‖ := by
            gcongr; exact intervalIntegral_bound_le v hr
        _ = (C * ‖v‖ * L ^ 2 * ‖h‖ ^ 2) + ∫ s in (0 : ℝ)..r, (C * ‖v s‖) * ‖rem s‖ := by ring
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hrem_cont hk_int
      (Eventually.of_forall fun _ ↦ mul_nonneg (velocityBound_nonneg d V) (norm_nonneg _)) hle t ht
    calc ‖rem t‖
        ≤ (C * ‖v‖ * L ^ 2 * ‖h‖ ^ 2) * Real.exp (∫ s in (0 : ℝ)..t, C * ‖v s‖) := hgr
      _ ≤ (C * ‖v‖ * L ^ 2 * ‖h‖ ^ 2) * L := by
          have hpos : 0 ≤ C * ‖v‖ * L ^ 2 * ‖h‖ ^ 2 := by
            dsimp [C, L]; positivity [velocityBound_nonneg d V]
          gcongr; exact Real.exp_le_exp.mpr (intervalIntegral_bound_le v ht)
      _ = (C * ‖v‖ * Real.exp (3 * (C * ‖v‖))) * ‖h‖ ^ 2 := by
          dsimp [L]
          have hexp : Real.exp (C * ‖v‖) ^ 2 * Real.exp (C * ‖v‖) = Real.exp (3 * (C * ‖v‖)) := by
            rw [sq, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc (C * ‖v‖ * Real.exp (C * ‖v‖) ^ 2 * ‖h‖ ^ 2) * Real.exp (C * ‖v‖)
              = C * ‖v‖ * (Real.exp (C * ‖v‖) ^ 2 * Real.exp (C * ‖v‖)) * ‖h‖ ^ 2 := by ring
            _ = (C * ‖v‖ * Real.exp (3 * (C * ‖v‖))) * ‖h‖ ^ 2 := by rw [hexp]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  let K := C * ‖v‖ * Real.exp (3 * (C * ‖v‖)) + 1
  have hK : 0 < K := by dsimp [K, C]; positivity [velocityBound_nonneg d V]
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hε hK)] with h hh
  rw [mem_ball_zero_iff] at hh
  calc ‖velocityFlow v t (x + h) - velocityFlow v t x - velocityFlowFDeriv v t x h‖
      ≤ (C * ‖v‖ * Real.exp (3 * (C * ‖v‖))) * ‖h‖ ^ 2 := hrem_bound h
    _ ≤ K * ‖h‖ ^ 2 := by
        have hleK : C * ‖v‖ * Real.exp (3 * (C * ‖v‖)) ≤ K := by dsimp [K]; linarith
        exact mul_le_mul_of_nonneg_right hleK (sq_nonneg _)
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ (K * (ε / K)) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.le hK.le) (norm_nonneg h)
    _ = ε * ‖h‖ := by rw [mul_div_cancel₀ ε hK.ne']

/-- Spatial $C^1$ regularity of `x ↦ velocityFlow v t x` for every `t ∈ [0, 1]`. -/
theorem contDiff_velocityFlow_space (v : VelocitySpace V) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (fun z ↦ velocityFlow v t z) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_velocityFlow v ht z).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (fun z ↦ velocityFlow v t z) = fun z ↦ velocityFlowFDeriv v t z :=
    funext fun z ↦ (hasFDerivAt_velocityFlow v ht z).fderiv
  rw [hfeq]
  let K := velocityBound d V * ‖v‖ * Real.exp (3 * (velocityBound d V * ‖v‖))
  have hK : 0 ≤ K := by dsimp [K]; positivity [velocityBound_nonneg d V]
  exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK]
    exact norm_velocityFlowFDeriv_sub_le v ht x y).continuous

private lemma velocityFlow_reverseVelocity_comp (v : VelocitySpace V)
    (x : EuclideanSpace ℝ (Fin d)) :
    velocityFlow (reverseVelocity v) 1 (velocityFlow v 1 x) = x := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ velocityFlow v (1 - t) x
  have hmap : MapsTo (fun t : ℝ ↦ 1 - t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    (continuousOn_velocityFlow_time v x).comp (continuous_const.sub continuous_id).continuousOn hmap
  have hsol : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t = velocityFlow v 1 x + ∫ s in (0 : ℝ)..t, (reverseVelocity v s) (γ s) := by
    intro t ht
    have hae_oc : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
        (reverseVelocity v s) (γ s) = -(v (1 - s)) (velocityFlow v (1 - s) x) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (reverseVelocity_ae_eq v)]
        with s hs hsu
      rw [uIoc_of_le ht.1] at hsu
      rw [hs ⟨hsu.1.le, hsu.2.trans ht.2⟩, velocity_neg_apply]
    rw [intervalIntegral.integral_congr_ae hae_oc, intervalIntegral.integral_neg]
    have hcomp : (∫ s in (0 : ℝ)..t, (v (1 - s)) (velocityFlow v (1 - s) x)) =
        ∫ r in (1 - t)..1, (v r) (velocityFlow v r x) := by
      simpa only [sub_zero] using
        intervalIntegral.integral_comp_sub_left
          (fun r ↦ (v r) (velocityFlow v r x)) 1 (a := 0) (b := t)
    rw [hcomp]
    have h_int_all := (isCaratheodoryLipschitzOn_velocity v).integrableOn_comp
      (continuousOn_velocityFlow_time v x)
    have hi_left : IntervalIntegrable (fun r ↦ (v r) (velocityFlow v r x)) volume 0 (1 - t) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [ht.2])).mpr
        (h_int_all.mono_set (Icc_subset_Icc le_rfl (by linarith [ht.1])))
    have hi_right : IntervalIntegrable (fun r ↦ (v r) (velocityFlow v r x)) volume (1 - t) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [ht.1])).mpr
        (h_int_all.mono_set (Icc_subset_Icc (by linarith [ht.2]) le_rfl))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi_left hi_right
    have h1 := velocityFlow_eq_add_intervalIntegral v x 1 ⟨zero_le_one, le_rfl⟩
    have h1t := velocityFlow_eq_add_intervalIntegral v x (1 - t) (hmap ht)
    dsimp only [γ]
    rw [h1t, h1, ← hadj]; abel
  have hc_rev := isCaratheodoryLipschitzOn_velocity (reverseVelocity v)
  have heq := hc_rev.eqOn_forwardSol_of_eq_add_intervalIntegral
    hγ_cont hsol ⟨zero_le_one, le_rfl⟩
  change γ 1 = velocityFlow (reverseVelocity v) 1 (velocityFlow v 1 x) at heq
  rw [← heq]
  simp [γ]

/-- Endpoint $C^1$-diffeomorphism $\phi_1^v$ of `EuclideanSpace ℝ (Fin d)` generated by
`v : VelocitySpace V`. -/
def flowEndpointDiffeomorph (v : VelocitySpace V) :
    Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1 where
  toFun x := velocityFlow v 1 x
  invFun y := velocityFlow (reverseVelocity v) 1 y
  left_inv x := velocityFlow_reverseVelocity_comp v x
  right_inv y := by
    have h := velocityFlow_reverseVelocity_comp (reverseVelocity v) y
    rwa [reverseVelocity_reverseVelocity] at h
  contMDiff_toFun :=
    contMDiff_iff_contDiff.mpr (contDiff_velocityFlow_space v ⟨zero_le_one, le_rfl⟩)
  contMDiff_invFun :=
    contMDiff_iff_contDiff.mpr
      (contDiff_velocityFlow_space (reverseVelocity v) ⟨zero_le_one, le_rfl⟩)

@[simp]
theorem flowEndpointDiffeomorph_apply (v : VelocitySpace V) (x : EuclideanSpace ℝ (Fin d)) :
    flowEndpointDiffeomorph v x = velocityFlow v 1 x := by rfl

@[simp]
theorem fderiv_flowEndpointDiffeomorph (v : VelocitySpace V) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (flowEndpointDiffeomorph v) x = velocityFlowFDeriv v 1 x :=
  (hasFDerivAt_velocityFlow v ⟨zero_le_one, le_rfl⟩ x).fderiv

end Flow

end
end Papers.arxiv_2103_12441
