module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.Defs

/-!
# Camera Pose Geometry, Welsch-L1 Location Objective, and LUD-to-ShapeFit Reduction

This module formalizes the geometric invariances, robust loss properties, constrained location
optimization objective, and LUD-to-ShapeFit projection reduction of the Cycle-Sync framework for
global 3D camera pose estimation:

1. **Camera Pose Geometry and Gauge Invariances**: unit-norm property and global positive-scale +
   translation gauge invariance of `groundTruthDir`, together with $\mathrm{SO}(3)$ closure and
   right-multiplication global rotation gauge invariance of `relativeRotation`.
2. **Exponential-$L_1$ Loss, Location Optimization Objective, and LUD-to-ShapeFit Reduction**:
   analytic properties and difference-quotient bounds at $x = 0$ for `welschL1Loss`
   ($\rho(x) = 1 - \exp(-a|x|)$), symmetric edge residuals `symEdgeResidual`, the constrained
   location objective `locationObjective` over `IsFeasibleLocationState` ($\alpha_{ij} \ge 1$ and
   $\sum_i t_i = 0$), zero objective attainment at ground truth, and the exact projection
   reduction of Least Unsquared Deviations (LUD) to the ShapeFit objective $\|u\| \sin \theta$.

## Main declarations

- `Papers.arxiv_2511_02329.norm_groundTruthDir_of_ne`,
  `Papers.arxiv_2511_02329.groundTruthDir_scale_add_invariant`,
  `Papers.arxiv_2511_02329.relativeRotation_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2511_02329.relativeRotation_right_gauge_invariant`
- `Papers.arxiv_2511_02329.welschL1Loss_zero`,
  `Papers.arxiv_2511_02329.welschL1Loss_neg`,
  `Papers.arxiv_2511_02329.welschL1Loss_nonneg`,
  `Papers.arxiv_2511_02329.welschL1Loss_lt_one`,
  `Papers.arxiv_2511_02329.welschL1Loss_strictMono_abs`,
  `Papers.arxiv_2511_02329.welschL1Loss_mono_abs`,
  `Papers.arxiv_2511_02329.welschL1Loss_eq_zero_iff`,
  `Papers.arxiv_2511_02329.welschL1Loss_sub_zero_div_le`,
  `Papers.arxiv_2511_02329.le_welschL1Loss_sub_zero_div`,
  `Papers.arxiv_2511_02329.welschL1Loss_pos_bound`,
  `Papers.arxiv_2511_02329.welschL1Loss_neg_bound`
- `Papers.arxiv_2511_02329.edgeResidual_nonneg`,
  `Papers.arxiv_2511_02329.edgeResidual_symm`,
  `Papers.arxiv_2511_02329.symEdgeResidual`,
  `Papers.arxiv_2511_02329.symEdgeResidual_def`,
  `Papers.arxiv_2511_02329.symEdgeResidual_mk`,
  `Papers.arxiv_2511_02329.symEdgeResidual_nonneg`,
  `Papers.arxiv_2511_02329.locationObjective`,
  `Papers.arxiv_2511_02329.locationObjective_def`,
  `Papers.arxiv_2511_02329.locationObjective_nonneg`,
  `Papers.arxiv_2511_02329.isFeasibleLocationState_iff`,
  `Papers.arxiv_2511_02329.groundTruthScale_def`,
  `Papers.arxiv_2511_02329.locationObjective_groundTruth_eq_zero`
- `Papers.arxiv_2511_02329.orthProjResidual_norm_eq`,
  `Papers.arxiv_2511_02329.lud_unconstrained_min_eq_shapefit`,
  `Papers.arxiv_2511_02329.lud_constrained_min_eq_shapefit`

## Source correspondence

Formalized from `main.tex` (`arXiv:2511.02329v1`):
- Section 1 (Introduction): ground-truth relative directions $\gamma_{ij}^*$ and relative
  rotations $R_{ij}^* = R_i^* R_j^{*\top}$ up to global similarity / rotation gauges.
- Section 2.1 (New optimization formulation for location estimation): constrained location
  estimation program, LUD-to-ShapeFit projection reduction, and Welsch-$L_1$ loss
  $\rho(x) = 1 - e^{-a|x|}$ ($a = 4$).
-/

public section

namespace Papers.arxiv_2511_02329

open Real Matrix WithLp
open scoped Matrix InnerProductSpace

/-! ### 1. Camera Pose Geometry and Gauge Invariances -/

section PoseGeometry

/-- When `tStar i ≠ tStar j`, `groundTruthDir tStar i j` has unit Euclidean norm. -/
theorem norm_groundTruthDir_of_ne {V : Type*} {tStar : V → EuclideanSpace ℝ (Fin 3)}
    {i j : V} (hij : tStar i ≠ tStar j) :
    ‖groundTruthDir tStar i j‖ = 1 := by
  rw [groundTruthDir_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij))

/-- Global positive scaling and translation gauge invariance of `groundTruthDir`: transforming
every camera center `tStar k` to `c • tStar k + b` with `c > 0` leaves all pairwise unit
directions unchanged. -/
theorem groundTruthDir_scale_add_invariant {V : Type*}
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (i j : V)
    {c : ℝ} (hc : 0 < c) (b : EuclideanSpace ℝ (Fin 3)) :
    groundTruthDir (fun k ↦ c • tStar k + b) i j = groundTruthDir tStar i j := by
  rw [groundTruthDir_def, groundTruthDir_def]
  have hsub : (c • tStar i + b) - (c • tStar j + b) = c • (tStar i - tStar j) := by
    rw [add_sub_add_right_eq_sub, ← smul_sub]
  have hc_cancel : c⁻¹ * ‖tStar i - tStar j‖⁻¹ * c = ‖tStar i - tStar j‖⁻¹ := by
    field_simp [hc.ne']
  rw [hsub, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, hc_cancel]

private lemma so3_inv_coe (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((g⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  rfl

/-- Every relative rotation `relativeRotation R i j` belongs to `Matrix.specialOrthogonalGroup
(Fin 3) ℝ`. -/
theorem relativeRotation_mem_specialOrthogonalGroup {V : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : V) :
    relativeRotation R i j ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [relativeRotation_def, ← so3_inv_coe (R j)]
  exact (R i * (R j)⁻¹).2

/-- Right-multiplication global rotation gauge invariance of `relativeRotation`: post-multiplying
every absolute camera rotation `R k` by a fixed `g ∈ SO(3)` leaves `relativeRotation` unchanged. -/
theorem relativeRotation_right_gauge_invariant {V : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : V)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    relativeRotation (fun k ↦ R k * g) i j = relativeRotation R i j := by
  rw [relativeRotation_def, relativeRotation_def, ← so3_inv_coe (R j * g), ← so3_inv_coe (R j)]
  have hgrp : (R i * g) * (R j * g)⁻¹ = R i * (R j)⁻¹ := by
    rw [_root_.mul_inv_rev, ← mul_assoc, mul_assoc (R i) g g⁻¹, mul_inv_cancel, mul_one]
  exact congrArg Subtype.val hgrp

end PoseGeometry

/-! ### 2. Exponential-L1 Loss, Location Objective, and LUD-to-ShapeFit Projection -/

section LocationObjective

/-- At `x = 0`, `welschL1Loss a 0 = 0`. -/
@[simp, grind =]
theorem welschL1Loss_zero (a : ℝ) : welschL1Loss a 0 = 0 := by
  simp [welschL1Loss_def]

/-- Even symmetry of `welschL1Loss`: `welschL1Loss a (-x) = welschL1Loss a x`. -/
theorem welschL1Loss_neg (a x : ℝ) : welschL1Loss a (-x) = welschL1Loss a x := by
  simp [welschL1Loss_def, abs_neg]

/-- Nonnegativity of `welschL1Loss a x` whenever `0 ≤ a`. -/
theorem welschL1Loss_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 ≤ welschL1Loss a x := by
  rw [welschL1Loss_def, sub_nonneg, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (abs_nonneg x)

/-- Strict upper bound `welschL1Loss a x < 1` for all `a, x : ℝ`. -/
theorem welschL1Loss_lt_one (a x : ℝ) : welschL1Loss a x < 1 := by
  rw [welschL1Loss_def, sub_lt_self_iff]
  exact Real.exp_pos _

/-- For `0 < a`, `welschL1Loss a` is strictly increasing in `|x|`. -/
theorem welschL1Loss_strictMono_abs {a x y : ℝ} (ha : 0 < a) (hxy : |x| < |y|) :
    welschL1Loss a x < welschL1Loss a y := by
  rw [welschL1Loss_def, welschL1Loss_def, sub_lt_sub_iff_left, Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_left hxy (neg_neg_of_pos ha)

/-- For `0 ≤ a`, `welschL1Loss a` is monotone in `|x|`. -/
theorem welschL1Loss_mono_abs {a x y : ℝ} (ha : 0 ≤ a) (hxy : |x| ≤ |y|) :
    welschL1Loss a x ≤ welschL1Loss a y := by
  rw [welschL1Loss_def, welschL1Loss_def, sub_le_sub_iff_left, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr ha)

/-- For `0 < a`, `welschL1Loss a x = 0` if and only if `x = 0`. -/
theorem welschL1Loss_eq_zero_iff {a : ℝ} (ha : 0 < a) (x : ℝ) :
    welschL1Loss a x = 0 ↔ x = 0 := by
  rw [welschL1Loss_def, sub_eq_zero, eq_comm, Real.exp_eq_one_iff, neg_mul, neg_eq_zero,
    mul_eq_zero, or_iff_right ha.ne', abs_eq_zero]

/-- Upper difference-quotient bound at `0`: for `0 < h`,
`(welschL1Loss a h - welschL1Loss a 0) / h ≤ a`. -/
theorem welschL1Loss_sub_zero_div_le (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (welschL1Loss a h - welschL1Loss a 0) / h ≤ a := by
  rw [welschL1Loss_zero, sub_zero, welschL1Loss_def, abs_of_pos hh, div_le_iff₀ hh]
  linarith [Real.add_one_le_exp (-a * h)]

/-- Lower difference-quotient bound at `0`: for `0 < h`,
`a * Real.exp (-a * h) ≤ (welschL1Loss a h - welschL1Loss a 0) / h`. -/
theorem le_welschL1Loss_sub_zero_div (a : ℝ) {h : ℝ} (hh : 0 < h) :
    a * Real.exp (-a * h) ≤ (welschL1Loss a h - welschL1Loss a 0) / h := by
  rw [welschL1Loss_zero, sub_zero, welschL1Loss_def, abs_of_pos hh, le_div_iff₀ hh]
  have hexp : a * h + 1 ≤ Real.exp (a * h) := Real.add_one_le_exp (a * h)
  have hmul : (a * h + 1) * Real.exp (-a * h) ≤ Real.exp (a * h) * Real.exp (-a * h) :=
    mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  have hprod : Real.exp (a * h) * Real.exp (-a * h) = 1 := by
    have hz : a * h + -a * h = 0 := by ring
    rw [← Real.exp_add, hz, Real.exp_zero]
  linarith

/-- Two-sided difference-quotient bound for `welschL1Loss a` on the right of `0`, showing that
the right derivative at `0` equals `a` (while by even symmetry the left derivative is `-a`). -/
theorem welschL1Loss_pos_bound (a : ℝ) {h : ℝ} (hh : 0 < h) :
    a * Real.exp (-a * h) ≤ (welschL1Loss a h - welschL1Loss a 0) / h ∧
      (welschL1Loss a h - welschL1Loss a 0) / h ≤ a :=
  ⟨le_welschL1Loss_sub_zero_div a hh, welschL1Loss_sub_zero_div_le a hh⟩

/-- Two-sided difference-quotient bound for `welschL1Loss a` on the left of `0`, showing that
the left derivative at `0` equals `-a`. -/
theorem welschL1Loss_neg_bound (a : ℝ) {h : ℝ} (hh : h < 0) :
    -a ≤ (welschL1Loss a h - welschL1Loss a 0) / h ∧
      (welschL1Loss a h - welschL1Loss a 0) / h ≤ -a * Real.exp (a * h) := by
  have hpos : 0 < -h := neg_pos.mpr hh
  obtain ⟨hlo, hhi⟩ := welschL1Loss_pos_bound a hpos
  have hrew : (welschL1Loss a h - welschL1Loss a 0) / h =
      -((welschL1Loss a (-h) - welschL1Loss a 0) / (-h)) := by
    rw [welschL1Loss_neg]
    ring
  have hneg : -a * -h = a * h := by ring
  rw [hneg] at hlo
  rw [hrew, neg_mul]
  exact ⟨neg_le_neg hhi, neg_le_neg hlo⟩

/-- For `0 < x`, `welschL1Loss a` is differentiable at `x` with derivative
`a * Real.exp (-a * x)`. -/
theorem hasDerivAt_welschL1Loss_of_pos (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (welschL1Loss a) (a * Real.exp (-a * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) x := by
    simpa using (hasDerivAt_id x).const_mul (-a)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * x) * (-a)) x :=
    hlin.exp
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-a * t))
      (0 - Real.exp (-a * x) * (-a)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hexp
  have hderiv : 0 - Real.exp (-a * x) * (-a) = a * Real.exp (-a * x) := by ring
  rw [hderiv] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht
  rw [welschL1Loss_def, abs_of_pos ht]

/-- Whenever `a ≠ 0`, `welschL1Loss a` is not differentiable at the origin `x = 0`, reflecting its
nonsmooth $L_1$-type corner. -/
theorem not_differentiableAt_welschL1Loss_zero {a : ℝ} (ha : a ≠ 0) :
    ¬ DifferentiableAt ℝ (welschL1Loss a) 0 := by
  intro hd
  have hslope := hd.hasDerivAt.tendsto_slope_zero_right
  have hslope_neg : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (welschL1Loss a (0 + t) - welschL1Loss a 0))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (deriv (welschL1Loss a) 0)) := by
    simpa using hd.hasDerivAt.tendsto_slope_zero_left
  have hright : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (welschL1Loss a (0 + t) - welschL1Loss a 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
    have hcont : Continuous fun t : ℝ ↦ a * Real.exp (-a * t) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hlo : Filter.Tendsto (fun t : ℝ ↦ a * Real.exp (-a * t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
      have h0 : a * Real.exp (-a * 0) = a := by simp
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨h1, _⟩ := welschL1Loss_pos_bound a ht
      simpa [smul_eq_mul, div_eq_inv_mul] using h1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨_, h2⟩ := welschL1Loss_pos_bound a ht
      simpa [smul_eq_mul, div_eq_inv_mul] using h2
  have hleft : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (welschL1Loss a (0 + t) - welschL1Loss a 0))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (-a)) := by
    have hcont : Continuous fun t : ℝ ↦ -a * Real.exp (a * t) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hhi : Filter.Tendsto (fun t : ℝ ↦ -a * Real.exp (a * t))
        (nhdsWithin 0 (Set.Iio 0)) (nhds (-a)) := by
      have h0 : -a * Real.exp (a * 0) = -a := by simp
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨h1, _⟩ := welschL1Loss_neg_bound a ht
      simpa [smul_eq_mul, div_eq_inv_mul] using h1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨_, h2⟩ := welschL1Loss_neg_bound a ht
      simpa [smul_eq_mul, div_eq_inv_mul] using h2
  have hf_eq_a : deriv (welschL1Loss a) 0 = a := tendsto_nhds_unique hslope hright
  have hf_eq_neg_a : deriv (welschL1Loss a) 0 = -a := tendsto_nhds_unique hslope_neg hleft
  apply ha
  linarith

/-- Nonnegativity of `edgeResidual`. -/
theorem edgeResidual_nonneg {V : Type*} (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : ℝ) (u v : V) :
    0 ≤ edgeResidual γ t α u v := by
  rw [edgeResidual_def]
  exact norm_nonneg _

/-- Symmetry of `edgeResidual` under reversing an edge whenever `γ v u = -γ u v`. -/
theorem edgeResidual_symm {V : Type*} {γ : V → V → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ u v, γ v u = -γ u v) (t : V → EuclideanSpace ℝ (Fin 3)) (α : ℝ) (u v : V) :
    edgeResidual γ t α v u = edgeResidual γ t α u v := by
  rw [edgeResidual_def, edgeResidual_def, hγ u v, smul_neg, sub_neg_eq_add]
  have h : t v - t u + α • γ u v = -(t u - t v - α • γ u v) := by abel
  rw [h, norm_neg]

/-- Well-defined edge residual on unordered pairs `Sym2 V` constructed via `Sym2.lift` from an
antisymmetric direction field `γ`. -/
noncomputable def symEdgeResidual {V : Type*} (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ u v, γ v u = -γ u v) (t : V → EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ edgeResidual γ t α u v, fun u v ↦ (edgeResidual_symm hγ t α u v).symm⟩

/-- Definitional unfolding of `symEdgeResidual`. -/
theorem symEdgeResidual_def {V : Type*} (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ u v, γ v u = -γ u v) (t : V → EuclideanSpace ℝ (Fin 3)) (α : ℝ) (e : Sym2 V) :
    symEdgeResidual γ hγ t α e =
      Sym2.lift
        ⟨fun u v ↦ edgeResidual γ t α u v, fun u v ↦ (edgeResidual_symm hγ t α u v).symm⟩ e := by
  rfl

/-- Evaluation of `symEdgeResidual` on an unordered pair `s(u, v)`. -/
@[simp, grind =]
theorem symEdgeResidual_mk {V : Type*} (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ u v, γ v u = -γ u v) (t : V → EuclideanSpace ℝ (Fin 3)) (α : ℝ) (u v : V) :
    symEdgeResidual γ hγ t α s(u, v) = edgeResidual γ t α u v := by rfl

/-- Nonnegativity of `symEdgeResidual`. -/
theorem symEdgeResidual_nonneg {V : Type*} (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ u v, γ v u = -γ u v) (t : V → EuclideanSpace ℝ (Fin 3)) (α : ℝ) (e : Sym2 V) :
    0 ≤ symEdgeResidual γ hγ t α e := by
  induction e using Sym2.ind with
  | _ u v => exact edgeResidual_nonneg γ t α u v

/-- General robust camera location estimation objective
`∑ e ∈ G.edgeFinset, ρ (symEdgeResidual γ hγ t (α e) e)` over an undirected viewing graph `G`. -/
noncomputable def locationObjective {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : ℝ → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, ρ (symEdgeResidual γ hγ t (α e) e)

/-- Definitional unfolding of `locationObjective`. -/
theorem locationObjective_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : ℝ → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) :
    locationObjective G ρ γ hγ t α =
      ∑ e ∈ G.edgeFinset, ρ (symEdgeResidual γ hγ t (α e) e) := by rfl

/-- Nonnegativity of `locationObjective` whenever `ρ` is nonnegative on `[0, ∞)`. -/
theorem locationObjective_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ρ : ℝ → ℝ}
    (hρ : ∀ x, 0 ≤ x → 0 ≤ ρ x)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) :
    0 ≤ locationObjective G ρ γ hγ t α := by
  rw [locationObjective_def]
  exact Finset.sum_nonneg fun e _ ↦ hρ _ (symEdgeResidual_nonneg γ hγ t (α e) e)

/-- Characterization of `IsFeasibleLocationState`. -/
theorem isFeasibleLocationState_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) :
    IsFeasibleLocationState G t α ↔ (∀ e ∈ G.edgeFinset, 1 ≤ α e) ∧ (∑ i : V, t i = 0) :=
  isFeasibleLocationState_def G t α

/-- Definitional unfolding of `groundTruthScale`. -/
theorem groundTruthScale_def {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3)) (e : Sym2 V) :
    groundTruthScale tStar e =
      Sym2.lift ⟨fun u v ↦ ‖tStar u - tStar v‖, fun u v ↦ norm_sub_rev (tStar u) (tStar v)⟩ e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [groundTruthScale_mk, Sym2.lift_mk]

private lemma norm_sub_smul_groundTruthDir {V : Type*}
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (u v : V) :
    ‖tStar u - tStar v‖ • groundTruthDir tStar u v = tStar u - tStar v := by
  rw [groundTruthDir_def, smul_smul]
  by_cases h : ‖tStar u - tStar v‖ = 0
  · rw [h, zero_mul, zero_smul]
    exact (norm_eq_zero.mp h).symm
  · rw [mul_inv_cancel₀ h, one_smul]

/-- When all edge directions match the centered ground-truth directions and every edge baseline
has length at least `1`, the canonical distance assignment `αStar` yields a feasible state with
vanishing `welschL1Loss` objective. -/
theorem locationObjective_groundTruth_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {tStar : V → EuclideanSpace ℝ (Fin 3)}
    {γ : V → V → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ v u = -γ u v)
    (hdir : ∀ u v, G.Adj u v → γ u v = groundTruthDir tStar u v)
    (hdist : ∀ u v, G.Adj u v → 1 ≤ ‖tStar u - tStar v‖)
    (hzero : ∑ i : V, tStar i = 0) (a : ℝ) :
    let αStar : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ ‖tStar u - tStar v‖, fun u v ↦ norm_sub_rev (tStar u) (tStar v)⟩
    IsFeasibleLocationState G tStar αStar ∧
      locationObjective G (welschL1Loss a) γ hγ tStar αStar = 0 := by
  intro αStar
  refine ⟨(isFeasibleLocationState_def G tStar αStar).mpr ⟨fun e he ↦ ?_, hzero⟩, ?_⟩
  · induction e using Sym2.ind with
    | _ u v =>
      exact hdist u v (G.mem_edgeFinset.mp he)
  · rw [locationObjective_def]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hres : symEdgeResidual γ hγ tStar (αStar s(u, v)) s(u, v) = 0 := by
        rw [symEdgeResidual_mk, edgeResidual_def]
        have hα : αStar s(u, v) = ‖tStar u - tStar v‖ := by rfl
        rw [hα, hdir u v huv, norm_sub_smul_groundTruthDir, sub_self, norm_zero]
      rw [hres, welschL1Loss_zero]

/-- Orthogonal projection residual identity: for any unit vector `γ` and nonzero vector `u` in
`EuclideanSpace ℝ (Fin 3)`, the distance from `u` to its orthogonal projection `⟪u, γ⟫_ℝ • γ` onto
the line spanned by `γ` equals `‖u‖ * Real.sin (InnerProductGeometry.angle u γ)`. -/
theorem orthProjResidual_norm_eq {u γ : EuclideanSpace ℝ (Fin 3)}
    (hγ : ‖γ‖ = 1) (hu : u ≠ 0) :
    ‖u - ⟪u, γ⟫_ℝ • γ‖ = ‖u‖ * Real.sin (InnerProductGeometry.angle u γ) := by
  have hrhs_nonneg : 0 ≤ ‖u‖ * Real.sin (InnerProductGeometry.angle u γ) :=
    mul_nonneg (norm_nonneg u) (InnerProductGeometry.sin_angle_nonneg u γ)
  rw [← sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg]
  have hcos : ⟪u, γ⟫_ℝ = ‖u‖ * Real.cos (InnerProductGeometry.angle u γ) := by
    rw [InnerProductGeometry.cos_angle, hγ, mul_one,
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
  have hproj : ‖u - ⟪u, γ⟫_ℝ • γ‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, γ⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hγ, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [hproj, hcos]
  have htrig : 1 - Real.cos (InnerProductGeometry.angle u γ) ^ 2 =
      Real.sin (InnerProductGeometry.angle u γ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u γ)]
  calc ‖u‖ ^ 2 - (‖u‖ * Real.cos (InnerProductGeometry.angle u γ)) ^ 2
      = ‖u‖ ^ 2 * (1 - Real.cos (InnerProductGeometry.angle u γ) ^ 2) := by ring
    _ = ‖u‖ ^ 2 * Real.sin (InnerProductGeometry.angle u γ) ^ 2 := by rw [htrig]
    _ = (‖u‖ * Real.sin (InnerProductGeometry.angle u γ)) ^ 2 := by ring

private lemma norm_sub_smul_proj_sq {u γ : EuclideanSpace ℝ (Fin 3)} (hγ : ‖γ‖ = 1) (α : ℝ) :
    ‖u - α • γ‖ ^ 2 = ‖u - ⟪u, γ⟫_ℝ • γ‖ ^ 2 + (α - ⟪u, γ⟫_ℝ) ^ 2 := by
  have hexpand : ∀ β : ℝ, ‖u - β • γ‖ ^ 2 = ‖u‖ ^ 2 - 2 * β * ⟪u, γ⟫_ℝ + β ^ 2 := fun β ↦ by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hγ, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [hexpand α, hexpand ⟪u, γ⟫_ℝ]
  ring

/-- Unconstrained LUD-to-ShapeFit reduction: for `‖γ‖ = 1` and `u ≠ 0`, minimizing `‖u - α • γ‖`
over all `α : ℝ` attains the ShapeFit residual `‖u‖ * Real.sin (InnerProductGeometry.angle u γ)`
at `α = ⟪u, γ⟫_ℝ`. -/
theorem lud_unconstrained_min_eq_shapefit {u γ : EuclideanSpace ℝ (Fin 3)}
    (hγ : ‖γ‖ = 1) (hu : u ≠ 0) :
    (∀ α : ℝ, ‖u‖ * Real.sin (InnerProductGeometry.angle u γ) ≤ ‖u - α • γ‖) ∧
      ‖u - ⟪u, γ⟫_ℝ • γ‖ = ‖u‖ * Real.sin (InnerProductGeometry.angle u γ) := by
  have heq : ‖u - ⟪u, γ⟫_ℝ • γ‖ = ‖u‖ * Real.sin (InnerProductGeometry.angle u γ) :=
    orthProjResidual_norm_eq hγ hu
  refine ⟨fun α ↦ ?_, heq⟩
  rw [← heq, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_smul_proj_sq hγ α]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Constrained LUD-to-ShapeFit reduction: when `‖γ‖ = 1`, `u ≠ 0`, and `1 ≤ ⟪u, γ⟫_ℝ`,
minimizing `‖u - α • γ‖` subject to `1 ≤ α` attains the ShapeFit residual
`‖u‖ * Real.sin (InnerProductGeometry.angle u γ)` at the feasible point `α = ⟪u, γ⟫_ℝ`. -/
theorem lud_constrained_min_eq_shapefit {u γ : EuclideanSpace ℝ (Fin 3)}
    (hγ : ‖γ‖ = 1) (hu : u ≠ 0) (hge : 1 ≤ ⟪u, γ⟫_ℝ) :
    (∀ α : ℝ, 1 ≤ α → ‖u‖ * Real.sin (InnerProductGeometry.angle u γ) ≤ ‖u - α • γ‖) ∧
      1 ≤ ⟪u, γ⟫_ℝ ∧ ‖u - ⟪u, γ⟫_ℝ • γ‖ = ‖u‖ * Real.sin (InnerProductGeometry.angle u γ) := by
  obtain ⟨hmin, heq⟩ := lud_unconstrained_min_eq_shapefit hγ hu
  exact ⟨fun α _ ↦ hmin α, hge, heq⟩

end LocationObjective

end Papers.arxiv_2511_02329

end
