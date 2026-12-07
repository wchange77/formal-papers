module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19992.H2Reconstruction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Well-Posedness of the Tracking-Error and Closed-Loop Systems (Section 4)

Formalizes Section 4 of Bi, Zheng, Zhu, and Zhang (`arXiv:2605.19992v1`) under
standard Lean axioms: classical-to-$L^2$ evolutionary bridges, $C(\mathbb{R}_{\ge 0}; H^2(0, 1))
\cap C^1(\mathbb{R}_{\ge 0}; L^2(0, 1))$ well-posedness and uniqueness for Proposition 4.2,
Theorem 4.1, and Theorem 4.3, uncoupled mild solvability without compatibility conditions,
causal
observer trace continuity, and explicit non-vacuity on `MASParams N`.
-/

public section
noncomputable section
open Filter MeasureTheory Set TopologicalSpace TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2605_19992
open TauCeti (W1p Wkp)

local instance instIsFiniteMeasureInterval01_wp :
    IsFiniteMeasure (volume.restrict (interval01 : Set ℝ)) := ⟨by simp⟩

/-! ### Section 1: Classical-to-$L^2$ evolutionary bridges -/

private lemma qBar_slice_c {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) qBarInfty)
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun x ↦ g x t) (Icc 0 1) :=
  hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩
private lemma qBar_time_c {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) qBarInfty)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun t ↦ g x t) (Ici 0) :=
  hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hx, ht⟩
private lemma exists_delta_unif_qBar {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) qBarInfty) {t₀ ε : ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) (t₀ + 1),
      |s - t₀| < δ → |g x s - g x t₀| ≤ ε := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t₀ + 1) ⊆ qBarInfty := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hg.mono hsub)) ε hε
  refine ⟨min δ 1, lt_min hδ_pos one_pos, min_le_right _ _, fun x hx s hs hst ↦
    (hδ (x, s) ⟨hx, hs⟩ (x, t₀) ⟨hx, ht₀, by linarith⟩ ?_).le⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hst.trans_le (min_le_left _ _)
theorem toScalarL2_continuousOn {u : ℝ → ℝ → ℝ} (hu : ContinuousOn (Function.uncurry u) qBarInfty) :
    ContinuousOn (fun t ↦ toScalarL2 (fun x ↦ u x t)) (Ici 0) := by
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, _, hδ⟩ := exists_delta_unif_qBar hu ht₀ (half_pos hε)
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm, ← toScalarL2_sub (qBar_slice_c hu ht) (qBar_slice_c hu ht₀)]
  exact (norm_toScalarL2_le_of_bound ((qBar_slice_c hu ht).fun_sub (qBar_slice_c hu ht₀))
    (half_pos hε).le fun x hx ↦ hδ x hx t ⟨ht, by linarith [(abs_lt.mp (by
      simpa [Real.dist_eq] using hdist)).2]⟩ (by simpa [Real.dist_eq] using hdist)).trans_lt
    (half_lt_self hε)
private lemma mvt_qBar_slope {u : ℝ → ℝ} (hu : DifferentiableOn ℝ u (Ici 0)) {t s δ : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≠ t) (hdist : |s - t| < δ) (hs_top : s ≤ t + 1) :
    ∃ ξ ∈ Icc (0 : ℝ) (t + 1), |ξ - t| < δ ∧ u s - u t = (s - t) * derivWithin u (Ici 0) ξ := by
  have hδ_pos : 0 < δ := (abs_nonneg _).trans_lt hdist
  have hsl {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :=
    exists_hasDerivAt_eq_slope u (derivWithin u (Ici 0)) hab
      (hu.continuousOn.mono fun _ hr ↦ ha.trans hr.1) fun r hr ↦ by
        have hnhds : Ici (0 : ℝ) ∈ 𝓝 r := Ici_mem_nhds (ha.trans_lt hr.1)
        exact (hu r (ha.trans hr.1.le)).hasDerivWithinAt.hasDerivAt hnhds
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · obtain ⟨ξ, hξ, hd⟩ := hsl hs hlt
    exact ⟨ξ, ⟨hs.trans hξ.1.le, hξ.2.le.trans (by linarith)⟩,
      abs_lt.mpr ⟨by linarith [hξ.1, (abs_lt.mp hdist).1], by linarith [hξ.2]⟩,
      by rw [hd]; field_simp [sub_ne_zero.mpr hlt.ne]; ring⟩
  · obtain ⟨ξ, hξ, hd⟩ := hsl ht hgt
    exact ⟨ξ, ⟨ht.trans hξ.1.le, hξ.2.le.trans hs_top⟩,
      abs_lt.mpr ⟨by linarith [hξ.1], by linarith [hξ.2, (abs_lt.mp hdist).2]⟩,
      by rw [hd]; field_simp [sub_ne_zero.mpr hgt.ne']⟩
theorem toScalarL2_hasDerivWithinAt {u : ℝ → ℝ → ℝ} (hu : ContinuousOn (Function.uncurry u)
    qBarInfty) (hu_t : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableOn ℝ (fun s ↦ u x s) (Ici 0))
    (hu_dt : ContinuousOn (Function.uncurry (partialT u)) qBarInfty) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ toScalarL2 (fun x ↦ u x s))
      (toScalarL2 (fun x ↦ partialT u x t)) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, _, hδ⟩ := exists_delta_unif_qBar hu_dt ht (half_pos hε)
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hst : s = t; · subst hst; simpa using hε
  refine (mul_le_mul_of_nonneg_left (c := |s - t| * (ε / 2)) ?_ (by positivity)).trans_lt ?_
  · rw [← toScalarL2_sub (qBar_slice_c hu hs) (qBar_slice_c hu ht), ← toScalarL2_smul _
      (qBar_slice_c hu_dt ht), ← toScalarL2_sub ((qBar_slice_c hu hs).fun_sub
      (qBar_slice_c hu ht)) ((qBar_slice_c hu_dt ht).const_mul _)]
    refine norm_toScalarL2_le_of_bound (((qBar_slice_c hu hs).fun_sub (qBar_slice_c hu ht)).fun_sub
        ((qBar_slice_c hu_dt ht).const_mul (s - t)))
      (mul_nonneg (abs_nonneg _) (half_pos hε).le) fun x hx ↦ ?_
    obtain ⟨ξ, hξ_Icc, hξ_d, hmv⟩ := mvt_qBar_slope (hu_t x hx) ht hs hst
      (by simpa [Real.dist_eq] using hdist)
      (by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hdist)).2])
    rw [hmv, ← partialT_def, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hδ x hx ξ hξ_Icc hξ_d) (abs_nonneg _)
  · rw [Real.norm_eq_abs, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr (sub_ne_zero.mpr hst)).ne',
      one_mul]; exact half_lt_self hε
theorem toStateSpaceL2_continuousOn {N : ℕ} {Φ : Fin N → ℝ → ℝ → ℝ}
    (hΦ : ∀ i, ContinuousOn (Function.uncurry (Φ i)) qBarInfty) :
    ContinuousOn (fun t ↦ toStateSpaceL2 (fun i x ↦ Φ i x t)) (Ici 0) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ScalarL2)).symm.continuous.continuousOn.comp
    (continuousOn_pi.mpr fun i ↦ toScalarL2_continuousOn (hΦ i)) fun _ _ ↦ Set.mem_univ _).congr
    fun _ _ ↦ PiLp.ext fun i ↦ by rw [toStateSpaceL2_apply]; rfl
theorem toStateSpaceL2_hasDerivWithinAt {N : ℕ} {Φ : Fin N → ℝ → ℝ → ℝ}
    (hΦ : ∀ i, ContinuousOn (Function.uncurry (Φ i)) qBarInfty)
    (hΦ_t : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableOn ℝ (fun s ↦ Φ i x s) (Ici 0))
    (hΦ_dt : ∀ i, ContinuousOn (Function.uncurry (partialT (Φ i))) qBarInfty) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ toStateSpaceL2 (fun i x ↦ Φ i x s))
      (toStateSpaceL2 (fun i x ↦ partialT (Φ i) x t)) (Ici 0) t :=
  (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦
    ScalarL2)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t <|
    hasDerivWithinAt_pi.mpr fun i ↦ toScalarL2_hasDerivWithinAt (hΦ i) (hΦ_t i) (hΦ_dt i) ht
    ).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ PiLp.ext fun i ↦ by rw [toStateSpaceL2_apply]; rfl)
    (PiLp.ext fun i ↦ by rw [toStateSpaceL2_apply]; rfl)).congr_deriv
    (PiLp.ext fun i ↦ by rw [toStateSpaceL2_apply]; rfl)

theorem IsLiftedScalarDRSolution.inDomain {N : ℕ} {P : MASParams N} {φ F : ℝ → ℝ → ℝ}
    {φ₀ : ℝ → ℝ} (hsol : IsLiftedScalarDRSolution P φ F φ₀) {t : ℝ} (ht : 0 ≤ t) :
    InScalarDROperatorDomain P (fun x ↦ φ x t) := let hr := hsol.regularity
  ⟨hr.differentiable_x t ht, (hr.differentiable_xx t ht).congr fun _ _ ↦ (partialX_def _ _ _).symm,
    by simpa only [partialXX_def, partialX_def] using qBar_slice_c hr.continuousOn_partialXX ht,
    eq_on_Ici_of_eq_on_Ioi (qBar_time_c hr.continuousOn ⟨le_rfl, zero_le_one⟩) continuousOn_const
      hsol.bc_left ht, by
    simpa only [partialX_def] using eq_on_Ici_of_eq_on_Ioi (qBar_time_c hr.continuousOn_partialX
      ⟨zero_le_one, le_rfl⟩) ((qBar_time_c hr.continuousOn ⟨zero_le_one, le_rfl⟩).const_mul (-P.l))
      hsol.bc_right ht⟩
theorem IsLiftedScalarNRSolution.inDomain {N : ℕ} {P : MASParams N} {φ F : ℝ → ℝ → ℝ}
    {φ₀ : ℝ → ℝ} (hsol : IsLiftedScalarNRSolution P φ F φ₀) {t : ℝ} (ht : 0 ≤ t) :
    InScalarNROperatorDomain P (fun x ↦ φ x t) := let hr := hsol.regularity
  ⟨hr.differentiable_x t ht, (hr.differentiable_xx t ht).congr fun _ _ ↦ (partialX_def _ _ _).symm,
    by simpa only [partialXX_def, partialX_def] using qBar_slice_c hr.continuousOn_partialXX ht, by
    simpa only [partialX_def] using eq_on_Ici_of_eq_on_Ioi (qBar_time_c hr.continuousOn_partialX
      ⟨le_rfl, zero_le_one⟩) continuousOn_const hsol.bc_left ht, by
    simpa only [partialX_def] using eq_on_Ici_of_eq_on_Ioi (qBar_time_c hr.continuousOn_partialX
      ⟨zero_le_one, le_rfl⟩) ((qBar_time_c hr.continuousOn ⟨zero_le_one, le_rfl⟩).const_mul (-P.l))
      hsol.bc_right ht⟩
theorem IsLiftedTrackingSolution.inDomain {N : ℕ} [NeZero N] {P : MASParams N}
    {Φ F : Fin N → ℝ → ℝ → ℝ} {Φ₀ : Fin N → ℝ → ℝ} (hsol : IsLiftedTrackingSolution P Φ F Φ₀)
    {t : ℝ} (ht : 0 ≤ t) : InOperatorDomain P (fun i x ↦ Φ i x t) := let hr := hsol.regularity
  ⟨fun i ↦ (hr i).differentiable_x t ht,
    fun i ↦ ((hr i).differentiable_xx t ht).congr fun _ _ ↦ (partialX_def _ _ _).symm,
    fun i ↦ by
      simpa only [partialXX_def, partialX_def] using qBar_slice_c (hr i).continuousOn_partialXX ht,
    fun i ↦ eq_on_Ici_of_eq_on_Ioi (qBar_time_c (hr i).continuousOn ⟨le_rfl, zero_le_one⟩)
      continuousOn_const (hsol.bc_left i) ht,
    fun i ↦ by
      simpa only [partialX_def] using eq_on_Ici_of_eq_on_Ioi (qBar_time_c
        (hr i).continuousOn_partialX ⟨zero_le_one, le_rfl⟩)
        (((qBar_time_c (hr i).continuousOn ⟨zero_le_one, le_rfl⟩).const_mul (-P.l)).fun_add
          ((qBar_time_c (hr (prevAgent i)).continuousOn ⟨zero_le_one, le_rfl⟩).const_mul (P.k i)))
        (hsol.bc_right i) ht⟩

private lemma partialXX_eq_deriv2_Ioo {φ : ℝ → ℝ → ℝ} {t x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    partialXX φ x t = deriv (deriv (fun y ↦ φ y t)) x := by
  have hev : deriv (fun y ↦ φ y t) =ᶠ[𝓝 x] fun y ↦ partialX φ y t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [partialX_def]; exact (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).symm
  rw [partialXX_def, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), ← hev.deriv_eq]

private lemma pde_on_Ici_of_Ioi {N : ℕ} (P : MASParams N) {φ F : ℝ → ℝ → ℝ}
    (hreg : IsClassicalParabolicField φ) (hF : ContinuousOn (Function.uncurry F) qBarInfty)
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
      partialT φ x t = P.α * partialXX φ x t - P.lam * φ x t + F x t) {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    partialT φ x t = P.α * partialXX φ x t - P.lam * φ x t + F x t :=
  have hc := Ioo_subset_Icc_self hx
  eq_on_Ici_of_eq_on_Ioi (qBar_time_c hreg.continuousOn_partialT hc)
    (((qBar_time_c hreg.continuousOn_partialXX hc).const_mul P.α).fun_sub
      ((qBar_time_c hreg.continuousOn hc).const_mul P.lam) |>.fun_add (qBar_time_c hF hc))
    (hpde x hx) ht
private lemma scalar_lifted_to_inhomogeneous_classical {N : ℕ} (P : MASParams N)
    (A : ScalarL2 →ₗ.[ℝ] ScalarL2) {φ F : ℝ → ℝ → ℝ} {φ₀ : ℝ → ℝ}
    (hreg : IsClassicalParabolicField φ) (hF : ContinuousOn (Function.uncurry F) qBarInfty)
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
      partialT φ x t = P.α * partialXX φ x t - P.lam * φ x t + F x t)
    (hic : ∀ x ∈ Icc (0 : ℝ) 1, φ x 0 = φ₀ x)
    (hA : ∀ t : ℝ, 0 ≤ t → ∃ hmem : toScalarL2 (fun x ↦ φ x t) ∈ A.domain,
      A ⟨toScalarL2 (fun x ↦ φ x t), hmem⟩ =
        toScalarL2 (fun x ↦ P.α * partialXX φ x t - P.lam * φ x t)) :
    IsInhomogeneousClassicalSolution A (fun t ↦ toScalarL2 (fun x ↦ F x t)) (toScalarL2 φ₀)
      (fun t ↦ toScalarL2 (fun x ↦ φ x t)) := by
  rw [isInhomogeneousClassicalSolution_iff]
  refine ⟨toScalarL2_eq_of_eqOn_Ioo (hreg.continuousOn_slice le_rfl) ((hreg.continuousOn_slice
      le_rfl).congr fun x hx ↦ (hic x hx).symm) fun x hx ↦ hic x (Ioo_subset_Icc_self hx),
    fun t ↦ toScalarL2 (fun x ↦ partialT φ x t), toScalarL2_continuousOn hreg.continuousOn_partialT,
    fun t ht ↦ ?_⟩
  obtain ⟨hmem, hA_eq⟩ := hA t ht
  have hrhs := ((qBar_slice_c hreg.continuousOn_partialXX ht).const_mul P.α).fun_sub
    ((hreg.continuousOn_slice ht).const_mul P.lam)
  refine ⟨hmem, toScalarL2_hasDerivWithinAt hreg.continuousOn hreg.differentiable_t
    hreg.continuousOn_partialT ht, ?_⟩
  dsimp only; rw [hA_eq, ← toScalarL2_add hrhs (qBar_slice_c hF ht)]
  exact toScalarL2_eq_of_eqOn_Ioo (qBar_slice_c hreg.continuousOn_partialT ht)
    (hrhs.fun_add (qBar_slice_c hF ht)) fun _ hx ↦ pde_on_Ici_of_Ioi P hreg hF hpde ht hx
/-- Classical-to-$L^2$ bridge for `IsLiftedScalarDRSolution`. -/
theorem IsLiftedScalarDRSolution.toIsInhomogeneousClassicalSolution {N : ℕ} {P : MASParams N}
    {φ F : ℝ → ℝ → ℝ} {φ₀ : ℝ → ℝ} (hsol : IsLiftedScalarDRSolution P φ F φ₀)
    (hF : ContinuousOn (Function.uncurry F) qBarInfty) : IsInhomogeneousClassicalSolution
      (opRefL2 P) (fun t ↦ toScalarL2 (fun x ↦ F x t)) (toScalarL2 φ₀)
      (fun t ↦ toScalarL2 (fun x ↦ φ x t)) :=
  scalar_lifted_to_inhomogeneous_classical P (opRefL2 P) hsol.regularity hF hsol.pde hsol.ic
    fun _ ht ↦ let hd := hsol.inDomain ht; ⟨hd.mem_opRefL2_domain P,
      (hd.opRefL2_apply_eq P).trans <| toScalarL2_eq_of_eqOn_Ioo_right
        (((qBar_slice_c hsol.regularity.continuousOn_partialXX ht).const_mul P.α).fun_sub
          ((hsol.regularity.continuousOn_slice ht).const_mul P.lam))
        fun _ hx ↦ by rw [partialXX_eq_deriv2_Ioo hx]⟩
/-- Classical-to-$L^2$ bridge for `IsLiftedScalarNRSolution`. -/
theorem IsLiftedScalarNRSolution.toIsInhomogeneousClassicalSolution {N : ℕ} {P : MASParams N}
    {φ F : ℝ → ℝ → ℝ} {φ₀ : ℝ → ℝ} (hsol : IsLiftedScalarNRSolution P φ F φ₀)
    (hF : ContinuousOn (Function.uncurry F) qBarInfty) : IsInhomogeneousClassicalSolution
      (opObsL2 P) (fun t ↦ toScalarL2 (fun x ↦ F x t)) (toScalarL2 φ₀)
      (fun t ↦ toScalarL2 (fun x ↦ φ x t)) :=
  scalar_lifted_to_inhomogeneous_classical P (opObsL2 P) hsol.regularity hF hsol.pde hsol.ic
    fun _ ht ↦ let hd := hsol.inDomain ht; ⟨hd.mem_opObsL2_domain P,
      (hd.opObsL2_apply_eq P).trans <| toScalarL2_eq_of_eqOn_Ioo_right
        (((qBar_slice_c hsol.regularity.continuousOn_partialXX ht).const_mul P.α).fun_sub
          ((hsol.regularity.continuousOn_slice ht).const_mul P.lam))
        fun _ hx ↦ by rw [partialXX_eq_deriv2_Ioo hx]⟩
/-- Classical-to-$L^2$ bridge for `IsLiftedTrackingSolution`. -/
theorem IsLiftedTrackingSolution.toIsInhomogeneousClassicalSolution {N : ℕ} [NeZero N]
    {P : MASParams N} {Φ F : Fin N → ℝ → ℝ → ℝ} {Φ₀ : Fin N → ℝ → ℝ}
    (hsol : IsLiftedTrackingSolution P Φ F Φ₀) (hF : ∀ i, ContinuousOn (Function.uncurry (F i))
      qBarInfty) : IsInhomogeneousClassicalSolution (opAL2 P) (fun t ↦ toStateSpaceL2 (fun i x ↦
      F i x t)) (toStateSpaceL2 Φ₀) (fun t ↦ toStateSpaceL2 (fun i x ↦ Φ i x t)) := by
  rw [isInhomogeneousClassicalSolution_iff]
  refine ⟨PiLp.ext fun i ↦ by
      simp only [toStateSpaceL2_apply]
      exact toScalarL2_eq_of_eqOn_Ioo ((hsol.regularity i).continuousOn_slice le_rfl)
        (((hsol.regularity i).continuousOn_slice le_rfl).congr fun x hx ↦ (hsol.ic i x hx).symm)
        fun x hx ↦ hsol.ic i x (Ioo_subset_Icc_self hx),
    fun t ↦ toStateSpaceL2 (fun i x ↦ partialT (Φ i) x t),
    toStateSpaceL2_continuousOn fun i ↦ (hsol.regularity i).continuousOn_partialT, fun t ht ↦ ?_⟩
  have hd := hsol.inDomain ht
  have hrhs i : ContinuousOn (fun x ↦ P.α * partialXX (Φ i) x t - P.lam * Φ i x t) (Icc 0 1) :=
    ((qBar_slice_c (hsol.regularity i).continuousOn_partialXX ht).const_mul P.α).fun_sub
      (((hsol.regularity i).continuousOn_slice ht).const_mul P.lam)
  refine ⟨hd.mem_opAL2_domain P, toStateSpaceL2_hasDerivWithinAt
    (fun i ↦ (hsol.regularity i).continuousOn) (fun i ↦ (hsol.regularity i).differentiable_t)
    (fun i ↦ (hsol.regularity i).continuousOn_partialT) ht, ?_⟩
  have hA_eq : opAL2 P ⟨toStateSpaceL2 (fun i x ↦ Φ i x t), hd.mem_opAL2_domain P⟩ =
      toStateSpaceL2 (fun i x ↦ P.α * partialXX (Φ i) x t - P.lam * Φ i x t) := by
    rw [hd.opAL2_apply_eq P]
    refine PiLp.ext fun i ↦ by
      simp only [toStateSpaceL2_apply]
      exact toScalarL2_eq_of_eqOn_Ioo_right (hrhs i) fun x hx ↦ by
        rw [operatorA_def, ← partialXX_eq_deriv2_Ioo hx]
  dsimp only; rw [hA_eq, ← toStateSpaceL2_add hrhs fun i ↦ qBar_slice_c (hF i) ht]
  exact PiLp.ext fun i ↦ by
    simp only [toStateSpaceL2_apply]
    exact toScalarL2_eq_of_eqOn_Ioo (qBar_slice_c (hsol.regularity
      i).continuousOn_partialT ht) ((hrhs i).fun_add (qBar_slice_c (hF i) ht)) fun _ hx ↦
      pde_on_Ici_of_Ioi P (hsol.regularity i) (hF i) (hsol.pde i) ht hx

/-! ### Section 2: Proposition 4.2 and $C^1_t$ Cauchy well-posedness -/

private lemma contraction_mild_well_posedness {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X) {A : X →ₗ.[ℝ] X}
    (hgen : S.toStronglyContinuousSemigroup.generator = A) {F : ℝ → X}
    (hF : ContinuousOn F (Ici 0)) (x₀ : X) : WellPosedMild A F x₀ (S.duhamel F x₀) :=
  ⟨hgen ▸ S.toStronglyContinuousSemigroup.isInhomogeneousMildSolution_duhamel hF x₀,
    fun _ hu _ ht ↦ (hgen ▸ hu).eq_duhamel ht⟩
private lemma contraction_classical_well_posedness {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X) {A : X →ₗ.[ℝ] X}
    (hgen : S.toStronglyContinuousSemigroup.generator = A) {F : ℝ → X}
    (hF : IsC1OnIci F) {x₀ : X} (hx₀ : x₀ ∈ A.domain) :
    WellPosedClassical A F x₀ (S.duhamel F x₀) ∧
      ∀ t : ℝ, 0 ≤ t → S.duhamel F x₀ t ∈ A.domain := by
  have hx' : x₀ ∈ S.toStronglyContinuousSemigroup.domain := by
    rwa [← S.toStronglyContinuousSemigroup.generator_domain, hgen]
  have hcls := isInhomogeneousClassicalSolution_duhamel_of_c1 S.toStronglyContinuousSemigroup
    hx' hF.2 fun t ht ↦ hF.hasDerivWithinAt ht
  exact ⟨⟨hgen ▸ hcls, fun _ hu ↦ by rw [← hgen] at hu; exact hu.unique hcls⟩,
    fun _ ht ↦ hgen ▸ hcls.mem_domain ht⟩
theorem prop_4_1_lifted_mild_well_posedness {N : ℕ} [NeZero N] (P : MASParams N)
    {F : ℝ → StateSpaceL2 N} (hF : ContinuousOn F (Ici 0)) (Φ₀ : StateSpaceL2 N) :
    WellPosedMild (opAL2 P) F Φ₀ ((semigroupA P).duhamel F Φ₀) :=
  contraction_mild_well_posedness (semigroupA P) (semigroupA_generator P) hF Φ₀
/-- **Proposition 4.2 (repaired classical well-posedness)** on `SobolevH201`
initial data and $C^1([0, \infty); X)$ forcing. -/
theorem prop_4_1_lifted_cauchy_well_posedness {N : ℕ} [NeZero N] (P : MASParams N)
    {F : ℝ → StateSpaceL2 N} (hF : IsC1OnIci F) (Φ₀ : Fin N → SobolevH201)
    (hΦ₀_left : ∀ i : Fin N, evalZeroH2L (Φ₀ i) = 0)
    (hΦ₀_right : ∀ i : Fin N, evalOneDerivH2L (Φ₀ i) =
      -P.l * evalOneH2L (Φ₀ i) + P.k i * evalOneH2L (Φ₀ (prevAgent i))) :
    let Φ₀_L2 : StateSpaceL2 N := WithLp.toLp 2 fun i ↦ valH2L (Φ₀ i)
    let Φ := (semigroupA P).duhamel F Φ₀_L2
    let Φ_H2 i t := h2OfL2 (Φ t i)
    WellPosedClassical (opAL2 P) F Φ₀_L2 Φ ∧
      (∀ t : ℝ, 0 ≤ t → Φ t ∈ (opAL2 P).domain) ∧
      (∀ i : Fin N, IsH2C1Solution (Φ_H2 i)) ∧
      (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → valH2L (Φ_H2 i t) = Φ t i) ∧
      (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → timeDerivL2 (Φ_H2 i) t =
        P.α • secondDerivH2L (Φ_H2 i t) - P.lam • valH2L (Φ_H2 i t) + F t i) ∧
      (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → evalZeroH2L (Φ_H2 i t) = 0 ∧
        evalOneDerivH2L (Φ_H2 i t) =
          -P.l * evalOneH2L (Φ_H2 i t) + P.k i * evalOneH2L (Φ_H2 (prevAgent i) t)) ∧
      (∀ i : Fin N, Φ_H2 i 0 = Φ₀ i) := by
  intro Φ₀_L2 Φ Φ_H2
  have hΦ₀_dom : Φ₀_L2 ∈ (opAL2 P).domain :=
    (mem_opAL2_domain_iff_h2 P Φ₀).mpr fun i ↦ ⟨hΦ₀_left i, hΦ₀_right i⟩
  obtain ⟨hwp, hdom⟩ :=
    contraction_classical_well_posedness (semigroupA P) (semigroupA_generator P) hF hΦ₀_dom
  obtain ⟨hreg, hval, hpde, hbc, hic⟩ := isH2C1Solution_of_classical_opAL2 P hF.continuousOn hwp.1
  refine ⟨hwp, hdom, hreg, hval, hpde, hbc, fun i ↦ ?_⟩
  rw [show Φ_H2 i 0 = h2OfL2 (Φ 0 i) from rfl, hic i, show Φ₀_L2 i = valH2L (Φ₀ i) from rfl,
    h2OfL2_valH2L]
theorem ref_mild_well_posedness {N : ℕ} (P : MASParams N) {F : ℝ → ScalarL2}
    (hF : ContinuousOn F (Ici 0)) (φ₀ : ScalarL2) :
    WellPosedMild (opRefL2 P) F φ₀ ((semigroupRef P).duhamel F φ₀) :=
  contraction_mild_well_posedness (semigroupRef P) (semigroupRef_generator P) hF φ₀
theorem obs_mild_well_posedness {N : ℕ} (P : MASParams N) {F : ℝ → ScalarL2}
    (hF : ContinuousOn F (Ici 0)) (φ₀ : ScalarL2) :
    WellPosedMild (opObsL2 P) F φ₀ ((semigroupObs P).duhamel F φ₀) :=
  contraction_mild_well_posedness (semigroupObs P) (semigroupObs_generator P) hF φ₀
theorem ref_cauchy_well_posedness {N : ℕ} (P : MASParams N) {F : ℝ → ScalarL2}
    (hF : IsC1OnIci F) (φ₀ : SobolevH201) (hφ₀_left : evalZeroH2L φ₀ = 0)
    (hφ₀_right : evalOneDerivH2L φ₀ = -P.l * evalOneH2L φ₀) :
    let φ := (semigroupRef P).duhamel F (valH2L φ₀)
    let φ_H2 t := h2OfL2 (φ t)
    WellPosedClassical (opRefL2 P) F (valH2L φ₀) φ ∧
      (∀ t : ℝ, 0 ≤ t → φ t ∈ (opRefL2 P).domain) ∧
      IsH2C1Solution φ_H2 ∧ (∀ t : ℝ, 0 ≤ t → valH2L (φ_H2 t) = φ t) ∧
      (∀ t : ℝ, 0 ≤ t → timeDerivL2 φ_H2 t =
        P.α • secondDerivH2L (φ_H2 t) - P.lam • valH2L (φ_H2 t) + F t) ∧
      (∀ t : ℝ, 0 ≤ t → evalZeroH2L (φ_H2 t) = 0 ∧
        evalOneDerivH2L (φ_H2 t) = -P.l * evalOneH2L (φ_H2 t)) ∧
      φ_H2 0 = φ₀ := by
  intro φ φ_H2
  have hφ₀_dom : valH2L φ₀ ∈ (opRefL2 P).domain :=
    (mem_opRefL2_domain_iff_h2 P φ₀).mpr ⟨hφ₀_left, hφ₀_right⟩
  obtain ⟨hwp, hdom⟩ :=
    contraction_classical_well_posedness (semigroupRef P) (semigroupRef_generator P) hF hφ₀_dom
  obtain ⟨hreg, hval, hpde, hbc, hic⟩ := isH2C1Solution_of_classical_opRefL2 P hF.continuousOn hwp.1
  exact ⟨hwp, hdom, hreg, hval, hpde, hbc, by rw [show φ_H2 0 = h2OfL2 (φ 0) from rfl, hic,
    h2OfL2_valH2L]⟩
theorem obs_cauchy_well_posedness {N : ℕ} (P : MASParams N) {F : ℝ → ScalarL2}
    (hF : IsC1OnIci F) (φ₀ : SobolevH201) (hφ₀_left : evalZeroDerivH2L φ₀ = 0)
    (hφ₀_right : evalOneDerivH2L φ₀ = -P.l * evalOneH2L φ₀) :
    let φ := (semigroupObs P).duhamel F (valH2L φ₀)
    let φ_H2 t := h2OfL2 (φ t)
    WellPosedClassical (opObsL2 P) F (valH2L φ₀) φ ∧
      (∀ t : ℝ, 0 ≤ t → φ t ∈ (opObsL2 P).domain) ∧
      IsH2C1Solution φ_H2 ∧ (∀ t : ℝ, 0 ≤ t → valH2L (φ_H2 t) = φ t) ∧
      (∀ t : ℝ, 0 ≤ t → timeDerivL2 φ_H2 t =
        P.α • secondDerivH2L (φ_H2 t) - P.lam • valH2L (φ_H2 t) + F t) ∧
      (∀ t : ℝ, 0 ≤ t → evalZeroDerivH2L (φ_H2 t) = 0 ∧
        evalOneDerivH2L (φ_H2 t) = -P.l * evalOneH2L (φ_H2 t)) ∧
      φ_H2 0 = φ₀ := by
  intro φ φ_H2
  have hφ₀_dom : valH2L φ₀ ∈ (opObsL2 P).domain :=
    (mem_opObsL2_domain_iff_h2 P φ₀).mpr ⟨hφ₀_left, hφ₀_right⟩
  obtain ⟨hwp, hdom⟩ :=
    contraction_classical_well_posedness (semigroupObs P) (semigroupObs_generator P) hF hφ₀_dom
  obtain ⟨hreg, hval, hpde, hbc, hic⟩ := isH2C1Solution_of_classical_opObsL2 P hF.continuousOn hwp.1
  exact ⟨hwp, hdom, hreg, hval, hpde, hbc, by rw [show φ_H2 0 = h2OfL2 (φ 0) from rfl, hic,
    h2OfL2_valH2L]⟩

/-! ### Section 3: Theorem 4.1 -/

private lemma trackingLiftH_reg_c1 {N : ℕ} [NeZero N] (P : MASParams N) {q d₀ d₁ : Fin N → ℝ → ℝ}
    {qHat : Fin N → ℝ → ℝ → ℝ} (hq : ∀ i, IsC1OnIci (q i)) (hd₀ : ∀ i, IsC1OnIci (d₀ i))
    (hd₁ : ∀ i, IsC1OnIci (d₁ i)) (hqHat : ∀ i, IsClassicalParabolicField (qHat i)) (i : Fin N) :
    IsClassicalParabolicField (trackingLiftH P q d₀ d₁ qHat i) :=
  trackingLiftH_regularity P (fun j ↦ (hq j).1.continuousOn) (fun j ↦ (hd₀ j).1.continuousOn)
    (fun j ↦ (hd₁ j).1.continuousOn) (fun j ↦ (hq j).1) (fun j ↦ (hd₀ j).1)
    (fun j ↦ (hd₁ j).1) (fun j ↦ (hq j).2) (fun j ↦ (hd₀ j).2) (fun j ↦ (hd₁ j).2) hqHat i
private lemma trackingLiftedPhi_iff_c1 {N : ℕ} [NeZero N] (P : MASParams N)
    {uTilde qHat f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ uTilde₀ : Fin N → ℝ → ℝ}
    (hq : ∀ i, IsC1OnIci (q i)) (hd₀ : ∀ i, IsC1OnIci (d₀ i)) (hd₁ : ∀ i, IsC1OnIci (d₁ i))
    (hqHat : ∀ i, IsClassicalParabolicField (qHat i)) :
    IsTrackingErrorSolution P uTilde qHat f q d₀ d₁ uTilde₀ ↔
      IsLiftedTrackingSolution P (trackingLiftedPhi P uTilde qHat q d₀ d₁)
        (trackingLiftedF P qHat f q d₀ d₁) (trackingLiftedInit P uTilde₀ q d₀ d₁ qHat) ∧
        ∀ t : ℝ, 0 < t →
          InOperatorDomain P (fun i x ↦ trackingLiftedPhi P uTilde qHat q d₀ d₁ i x t) :=
  trackingLiftedPhi_iff_isTrackingErrorSolution P (fun j ↦ (hq j).1.continuousOn)
    (fun j ↦ (hd₀ j).1.continuousOn) (fun j ↦ (hd₁ j).1.continuousOn) (fun j ↦ (hq j).1)
    (fun j ↦ (hd₀ j).1) (fun j ↦ (hd₁ j).1) (fun j ↦ (hq j).2) (fun j ↦ (hd₀ j).2)
    (fun j ↦ (hd₁ j).2) hqHat
theorem continuousOn_trackingLiftedF {N : ℕ} [NeZero N] (P : MASParams N)
    {qHat f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} (hf : ∀ i, ContinuousOn
      (Function.uncurry (f i)) qBarInfty) (hq : ∀ i, IsC1OnIci (q i))
    (hd₀ : ∀ i, IsC1OnIci (d₀ i)) (hd₁ : ∀ i, IsC1OnIci (d₁ i))
    (hqHat_reg : ∀ i, IsClassicalParabolicField (qHat i)) (i : Fin N) :
    ContinuousOn (Function.uncurry (trackingLiftedF P qHat f q d₀ d₁ i)) qBarInfty := by
  have hH := trackingLiftH_reg_c1 P hq hd₀ hd₁ hqHat_reg i
  rw [show Function.uncurry (trackingLiftedF P qHat f q d₀ d₁ i) = fun p : ℝ × ℝ ↦ f i p.1 p.2 +
      P.α * partialXX (trackingLiftH P q d₀ d₁ qHat i) p.1 p.2 - P.lam * trackingLiftH P q d₀ d₁
      qHat i p.1 p.2 - partialT (trackingLiftH P q d₀ d₁ qHat i) p.1 p.2 from
    funext fun ⟨_, _⟩ ↦ trackingLiftedF_def P qHat f q d₀ d₁ i _ _]
  exact (((hf i).fun_add (hH.continuousOn_partialXX.const_mul P.α)).fun_sub
    (hH.continuousOn.const_mul P.lam)).fun_sub hH.continuousOn_partialT
/-- **Theorem 4.1 (lifted equivalence & $H^2$ membership)**. -/
theorem theorem_4_1_lifted_equivalence {N : ℕ} [NeZero N] (P : MASParams N)
    {uTilde qHat f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ uTilde₀ : Fin N → ℝ → ℝ}
    (hq : ∀ i, IsC1OnIci (q i)) (hd₀ : ∀ i, IsC1OnIci (d₀ i)) (hd₁ : ∀ i, IsC1OnIci (d₁ i))
    (hqHat_reg : ∀ i, IsClassicalParabolicField (qHat i)) :
    (IsTrackingErrorSolution P uTilde qHat f q d₀ d₁ uTilde₀ ↔
      IsLiftedTrackingSolution P (trackingLiftedPhi P uTilde qHat q d₀ d₁)
          (trackingLiftedF P qHat f q d₀ d₁) (trackingLiftedInit P uTilde₀ q d₀ d₁ qHat) ∧
        ∀ t : ℝ, 0 < t →
          InOperatorDomain P (fun i x ↦ trackingLiftedPhi P uTilde qHat q d₀ d₁ i x t)) ∧
    (IsTrackingErrorSolution P uTilde qHat f q d₀ d₁ uTilde₀ → ∀ t : ℝ, 0 ≤ t → toStateSpaceL2
      (fun i x ↦ trackingLiftedPhi P uTilde qHat q d₀ d₁ i x t) ∈ (opAL2 P).domain ∧ ∀ i : Fin N,
        MemH2 (toScalarL2 (fun x ↦ trackingLiftedPhi P uTilde qHat q d₀ d₁ i x t))) := by
  have heqv := trackingLiftedPhi_iff_c1 P (uTilde := uTilde) (f := f) (uTilde₀ := uTilde₀)
    hq hd₀ hd₁ hqHat_reg
  refine ⟨heqv, fun hsol t ht ↦ ?_⟩
  have hmem := ((heqv.mp hsol).1.inDomain ht).mem_opAL2_domain P
  exact ⟨hmem, fun i ↦ let ⟨w, hw, _⟩ := mem_opAL2_domain_H2 P ⟨_, hmem⟩ i
    ⟨w, by simpa only [toStateSpaceL2_apply] using hw⟩⟩
/-- **Theorem 4.1 (classical uniqueness)**. -/
theorem theorem_4_1_classical_uniqueness {N : ℕ} [NeZero N] (P : MASParams N)
    {uTilde₁ uTilde₂ qHat f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ uTilde₀ : Fin N → ℝ → ℝ}
    (h₁ : IsTrackingErrorSolution P uTilde₁ qHat f q d₀ d₁ uTilde₀)
    (h₂ : IsTrackingErrorSolution P uTilde₂ qHat f q d₀ d₁ uTilde₀) (hf : ∀ i, ContinuousOn
      (Function.uncurry (f i)) qBarInfty) (hq : ∀ i, IsC1OnIci (q i))
    (hd₀ : ∀ i, IsC1OnIci (d₀ i)) (hd₁ : ∀ i, IsC1OnIci (d₁ i))
    (hqHat_reg : ∀ i, IsClassicalParabolicField (qHat i)) :
    ∀ i : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → uTilde₁ i x t = uTilde₂ i x t := by
  have hlift {u} (hu : IsTrackingErrorSolution P u qHat f q d₀ d₁ uTilde₀) :=
    ((trackingLiftedPhi_iff_c1 P hq hd₀ hd₁ hqHat_reg).mp hu).1
  have hF := continuousOn_trackingLiftedF P hf hq hd₀ hd₁ hqHat_reg
  have hc1 := (hlift h₁).toIsInhomogeneousClassicalSolution hF
  have hc2 := (hlift h₂).toIsInhomogeneousClassicalSolution hF
  rw [← semigroupA_generator P] at hc1 hc2; intro i x hx t ht
  have heq := toStateSpaceL2_injective_continuousOn (fun j ↦ ((hlift h₁).regularity
    j).continuousOn_slice ht) (fun j ↦ ((hlift h₂).regularity j).continuousOn_slice ht)
    (hc1.unique hc2 ht) i x hx
  rw [trackingLiftedPhi_def, trackingLiftedPhi_def] at heq; linarith

private lemma c2_lincomb {S : Set ℝ} {f g : ℝ → ℝ} (a b : ℝ) (hf : IsC2On S f) (hg : IsC2On S g) :
    IsC2On S (fun x ↦ a * f x + b * g x) :=
  have h1 : deriv (fun x ↦ a * f x + b * g x) = fun x ↦ a * deriv f x + b * deriv g x :=
    funext fun x ↦ (((hf.1 x).hasDerivAt.const_mul a).add ((hg.1 x).hasDerivAt.const_mul b)).deriv
  have h2 : deriv (deriv (fun x ↦ a * f x + b * g x)) = fun x ↦ a * deriv (deriv f) x + b * deriv
      (deriv g) x := h1 ▸ funext fun x ↦ (((hf.2.1 x).hasDerivAt.const_mul a).add ((hg.2.1
    x).hasDerivAt.const_mul b)).deriv
  ⟨(hf.1.const_mul a).add (hg.1.const_mul b), h1 ▸ (hf.2.1.const_mul a).add (hg.2.1.const_mul b),
    h2 ▸ (hf.2.2.const_mul a).fun_add (hg.2.2.const_mul b)⟩
private lemma c2_add {S : Set ℝ} {f g : ℝ → ℝ} (hf : IsC2On S f) (hg : IsC2On S g) :
    IsC2On S (fun x ↦ f x + g x) := by simpa using c2_lincomb 1 1 hf hg
private lemma c2_sub {S : Set ℝ} {f g : ℝ → ℝ} (hf : IsC2On S f) (hg : IsC2On S g) :
    IsC2On S (fun x ↦ f x - g x) := by simpa [sub_eq_add_neg] using c2_lincomb 1 (-1) hf hg
private lemma c2_quadLift_slice (a b : ℝ → ℝ) (t : ℝ) :
    IsC2On (Icc 0 1) (fun x ↦ quadLift a b x t) :=
  have h1 : deriv (fun x ↦ quadLift a b x t) = fun x ↦ (2 * x - 1) * b t :=
    funext fun x ↦ (hasDerivAt_quadLift_x a b x t).deriv
  have h2 : deriv (deriv (fun x ↦ quadLift a b x t)) = fun _ ↦ 2 * b t := h1 ▸ funext fun x ↦
    (by simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).mul_const (b t) :
      HasDerivAt (fun y : ℝ ↦ (2 * y - 1) * b t) (2 * b t) x).deriv
  ⟨fun x ↦ (hasDerivAt_quadLift_x a b x t).differentiableAt,
    h1 ▸ ((differentiable_id.const_mul 2).sub (differentiable_const 1)).mul_const _,
    h2 ▸ continuousOn_const⟩
private lemma isC2On_Icc_differentiableOn_derivWithin {f : ℝ → ℝ} (hf : IsC2On (Icc 0 1) f) :
    DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1) :=
  hf.2.1.differentiableOn.congr fun x hx ↦
    (hf.1 x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
private lemma isC2On_Icc_continuousOn_derivWithin2 {f : ℝ → ℝ} (hf : IsC2On (Icc 0 1) f) :
    ContinuousOn (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
  have hd1 : Set.EqOn (derivWithin f (Icc 0 1)) (deriv f) (Icc 0 1) := fun x hx ↦
    (hf.1 x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  hf.2.2.congr fun x hx ↦
    (((hf.2.1 x).hasDerivAt.hasDerivWithinAt.congr hd1 (hd1 hx)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx))
/-- Under (11a)–(11b) and $C^2([0, 1])$ initial data, `trackingLiftedInit` lies in
`InOperatorDomain P`. -/
theorem trackingLiftedInit_inOperatorDomain {N : ℕ} [NeZero N] {P : MASParams N}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {qHat : Fin N → ℝ → ℝ → ℝ}
    (hcc : SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (hqHat0 : ∀ i : Fin N, qHat i 0 0 = qHat₀ i 0) (hu₀ : ∀ i, IsC2On (Icc 0 1) (u₀ i))
    (huRef₀ : IsC2On (Icc 0 1) uRef₀) : InOperatorDomain P
      (trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat) :=
  have hinit (i : Fin N) : trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat i =
      fun x ↦ u₀ i x - uRef₀ x - quadLift (trackingBoundaryQ q d₀ qHat i) (fun s ↦
        (boundaryCouplingMatrix P).mulVec (fun j ↦ trackingBoundaryQ q d₀ qHat j s) i +
        d₁ i s) x 0 :=
    funext fun _ ↦ by
      rw [trackingLiftedInit_def, trackingErrorInit_def, trackingLiftH_def, quadLift_def]
  let hc2 i : IsC2On (Icc 0 1) (trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat i) :=
    (hinit i).symm ▸ c2_sub (c2_sub (hu₀ i) huRef₀) (c2_quadLift_slice
      (trackingBoundaryQ q d₀ qHat i) (fun s ↦ (boundaryCouplingMatrix P).mulVec
        (fun j ↦ trackingBoundaryQ q d₀ qHat j s) i + d₁ i s) 0)
  ⟨fun i ↦ (hc2 i).1.differentiableOn,
    fun i ↦ isC2On_Icc_differentiableOn_derivWithin (hc2 i),
    fun i ↦ isC2On_Icc_continuousOn_derivWithin2 (hc2 i),
    fun i ↦ (trackingLiftedInit_compatibility hcc hqHat0 (fun j ↦ (hu₀ j).1) huRef₀.1 i).1,
    fun i ↦ ((hc2 i).1 1).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩) |>.trans
      (trackingLiftedInit_compatibility hcc hqHat0 (fun j ↦ (hu₀ j).1) huRef₀.1 i).2⟩

private lemma quadLift_source_c1_t {N : ℕ} (P : MASParams N) {a b : ℝ → ℝ}
    (ha : IsC2On (Ici 0) a) (hb : IsC2On (Ici 0) b) :
    let G := fun x t ↦
      P.α * partialXX (quadLift a b) x t - P.lam * quadLift a b x t - partialT (quadLift a b) x t
    ContinuousOn (Function.uncurry G) qBarInfty ∧
      (∀ x ∈ Icc (0 : ℝ) 1, DifferentiableOn ℝ (fun t ↦ G x t) (Ici 0)) ∧
      ContinuousOn (Function.uncurry (partialT G)) qBarInfty := by
  intro G
  let G_ext : ℝ → ℝ → ℝ := fun x t ↦ (2 * P.α) * b t - P.lam * a t - deriv a t -
    (x ^ 2 - x) * (P.lam * b t + deriv b t)
  have hG : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), G x t = G_ext x t := fun x hx t ht ↦ by
    have hdt : partialT (quadLift a b) x t = deriv a t + (x ^ 2 - x) * deriv b t :=
      partialT_eq_of_hasDerivAt ht (((ha.1 t).hasDerivAt.add
        ((hb.1 t).hasDerivAt.const_mul (x ^ 2 - x))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ quadLift_def _ _ _ _))
    simp only [G, G_ext, partialXX_quadLift _ _ hx, quadLift_def, hdt]; ring
  have hcont {a₁ a₂ b₁ b₂ : ℝ → ℝ} (ha₁ : ContinuousOn a₁ (Ici 0)) (ha₂ : ContinuousOn a₂ (Ici 0))
      (hb₁ : ContinuousOn b₁ (Ici 0)) (hb₂ : ContinuousOn b₂ (Ici 0)) : ContinuousOn
      (fun p : ℝ × ℝ ↦ (2 * P.α) * b₁ p.2 - P.lam * a₁ p.2 - a₂ p.2 -
        (p.1 ^ 2 - p.1) * (P.lam * b₁ p.2 + b₂ p.2)) qBarInfty :=
    let hc {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2)
      qBarInfty := hg.comp continuousOn_snd fun _ hp ↦ hp.2
    ((((hc hb₁).const_mul _).fun_sub ((hc ha₁).const_mul _)).fun_sub (hc ha₂)).fun_sub <|
      ((continuous_fst.pow 2).sub continuous_fst).continuousOn.fun_mul
        (((hc hb₁).const_mul _).fun_add (hc hb₂))
  have hG_ext_hd x t : HasDerivAt (fun s ↦ G_ext x s)
      ((2 * P.α) * deriv b t - P.lam * deriv a t - deriv (deriv a) t -
        (x ^ 2 - x) * (P.lam * deriv b t + deriv (deriv b) t)) t :=
    ((((hb.1 t).hasDerivAt.const_mul _).sub
      ((ha.1 t).hasDerivAt.const_mul _)).sub (ha.2.1 t).hasDerivAt).sub
      ((((hb.1 t).hasDerivAt.const_mul _).add (hb.2.1 t).hasDerivAt).const_mul _)
  have hG' : ContinuousOn (Function.uncurry (partialT G)) qBarInfty := by
    refine (hcont ha.2.1.continuous.continuousOn ha.2.2 hb.2.1.continuous.continuousOn
      hb.2.2).congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    dsimp only [Function.uncurry]; rw [partialT_def]
    exact ((hG_ext_hd x t).hasDerivWithinAt.congr (fun s hs ↦ hG x hx s hs)
      (hG x hx t ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  exact ⟨(hcont ha.1.continuous.continuousOn ha.2.1.continuous.continuousOn
      hb.1.continuous.continuousOn hb.2.1.continuous.continuousOn).congr
      fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ hG x hx t ht,
    fun x hx t ht ↦ (((hG_ext_hd x t).hasDerivWithinAt.congr (fun s hs ↦ hG x hx s hs)
      (hG x hx t ht)).differentiableWithinAt),
    hG'⟩
/-- Sufficient $C^2_t$ boundary / $C^1_t$ source criterion giving
`trackingLiftedF ∈ C^1([0, ∞); StateSpaceL2 N)`. -/
theorem trackingLiftedF_c1_stateSpaceL2 {N : ℕ} [NeZero N] (P : MASParams N)
    {qHat f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} (hf : ∀ i, ContinuousOn
      (Function.uncurry (f i)) qBarInfty)
    (hf_t : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableOn ℝ (fun s ↦ f i x s) (Ici 0))
    (hf_dt : ∀ i, ContinuousOn (Function.uncurry (partialT (f i))) qBarInfty)
    (hq : ∀ i, IsC2On (Ici 0) (q i)) (hd₀ : ∀ i, IsC2On (Ici 0) (d₀ i))
    (hd₁ : ∀ i, IsC2On (Ici 0) (d₁ i)) (hqHat : ∀ i, IsC2On (Ici 0) (fun s ↦ qHat i 0 s)) :
    ∃ F' : ℝ → StateSpaceL2 N, IsC1L2
      (fun s ↦ toStateSpaceL2 (fun i x ↦ trackingLiftedF P qHat f q d₀ d₁ i x s)) F' := by
  have hQ j : IsC2On (Ici 0) (trackingBoundaryQ q d₀ qHat j) := by
    rw [show trackingBoundaryQ q d₀ qHat j = fun s ↦ q j s + d₀ j s - qHat j 0 s from
      funext fun _ ↦ trackingBoundaryQ_def _ _ _ _ _]
    exact c2_sub (c2_add (hq j) (hd₀ j)) (hqHat j)
  have hb_c2 (i : Fin N) : IsC2On (Ici 0) (fun s ↦ (boundaryCouplingMatrix P).mulVec
      (fun j ↦ trackingBoundaryQ q d₀ qHat j s) i + d₁ i s) := by
    rw [show (fun s ↦ (boundaryCouplingMatrix P).mulVec (fun j ↦ trackingBoundaryQ q d₀ qHat j s)
        i + d₁ i s) = fun s ↦ (-P.l * trackingBoundaryQ q d₀ qHat i s + P.k i *
        trackingBoundaryQ q d₀ qHat (prevAgent i) s) + d₁ i s from
      funext fun s ↦ by rw [boundaryCouplingMatrix_mulVec_apply]]
    exact c2_add (c2_lincomb (-P.l) (P.k i) (hQ i) (hQ (prevAgent i))) (hd₁ i)
  have hHLift (i : Fin N) : quadLift (trackingBoundaryQ q d₀ qHat i) (fun s ↦
      (boundaryCouplingMatrix P).mulVec (fun j ↦ trackingBoundaryQ q d₀ qHat j s) i + d₁ i s) =
      trackingLiftH P q d₀ d₁ qHat i :=
    funext fun _ ↦ funext fun _ ↦ by rw [trackingLiftH_def, quadLift_def]
  have hG (i : Fin N) := hHLift i ▸ quadLift_source_c1_t P (hQ i) (hb_c2 i)
  have hF i : trackingLiftedF P qHat f q d₀ d₁ i = fun x t ↦ f i x t + (P.α * partialXX
      (trackingLiftH P q d₀ d₁ qHat i) x t - P.lam * trackingLiftH P q d₀ d₁ qHat i x t -
      partialT (trackingLiftH P q d₀ d₁ qHat i) x t) :=
    funext fun _ ↦ funext fun _ ↦ by rw [trackingLiftedF_def]; ring
  have hFdt_eq i x (hx : x ∈ Icc (0 : ℝ) 1) t (ht : 0 ≤ t) :
      partialT (trackingLiftedF P qHat f q d₀ d₁ i) x t =
      partialT (f i) x t + partialT (fun x t ↦ P.α * partialXX (trackingLiftH P q d₀ d₁ qHat i) x t
        - P.lam * trackingLiftH P q d₀ d₁ qHat i x t -
        partialT (trackingLiftH P q d₀ d₁ qHat i) x t) x t := by
    rw [partialT_def, partialT_def, partialT_def, hF i]
    exact derivWithin_fun_add (hf_t i x hx t ht) ((hG i).2.1 x hx t ht)
  have hFdt i : ContinuousOn (Function.uncurry (partialT (trackingLiftedF P qHat f q d₀ d₁ i)))
      qBarInfty :=
    ((hf_dt i).fun_add (hG i).2.2).congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ by
      dsimp only [Function.uncurry]; exact hFdt_eq i x hx t ht
  exact ⟨fun t ↦ toStateSpaceL2 (fun i x ↦ partialT (trackingLiftedF P qHat f q d₀ d₁ i) x t),
    toStateSpaceL2_continuousOn hFdt, fun t ht ↦ toStateSpaceL2_hasDerivWithinAt
      (fun i ↦ hF i ▸ (hf i).fun_add (hG i).1)
      (fun i x hx ↦ hF i ▸ (hf_t i x hx).add ((hG i).2.1 x hx)) hFdt ht⟩

/-- **Theorem 4.1 (repaired classical solvability)** on
genuine `SobolevH201` initial data, $C^2([0, \infty))$ boundary inputs, and $C^1([0, \infty); L^2)$
forcing, with full $C(\mathbb{R}_{\ge 0}; H^2(0, 1)) \cap C^1(\mathbb{R}_{\ge 0}; L^2(0, 1))$
PDE, boundary-condition, initial-condition, and uniqueness guarantees. -/
theorem theorem_4_1_repaired_well_posedness {N : ℕ} [NeZero N] (P : MASParams N)
    (uTilde₀ : Fin N → SobolevH201) {q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ}
    {fL2 : Fin N → ℝ → ScalarL2} (hq : ∀ i, IsC2OnIci (q i)) (hd₀ : ∀ i, IsC2OnIci (d₀ i))
    (hd₁ : ∀ i, IsC2OnIci (d₁ i)) (hqHat : ∀ i, IsC2OnIci (qHatTrace i))
    (hf : ∀ i, IsC1OnIci (fL2 i))
    (hcc_left : ∀ i : Fin N, evalZeroH2L (uTilde₀ i) = q i 0 + d₀ i 0 - qHatTrace i 0)
    (hcc_right : ∀ i : Fin N, evalOneDerivH2L (uTilde₀ i) =
      -P.l * evalOneH2L (uTilde₀ i) + P.k i * evalOneH2L (uTilde₀ (prevAgent i)) + d₁ i 0) :
    let F := trackingLiftedFL2 P q d₀ d₁ qHatTrace fL2
    let Φ₀ : StateSpaceL2 N := WithLp.toLp 2 fun i ↦
      valH2L (uTilde₀ i - trackingLiftH2 P q d₀ d₁ qHatTrace i 0)
    let Φ := (semigroupA P).duhamel F Φ₀
    let uTilde i t := h2OfL2 (Φ t i) + trackingLiftH2 P q d₀ d₁ qHatTrace i t
    WellPosedClassical (opAL2 P) F Φ₀ Φ ∧
      (∀ t : ℝ, 0 ≤ t → Φ t ∈ (opAL2 P).domain) ∧
      IsH2TrackingErrorSolution P uTilde qHatTrace fL2 q d₀ d₁ uTilde₀ ∧
      ∀ v : Fin N → ℝ → SobolevH201,
        IsH2TrackingErrorSolution P v qHatTrace fL2 q d₀ d₁ uTilde₀ →
        ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → v i t = uTilde i t := by
  intro F Φ₀ Φ uTilde
  have hF := isC1OnIci_trackingLiftedFL2 P hq hd₀ hd₁ hqHat hf
  have hwp := prop_4_1_lifted_cauchy_well_posedness P hF
    (fun i ↦ uTilde₀ i - trackingLiftH2 P q d₀ d₁ qHatTrace i 0)
    (fun i ↦ by rw [map_sub, evalZeroH2L_trackingLiftH2, hcc_left i, sub_self])
    (fun i ↦ by
      rw [map_sub, map_sub, map_sub, evalOneDerivH2L_trackingLiftH2, hcc_right i,
        evalOneH2L_trackingLiftH2, evalOneH2L_trackingLiftH2]
      ring)
  have hh2 := theorem_4_1_h2_well_posedness P uTilde₀ hq hd₀ hd₁ hqHat hf hcc_left hcc_right
  exact ⟨hwp.1, hwp.2.1, hh2.1, hh2.2⟩

/-- **Theorem 4.1 (via `H2CompatibilityConditions`)**:
specialization of `theorem_4_1_repaired_well_posedness` to `uTilde₀ i = u₀ i - uRef₀` under
(11a)–(11b). -/
theorem theorem_4_1_repaired_well_posedness_of_compat {N : ℕ} [NeZero N] (P : MASParams N)
    (u₀ v₀ qHat₀ : Fin N → SobolevH201) (uRef₀ : SobolevH201)
    {q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {fL2 : Fin N → ℝ → ScalarL2}
    (hcc : H2CompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (hqHat0 : ∀ i : Fin N, qHatTrace i 0 = evalZeroH2L (qHat₀ i))
    (hq : ∀ i, IsC2OnIci (q i)) (hd₀ : ∀ i, IsC2OnIci (d₀ i))
    (hd₁ : ∀ i, IsC2OnIci (d₁ i)) (hqHat : ∀ i, IsC2OnIci (qHatTrace i))
    (hf : ∀ i, IsC1OnIci (fL2 i)) :
    let uTilde₀ i := u₀ i - uRef₀
    let F := trackingLiftedFL2 P q d₀ d₁ qHatTrace fL2
    let Φ₀ : StateSpaceL2 N := WithLp.toLp 2 fun i ↦
      valH2L (uTilde₀ i - trackingLiftH2 P q d₀ d₁ qHatTrace i 0)
    let Φ := (semigroupA P).duhamel F Φ₀
    let uTilde i t := h2OfL2 (Φ t i) + trackingLiftH2 P q d₀ d₁ qHatTrace i t
    WellPosedClassical (opAL2 P) F Φ₀ Φ ∧
      (∀ t : ℝ, 0 ≤ t → Φ t ∈ (opAL2 P).domain) ∧
      IsH2TrackingErrorSolution P uTilde qHatTrace fL2 q d₀ d₁ uTilde₀ ∧
      ∀ v : Fin N → ℝ → SobolevH201,
        IsH2TrackingErrorSolution P v qHatTrace fL2 q d₀ d₁ uTilde₀ →
        ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → v i t = uTilde i t :=
  theorem_4_1_repaired_well_posedness P (fun i ↦ u₀ i - uRef₀) hq hd₀ hd₁ hqHat hf
    (fun i ↦ by rw [hcc.cc_tracking_left i, hqHat0 i]) hcc.cc_tracking_right

/-! ### Section 4: Theorem 4.3 -/

private lemma c1_slice_of_parabolic {u : ℝ → ℝ → ℝ} (hu : IsClassicalParabolicField u)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : IsC1OnIci (fun t ↦ u x t) :=
  ⟨hu.differentiable_t x hx,
    by simpa only [partialT_def] using qBar_time_c hu.continuousOn_partialT hx⟩
theorem IsObserverErrorSolution.toIsLiftedScalarNRSolution {N : ℕ} {P : MASParams N}
    {qTilde f : ℝ → ℝ → ℝ} {qTilde₀ : ℝ → ℝ} (hsol : IsObserverErrorSolution P qTilde f qTilde₀) :
    IsLiftedScalarNRSolution P qTilde f qTilde₀ :=
  ⟨hsol.regularity, hsol.pde, hsol.bc_left, hsol.bc_right, hsol.ic⟩

/-- **Theorem 4.3 (lifted decomposition & $H^2$ membership)**. -/
theorem theorem_4_2_closed_loop_equivalence {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (hr : IsC1OnIci r) (hq : ∀ i, IsC1OnIci (q i))
    (hd₀ : ∀ i, IsC1OnIci (d₀ i)) (hd₁ : ∀ i, IsC1OnIci (d₁ i)) :
    let ΦRef := refLiftedPhi P uRef r; let U₀ := controlU0 r qHat d₀
    let U₁ := controlU1 P u uRef d₁; let qT := observerErrorField u v qHat
    let ΦTr := trackingLiftedPhi P (trackingError u uRef) qHat q d₀ d₁
    let ΦW := fun i ↦ decoupledWLiftedPhi P (decoupledW u v i) q i
    let ΦAux := fun i ↦ auxLiftedPhi P v U₀ U₁ i
    IsLiftedScalarDRSolution P ΦRef (refLiftedF P r) (refLiftedInit P uRef₀ r) ∧
      IsLiftedTrackingSolution P ΦTr (trackingLiftedF P qHat f q d₀ d₁)
        (trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat) ∧
      (∀ i : Fin N, IsLiftedScalarDRSolution P (ΦW i) (decoupledWLiftedF P f q i)
          (decoupledWLiftedInit P (decoupledWInit u₀ v₀ i) q i) ∧
        IsLiftedScalarDRSolution P (ΦAux i) (auxLiftedF P U₀ U₁ i) (auxLiftedInit P v₀ U₀ U₁ i) ∧
        IsLiftedScalarNRSolution P (qT i) (f i) (observerErrorInit u₀ v₀ qHat₀ i)) ∧
      (∀ t : ℝ, 0 ≤ t → toScalarL2 (fun x ↦ ΦRef x t) ∈ (opRefL2 P).domain ∧
        toStateSpaceL2 (fun i x ↦ ΦTr i x t) ∈ (opAL2 P).domain ∧ ∀ i : Fin N,
          toScalarL2 (fun x ↦ ΦW i x t) ∈ (opRefL2 P).domain ∧
          toScalarL2 (fun x ↦ ΦAux i x t) ∈ (opRefL2 P).domain ∧
          toScalarL2 (fun x ↦ qT i x t) ∈ (opObsL2 P).domain) := by
  have htr := (trackingLiftedPhi_iff_c1 P hq hd₀ hd₁
    fun i ↦ (hcl.obs_sol i).regularity).mp hcl.toIsTrackingErrorSolution
  have hRef := (refLiftedPhi_iff P hcl.ref_sol.continuousOn_r hr.1 hr.2).mp hcl.ref_sol
  have hW i := (decoupledWLiftedPhi_iff P i (hcl.continuousOn_q i) (hq i).1
    (hq i).2).mp (hcl.toIsDecoupledWSystemSolution i)
  have hU₀ i : IsC1OnIci (controlU0 r qHat d₀ i) := by
    rw [show controlU0 r qHat d₀ i = fun t ↦ r t - qHat i 0 t + d₀ i t from
      funext fun _ ↦ controlU0_def _ _ _ _ _]
    exact (hr.sub (c1_slice_of_parabolic (hcl.obs_sol i).regularity ⟨le_rfl, zero_le_one⟩)).add
      (hd₀ i)
  have hU₁ i : IsC1OnIci (controlU1 P u uRef d₁ i) := by
    rw [show controlU1 P u uRef d₁ i = fun t ↦ P.k i • (u (prevAgent i) 1 t - uRef 1 t) + d₁ i t
      from funext fun _ ↦ by rw [controlU1_def, smul_eq_mul]]
    exact (((c1_slice_of_parabolic (hcl.agent_sol (prevAgent i)).regularity
      ⟨zero_le_one, le_rfl⟩).sub (c1_slice_of_parabolic hcl.ref_sol.regularity
      ⟨zero_le_one, le_rfl⟩)).const_smul (P.k i)).add (hd₁ i)
  have hAux i := (auxLiftedPhi_iff P i (hU₀ i).1.continuousOn (hU₁ i).1.continuousOn
    (hU₀ i).1 (hU₁ i).1 (hU₀ i).2 (hU₁ i).2).mp (hcl.aux_sol i)
  have hObs i := (hcl.toIsObserverErrorSolution i).toIsLiftedScalarNRSolution
  exact ⟨hRef, htr.1, fun i ↦ ⟨hW i, hAux i, hObs i⟩, fun _ ht ↦
    ⟨(hRef.inDomain ht).mem_opRefL2_domain P, (htr.1.inDomain ht).mem_opAL2_domain P,
      fun i ↦ ⟨((hW i).inDomain ht).mem_opRefL2_domain P,
        ((hAux i).inDomain ht).mem_opRefL2_domain P, ((hObs i).inDomain ht).mem_opObsL2_domain P⟩⟩⟩

private lemma continuousOn_refLiftedF {N : ℕ} (P : MASParams N) {g : ℝ → ℝ} (hg : IsC1OnIci g) :
    ContinuousOn (Function.uncurry (refLiftedF P g)) qBarInfty := by
  have hH := refLiftH_regularity P hg.1.continuousOn hg.1 hg.2
  rw [show Function.uncurry (refLiftedF P g) = fun p : ℝ × ℝ ↦ P.α * partialXX (refLiftH P g)
      p.1 p.2 - P.lam * refLiftH P g p.1 p.2 - partialT (refLiftH P g) p.1 p.2 from
    funext fun ⟨_, _⟩ ↦ refLiftedF_def P g _ _]
  exact ((hH.continuousOn_partialXX.const_mul P.α).fun_sub
    (hH.continuousOn.const_mul P.lam)).fun_sub hH.continuousOn_partialT
private lemma lifted_scalar_uniqueness {A : ScalarL2 →ₗ.[ℝ] ScalarL2}
    {S : ContractionSemigroup ScalarL2} (hgen : S.toStronglyContinuousSemigroup.generator = A)
    {φ₁ φ₂ F : ℝ → ℝ → ℝ} {φ₀ : ℝ → ℝ} (h₁r : IsClassicalParabolicField φ₁)
    (h₂r : IsClassicalParabolicField φ₂) (hc1 : IsInhomogeneousClassicalSolution A (fun t ↦
      toScalarL2 (fun x ↦ F x t)) (toScalarL2 φ₀) (fun t ↦ toScalarL2 (fun x ↦ φ₁ x t)))
    (hc2 : IsInhomogeneousClassicalSolution A (fun t ↦ toScalarL2 (fun x ↦ F x t))
      (toScalarL2 φ₀) (fun t ↦ toScalarL2 (fun x ↦ φ₂ x t))) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → φ₁ x t = φ₂ x t := fun x hx t ht ↦ by
  rw [← hgen] at hc1 hc2; exact toScalarL2_injective_continuousOn
    (h₁r.continuousOn_slice ht) (h₂r.continuousOn_slice ht) (hc1.unique hc2 ht) x hx
private lemma eq_derivWithin_of_eqOn_Ici {g₁ g₂ : ℝ → ℝ}
    (h₁ : DifferentiableOn ℝ g₁ (Ici 0)) (heq : Set.EqOn g₁ g₂ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin g₁ (Ici 0) t = derivWithin g₂ (Ici 0) t :=
  (((h₁ t ht).hasDerivWithinAt.congr (fun _ hs ↦ (heq hs).symm)
    (heq ht).symm).derivWithin (uniqueDiffOn_Ici 0 t ht)).symm

/-- **Theorem 4.3 (causal classical uniqueness)**. -/
theorem theorem_4_2_classical_uniqueness {N : ℕ} [NeZero N] (P : MASParams N)
    {u₁ u₂ v₁ v₂ qHat₁ qHat₂ : Fin N → ℝ → ℝ → ℝ} {uRef₁ uRef₂ : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl₁ : IsClosedLoopSolution P u₁ v₁ qHat₁ uRef₁ f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (hcl₂ : IsClosedLoopSolution P u₂ v₂ qHat₂ uRef₂ f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (hr : IsC1OnIci r) (hq : ∀ i, IsC1OnIci (q i))
    (hd₀ : ∀ i, IsC1OnIci (d₀ i)) (hd₁ : ∀ i, IsC1OnIci (d₁ i)) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → uRef₁ x t = uRef₂ x t ∧ ∀ i : Fin N,
      u₁ i x t = u₂ i x t ∧ v₁ i x t = v₂ i x t ∧ qHat₁ i x t = qHat₂ i x t := by
  have hdec {u' v' qHat' uRef'}
      (h : IsClosedLoopSolution P u' v' qHat' uRef' f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀) :=
    theorem_4_2_closed_loop_equivalence P h hr hq hd₀ hd₁
  have hdec₁ := hdec hcl₁; have hdec₂ := hdec hcl₂
  have huRef_eq x (hx : x ∈ Icc (0 : ℝ) 1) t (ht : 0 ≤ t) : uRef₁ x t = uRef₂ x t := by
    have hFr := continuousOn_refLiftedF P hr
    have heq := lifted_scalar_uniqueness (semigroupRef_generator P) hdec₁.1.regularity
      hdec₂.1.regularity (hdec₁.1.toIsInhomogeneousClassicalSolution hFr)
      (hdec₂.1.toIsInhomogeneousClassicalSolution hFr) x hx t ht
    rw [refLiftedPhi_def, refLiftedPhi_def] at heq; linarith
  have hw_eq i x (hx : x ∈ Icc (0 : ℝ) 1) t (ht : 0 ≤ t) :
      decoupledW u₁ v₁ i x t = decoupledW u₂ v₂ i x t := by
    have hFW_c : ContinuousOn (Function.uncurry (decoupledWLiftedF P f q i)) qBarInfty := by
      rw [show Function.uncurry (decoupledWLiftedF P f q i) = fun p : ℝ × ℝ ↦ f i p.1 p.2 +
          refLiftedF P (q i) p.1 p.2 from funext fun ⟨a, b⟩ ↦ decoupledWLiftedF_def P f q i a b]
      exact (hcl₁.agent_sol i).continuousOn_f.fun_add (continuousOn_refLiftedF P (hq i))
    have heq := lifted_scalar_uniqueness (semigroupRef_generator P) (hdec₁.2.2.1 i).1.regularity
      (hdec₂.2.2.1 i).1.regularity ((hdec₁.2.2.1 i).1.toIsInhomogeneousClassicalSolution hFW_c)
      ((hdec₂.2.2.1 i).1.toIsInhomogeneousClassicalSolution hFW_c) x hx t ht
    dsimp only at heq; rw [decoupledWLiftedPhi_def, decoupledWLiftedPhi_def] at heq; linarith
  have hqHat_eq i x (hx : x ∈ Icc (0 : ℝ) 1) t (ht : 0 ≤ t) : qHat₁ i x t = qHat₂ i x t := by
    have hqT := lifted_scalar_uniqueness (semigroupObs_generator P)
      (hdec₁.2.2.1 i).2.2.regularity (hdec₂.2.2.1 i).2.2.regularity
      ((hdec₁.2.2.1 i).2.2.toIsInhomogeneousClassicalSolution (hcl₁.agent_sol i).continuousOn_f)
      ((hdec₂.2.2.1 i).2.2.toIsInhomogeneousClassicalSolution (hcl₁.agent_sol i).continuousOn_f)
      x hx t ht
    rw [qHat_eq_decoupledW_sub_observerErrorField u₁ v₁ qHat₁,
      qHat_eq_decoupledW_sub_observerErrorField u₂ v₂ qHat₂, hw_eq i x hx t ht, hqT]
  have hH_reg1 i := trackingLiftH_reg_c1 P hq hd₀ hd₁ (fun j ↦ (hcl₁.obs_sol j).regularity) i
  have hH_reg2 i := trackingLiftH_reg_c1 P hq hd₀ hd₁ (fun j ↦ (hcl₂.obs_sol j).regularity) i
  have hH_eq i x t (ht : 0 ≤ t) :
      trackingLiftH P q d₀ d₁ qHat₁ i x t = trackingLiftH P q d₀ d₁ qHat₂ i x t := by
    have hQ j : trackingBoundaryQ q d₀ qHat₁ j t = trackingBoundaryQ q d₀ qHat₂ j t := by
      rw [trackingBoundaryQ_def, trackingBoundaryQ_def, hqHat_eq j 0 ⟨le_rfl, zero_le_one⟩ t ht]
    rw [trackingLiftH_def, trackingLiftH_def, hQ i,
      show (fun j ↦ trackingBoundaryQ q d₀ qHat₁ j t) = fun j ↦ trackingBoundaryQ q d₀ qHat₂ j t
        from funext hQ]
  have hF_eq : Set.EqOn
      (fun t ↦ toStateSpaceL2 (fun i x ↦ trackingLiftedF P qHat₂ f q d₀ d₁ i x t))
      (fun t ↦ toStateSpaceL2 (fun i x ↦ trackingLiftedF P qHat₁ f q d₀ d₁ i x t)) (Ici 0) :=
    fun t ht ↦ PiLp.ext fun i ↦ by
      simp only [toStateSpaceL2_apply]
      exact toScalarL2_eq_of_eqOn_Ioo
        (qBar_slice_c (continuousOn_trackingLiftedF P (fun j ↦ (hcl₂.agent_sol j).continuousOn_f)
          hq hd₀ hd₁ (fun j ↦ (hcl₂.obs_sol j).regularity) i) ht)
        (qBar_slice_c (continuousOn_trackingLiftedF P (fun j ↦ (hcl₁.agent_sol j).continuousOn_f)
          hq hd₀ hd₁ (fun j ↦ (hcl₁.obs_sol j).regularity) i) ht)
        fun x hx ↦ by
          have h1 : (fun z ↦ trackingLiftH P q d₀ d₁ qHat₂ i z t) =
              fun z ↦ trackingLiftH P q d₀ d₁ qHat₁ i z t :=
            funext fun z ↦ (hH_eq i z t ht).symm
          rw [trackingLiftedF_def, trackingLiftedF_def, hH_eq i x t ht, partialXX_def,
            partialXX_def]
          simp_rw [partialX_def]
          rw [h1, partialT_def, partialT_def,
            eq_derivWithin_of_eqOn_Ici ((hH_reg2 i).differentiable_t x (Ioo_subset_Icc_self hx))
              (fun s hs ↦ (hH_eq i x s hs).symm) ht]
  have hΦ₀_eq : toStateSpaceL2 (trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat₂) =
      toStateSpaceL2 (trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat₁) :=
    PiLp.ext fun i ↦ by
      simp only [toStateSpaceL2_apply]
      exact congrArg toScalarL2 <| funext fun x ↦ by
        rw [trackingLiftedInit_def, trackingLiftedInit_def, hH_eq i x 0 le_rfl]
  have hcls1 := hdec₁.2.1.toIsInhomogeneousClassicalSolution <| continuousOn_trackingLiftedF P
    (fun i ↦ (hcl₁.agent_sol i).continuousOn_f) hq hd₀ hd₁
    fun i ↦ (hcl₁.obs_sol i).regularity
  have hcls2 := (hdec₂.2.1.toIsInhomogeneousClassicalSolution <| continuousOn_trackingLiftedF P
    (fun i ↦ (hcl₂.agent_sol i).continuousOn_f) hq hd₀ hd₁
    fun i ↦ (hcl₂.obs_sol i).regularity).congr hF_eq fun _ _ ↦ rfl
  rw [hΦ₀_eq] at hcls2; rw [← semigroupA_generator P] at hcls1 hcls2
  have huniq := hcls1.unique hcls2; intro x hx t ht; refine ⟨huRef_eq x hx t ht, fun i ↦ ?_⟩
  have htr_eq := toStateSpaceL2_injective_continuousOn (fun j ↦ (hdec₁.2.1.regularity
    j).continuousOn_slice ht) (fun j ↦ (hdec₂.2.1.regularity j).continuousOn_slice ht)
    (huniq ht) i x hx
  rw [trackingLiftedPhi_def, trackingLiftedPhi_def, hH_eq i x t ht, trackingError_def,
    trackingError_def, huRef_eq x hx t ht] at htr_eq
  have hu_eq : u₁ i x t = u₂ i x t := by linarith
  have hw := hw_eq i x hx t ht; rw [decoupledW_def, decoupledW_def, hu_eq] at hw
  exact ⟨hu_eq, by linarith, hqHat_eq i x hx t ht⟩

theorem obsTraceZero_eq_eval {N : ℕ} (P : MASParams N) {ψ : ℝ → ℝ}
    (hψ : InScalarNROperatorDomain P ψ) :
    obsTraceZero P ⟨toScalarL2 ψ, hψ.mem_opObsL2_domain P⟩ = ψ 0 := by
  let u : (opObsL2 P).domain := ⟨toScalarL2 ψ, hψ.mem_opObsL2_domain P⟩
  let uH := weakSolOfForm (W1p.valueL (mu := volume) (Omega := interval01) (p := 2))
    (isCoercive_formObs P zero_le_one) (u.1 - opObsL2 P u)
  have hψc : ContinuousOn ψ (Icc 0 1) := hψ.differentiable_x.continuousOn
  have hval : (W1p.value uH : ℝ → ℝ) =ᵐ[volume.restrict (interval01 : Set ℝ)] ψ :=
    (congrArg (fun z : ScalarL2 ↦ (z : ℝ → ℝ)) (obsTraceZero_value_eq P u)).symm ▸
      toScalarL2_ae_eq hψc
  have hrep_c : Continuous (fun x ↦ W1p.intervalRepresentativeL (p := 2) zero_lt_one uH
      (projIcc 0 1 zero_le_one x)) :=
    (W1p.intervalRepresentativeL (p := 2) zero_lt_one uH).continuous.comp continuous_projIcc
  have heq := (Measure.eqOn_open_of_ae_eq ((W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      uH).symm.trans hval) isOpen_Ioo (hrep_c.continuousOn.mono (subset_univ _))
    (hψc.mono Ioo_subset_Icc_self)).of_subset_closure
    hrep_c.continuousOn hψc Ioo_subset_Icc_self
    (by simp [closure_Ioo zero_ne_one])
  have h0 := heq (left_mem_Icc.2 zero_le_one)
  dsimp only at h0
  rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)] at h0
  rw [obsTraceZero_def, obsTraceCLM_def, ContinuousLinearMap.comp_apply, evalZeroL_apply]
  exact h0

theorem obsTraceZeroVal_continuousOn {N : ℕ} (P : MASParams N) {f u : ℝ → ScalarL2}
    {x₀ : ScalarL2} (hf : ContinuousOn f (Ici 0))
    (hu : IsInhomogeneousClassicalSolution (opObsL2 P) f x₀ u) :
    ContinuousOn (fun t ↦ obsTraceZeroVal P (u t)) (Ici 0) := by
  let L : ScalarL2 →L[ℝ] ℝ := obsTraceCLM P
  obtain ⟨_, u', hu'_cont, hderiv⟩ := isInhomogeneousClassicalSolution_iff.mp hu
  refine (L.continuous.continuousOn.comp ((hu.continuousOn).sub (hu'_cont.sub hf))
    fun _ _ ↦ Set.mem_univ _).congr fun t ht ↦ ?_
  obtain ⟨hut, _, heq⟩ := hderiv t ht
  rw [obsTraceZeroVal_of_mem P hut, obsTraceZero_def]
  dsimp only [Function.comp_apply, Pi.sub_apply, L]
  rw [heq, add_sub_cancel_right]

theorem causalObsTrace_continuousOn {N : ℕ} (P : MASParams N) (q : Fin N → ℝ → ℝ)
    (fL2 : Fin N → ℝ → ScalarL2) (qTilde₀ : Fin N → ScalarL2) (i : Fin N)
    (hq : ContinuousOn (q i) (Ici 0)) (hf : IsC1OnIci (fL2 i))
    (hqTilde₀ : qTilde₀ i ∈ (opObsL2 P).domain) :
    ContinuousOn (causalObsTrace P q fL2 qTilde₀ i) (Ici 0) :=
  (hq.sub (obsTraceZeroVal_continuousOn P hf.continuousOn
    (contraction_classical_well_posedness (semigroupObs P) (semigroupObs_generator P)
      hf hqTilde₀).1.1)).congr fun t _ ↦ by rw [causalObsTrace_def]; rfl

theorem decoupledWInit_compatibility {N : ℕ} [NeZero N] {P : MASParams N}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    (hcc : SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (hu₀ : ∀ i, Differentiable ℝ (u₀ i)) (hv₀ : ∀ i, Differentiable ℝ (v₀ i))
    (huRef₀ : Differentiable ℝ uRef₀) (i : Fin N) : decoupledWInit u₀ v₀ i 0 = q i 0 ∧
      deriv (decoupledWInit u₀ v₀ i) 1 = -P.l * decoupledWInit u₀ v₀ i 1 := by
  have htr := hcc.cc_tracking_left i; have htr_r := hcc.cc_tracking_right i
  rw [trackingErrorInit_def] at htr
  rw [show trackingErrorInit u₀ uRef₀ i = fun x ↦ u₀ i x - uRef₀ x from
    funext fun _ ↦ trackingErrorInit_def _ _ _ _] at htr_r
  rw [show trackingErrorInit u₀ uRef₀ (prevAgent i) = fun x ↦ u₀ (prevAgent i) x - uRef₀ x from
    funext fun _ ↦ trackingErrorInit_def _ _ _ _, deriv_fun_sub (hu₀ i 1) (huRef₀ 1)] at htr_r
  refine ⟨by rw [decoupledWInit_def]; linarith [hcc.cc_ref_left, hcc.cc_aux_left i], ?_⟩
  rw [show decoupledWInit u₀ v₀ i = fun x ↦ u₀ i x - v₀ i x from
    funext fun _ ↦ decoupledWInit_def _ _ _ _, deriv_fun_sub (hu₀ i 1) (hv₀ i 1)]
  linarith [hcc.cc_ref_right, hcc.cc_aux_right i]
private lemma inScalarDR_of_sub_quadLift {N : ℕ} (P : MASParams N) {ψ u : ℝ → ℝ} (a b : ℝ → ℝ)
    (hu : IsC2On (Icc 0 1) u) (hψ_eq : ψ = fun x ↦ u x - quadLift a b x 0)
    (h0 : ψ 0 = 0) (h1 : deriv ψ 1 = -P.l * ψ 1) : InScalarDROperatorDomain P ψ :=
  have hc2 := hψ_eq ▸ c2_sub hu (c2_quadLift_slice a b 0)
  have h1' : derivWithin ψ (Icc 0 1) 1 = -P.l * ψ 1 :=
    ((hc2.1 1).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)).trans h1
  ⟨hc2.1.differentiableOn, isC2On_Icc_differentiableOn_derivWithin hc2,
    isC2On_Icc_continuousOn_derivWithin2 hc2, h0, h1'⟩
theorem refLiftedInit_inScalarDRDomain {N : ℕ} [NeZero N] {P : MASParams N}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    (hcc : SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (huRef₀ : IsC2On (Icc 0 1) uRef₀) : InScalarDROperatorDomain P (refLiftedInit P uRef₀ r) :=
  let hcomp := refLiftedInit_compatibility hcc huRef₀.1
  inScalarDR_of_sub_quadLift P r (fun s ↦ -P.l * r s) huRef₀
    (funext fun x ↦ by rw [refLiftedInit_def, refLiftH_def, quadLift_def]) hcomp.1 hcomp.2
theorem decoupledWLiftedInit_inScalarDRDomain {N : ℕ} [NeZero N] {P : MASParams N}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    (hcc : SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (hu₀ : ∀ i, IsC2On (Icc 0 1) (u₀ i)) (hv₀ : ∀ i, IsC2On (Icc 0 1) (v₀ i))
    (huRef₀_d : Differentiable ℝ uRef₀) (i : Fin N) :
    InScalarDROperatorDomain P (decoupledWLiftedInit P (decoupledWInit u₀ v₀ i) q i) := by
  have hw_eq : decoupledWInit u₀ v₀ i = fun x ↦ u₀ i x - v₀ i x :=
    funext fun _ ↦ decoupledWInit_def _ _ _ _
  have hw := hw_eq ▸ c2_sub (hu₀ i) (hv₀ i)
  have hcomp := decoupledWInit_compatibility hcc (fun j ↦ (hu₀ j).1) (fun j ↦ (hv₀ j).1)
    huRef₀_d i
  have hψ : decoupledWLiftedInit P (decoupledWInit u₀ v₀ i) q i =
      fun x ↦ decoupledWInit u₀ v₀ i x - quadLift (q i) (fun s ↦ -P.l * q i s) x 0 :=
    funext fun x ↦ by rw [decoupledWLiftedInit_def, decoupledWLiftH_def, refLiftH_def, quadLift_def]
  have hd_eq : deriv (decoupledWLiftedInit P (decoupledWInit u₀ v₀ i) q i) 1 =
      deriv (decoupledWInit u₀ v₀ i) 1 - partialX (refLiftH P (q i)) 1 0 := by
    rw [hψ, deriv_fun_sub (f := decoupledWInit u₀ v₀ i) (g := fun x ↦ quadLift (q i)
        (fun s ↦ -P.l * q i s) x 0) (hw.1 1)
        ((c2_quadLift_slice (q i) (fun s ↦ -P.l * q i s) 0).1 1),
      (hasDerivAt_quadLift_x (q i) (fun s ↦ -P.l * q i s) 1 0).deriv,
      partialX_refLiftH_one, refLiftH_one]
    ring
  refine inScalarDR_of_sub_quadLift P (q i) (fun s ↦ -P.l * q i s) hw hψ
    (by rw [decoupledWLiftedInit_def, decoupledWLiftH_zero, hcomp.1, sub_self]) ?_
  rw [hd_eq, hcomp.2, partialX_refLiftH_one, decoupledWLiftedInit_def,
    decoupledWLiftH_def, refLiftH_one]; ring
theorem observerErrorInit_inScalarNRDomain {N : ℕ} [NeZero N] {P : MASParams N}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    (hcc : SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (hu₀ : ∀ i, IsC2On (Icc 0 1) (u₀ i)) (hv₀ : ∀ i, IsC2On (Icc 0 1) (v₀ i))
    (hqHat₀ : ∀ i, IsC2On (Icc 0 1) (qHat₀ i)) (huRef₀_d : Differentiable ℝ uRef₀)
    (hobs_left : ∀ i, deriv (qHat₀ i) 0 = deriv (u₀ i) 0 - deriv (v₀ i) 0)
    (hobs_right : ∀ i, deriv (qHat₀ i) 1 = -P.l * qHat₀ i 1) (i : Fin N) :
    InScalarNROperatorDomain P (observerErrorInit u₀ v₀ qHat₀ i) := by
  have hw_eq : decoupledWInit u₀ v₀ i = fun x ↦ u₀ i x - v₀ i x :=
    funext fun _ ↦ decoupledWInit_def _ _ _ _
  have hobs_eq : observerErrorInit u₀ v₀ qHat₀ i =
      fun x ↦ decoupledWInit u₀ v₀ i x - qHat₀ i x :=
    funext fun _ ↦ by rw [observerErrorInit_def, decoupledWInit_def]
  have hw := hw_eq ▸ c2_sub (hu₀ i) (hv₀ i)
  have hc2 := hobs_eq ▸ c2_sub hw (hqHat₀ i)
  have hcomp := decoupledWInit_compatibility hcc (fun j ↦ (hu₀ j).1) (fun j ↦ (hv₀ j).1)
    huRef₀_d i
  have hd x : deriv (observerErrorInit u₀ v₀ qHat₀ i) x =
      deriv (decoupledWInit u₀ v₀ i) x - deriv (qHat₀ i) x := by
    rw [hobs_eq]; exact deriv_fun_sub (hw.1 x) ((hqHat₀ i).1 x)
  have hd_within {x} (hx : x ∈ Icc (0 : ℝ) 1) :
      derivWithin (observerErrorInit u₀ v₀ qHat₀ i) (Icc 0 1) x =
        deriv (observerErrorInit u₀ v₀ qHat₀ i) x :=
    (hc2.1 x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  refine ⟨hc2.1.differentiableOn, isC2On_Icc_differentiableOn_derivWithin hc2,
    isC2On_Icc_continuousOn_derivWithin2 hc2, ?_, ?_⟩
  · rw [hd_within ⟨le_rfl, zero_le_one⟩, hd 0, hw_eq,
      deriv_fun_sub ((hu₀ i).1 0) ((hv₀ i).1 0), hobs_left i, sub_self]
  · rw [hd_within ⟨zero_le_one, le_rfl⟩, hd 1, hcomp.2, hobs_right i, observerErrorInit_def,
      decoupledWInit_def]
    ring

theorem continuousOn_refLiftedFL2 {N : ℕ} (P : MASParams N) {g : ℝ → ℝ} (hg : IsC1OnIci g) :
    ContinuousOn (refLiftedFL2 P g) (Ici 0) := by
  have h1 : ContinuousOn (fun t ↦ P.α • secondDerivH2L (refLiftH2 P g t)) (Ici 0) := by
    refine (((hg.continuousOn.const_mul (-2 * P.l * P.α)).smul
      (continuousOn_const (c := valH2L h2ConstOne)))).congr fun t _ ↦ ?_
    rw [refLiftH2_def, secondDerivH2L_quadLiftH2, smul_smul]
    congr 1; ring
  have h2 : ContinuousOn (fun t ↦ P.lam • valH2L (refLiftH2 P g t)) (Ici 0) :=
    (valH2L.continuous.comp_continuousOn
      (isH2C1Solution_refLiftH2 P hg).continuousOn_h2).const_smul P.lam
  have h3 : ContinuousOn (timeDerivL2 (refLiftH2 P g)) (Ici 0) :=
    (isH2C1Solution_refLiftH2 P hg).continuousOn_deriv_l2
  exact ((h1.sub h2).sub h3).congr fun _ _ ↦ by rw [refLiftedFL2_def]; rfl

/-- Genuinely coupled mild well-posedness for the reference, decoupled $w^{(i)} = u^{(i)} -
v^{(i)}$, and observer-error $\widetilde{q}^{(i)}$ systems without compatibility conditions
(Remark at `MAS_arxive_0515.tex:609`). -/
theorem ref_w_obs_mild_well_posedness {N : ℕ} (P : MASParams N)
    (u₀ v₀ qHat₀ : Fin N → ScalarL2) (uRef₀ : ScalarL2)
    {r : ℝ → ℝ} {q : Fin N → ℝ → ℝ} {fL2 : Fin N → ℝ → ScalarL2}
    (hr : IsC1OnIci r) (hq : ∀ i, IsC1OnIci (q i)) (hfL2 : ∀ i, ContinuousOn (fL2 i) (Ici 0)) :
    let φRef₀ := uRef₀ - valH2L (refLiftH2 P r 0)
    let φRef := (semigroupRef P).duhamel (refLiftedFL2 P r) φRef₀
    let φW₀ i := (u₀ i - v₀ i) - valH2L (refLiftH2 P (q i) 0)
    let φW i := (semigroupRef P).duhamel (fun t ↦ fL2 i t + refLiftedFL2 P (q i) t) (φW₀ i)
    let qTilde₀ i := u₀ i - v₀ i - qHat₀ i
    let qTilde i := (semigroupObs P).duhamel (fL2 i) (qTilde₀ i)
    let uRef_L2 t := φRef t + valH2L (refLiftH2 P r t)
    let w_L2 i t := φW i t + valH2L (refLiftH2 P (q i) t)
    let qHat_L2 i t := w_L2 i t - qTilde i t
    WellPosedMild (opRefL2 P) (refLiftedFL2 P r) φRef₀ φRef ∧
      (∀ i, WellPosedMild (opRefL2 P) (fun t ↦ fL2 i t + refLiftedFL2 P (q i) t) (φW₀ i)
        (φW i)) ∧
      (∀ i, WellPosedMild (opObsL2 P) (fL2 i) (qTilde₀ i) (qTilde i)) ∧
      uRef_L2 0 = uRef₀ ∧ (∀ i, w_L2 i 0 = u₀ i - v₀ i) ∧ (∀ i, qHat_L2 i 0 = qHat₀ i) := by
  intro φRef₀ φRef φW₀ φW qTilde₀ qTilde uRef_L2 w_L2 qHat_L2
  have hw0 i : w_L2 i 0 = u₀ i - v₀ i := by
    dsimp only [w_L2, φW, φW₀]
    rw [(semigroupRef P).duhamel_zero_right, sub_add_cancel]
  refine ⟨ref_mild_well_posedness P (continuousOn_refLiftedFL2 P hr) φRef₀,
    fun i ↦ ref_mild_well_posedness P ((hfL2 i).add (continuousOn_refLiftedFL2 P (hq i))) (φW₀ i),
    fun i ↦ obs_mild_well_posedness P (hfL2 i) (qTilde₀ i),
    by dsimp only [uRef_L2, φRef, φRef₀]; rw [(semigroupRef P).duhamel_zero_right, sub_add_cancel],
    hw0, fun i ↦ ?_⟩
  dsimp only [qHat_L2]
  rw [hw0 i, show qTilde i 0 = qTilde₀ i from
    (semigroupObs P).duhamel_zero_right (fL2 i) (qTilde₀ i)]
  dsimp only [qTilde₀]; abel

/-- **Theorem 4.3 (repaired cascaded classical well-posedness)** on
genuine `SobolevH201` initial data satisfying (11a)–(11d) and observer compatibility, $C^2_t$
boundary signals, and $C^3_t$ in-domain forcing. -/
theorem theorem_4_2_repaired_well_posedness {N : ℕ} [NeZero N] (P : MASParams N)
    (u₀ v₀ qHat₀ : Fin N → SobolevH201) (uRef₀ : SobolevH201)
    {fL2 : Fin N → ℝ → ScalarL2} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    (hcc : H2CompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (hobs_left : ∀ i : Fin N, evalZeroDerivH2L (qHat₀ i) = evalZeroDerivH2L (u₀ i - v₀ i))
    (hobs_right : ∀ i : Fin N, evalOneDerivH2L (qHat₀ i) = -P.l * evalOneH2L (qHat₀ i))
    (hr : IsC2OnIci r) (hq : ∀ i, IsC2OnIci (q i)) (hd₀ : ∀ i, IsC2OnIci (d₀ i))
    (hd₁ : ∀ i, IsC2OnIci (d₁ i)) (hf : ∀ i, IsC3OnIci (fL2 i))
    (hx₁ : ∀ i : Fin N, opObsL2 P ⟨valH2L (u₀ i - v₀ i - qHat₀ i),
      (mem_opObsL2_domain_iff_h2 P _).mpr ⟨by rw [map_sub, hobs_left i, sub_self], by
        have hw1 : evalOneDerivH2L (u₀ i - v₀ i) = -P.l * evalOneH2L (u₀ i - v₀ i) := by
          have h1 := hcc.cc_tracking_right i; have h2 := hcc.cc_aux_right i
          have h3 := hcc.cc_ref_right; simp only [map_sub] at h1 h2 ⊢; linarith
        simp only [map_sub] at hw1 ⊢; rw [hw1, hobs_right i]; ring⟩⟩ + fL2 i 0 ∈
          (opObsL2 P).domain)
    (hx₂ : ∀ i : Fin N, opObsL2 P ⟨_, hx₁ i⟩ + derivWithin (fL2 i) (Ici 0) 0 ∈
      (opObsL2 P).domain) :
    let qTilde₀ i := valH2L (u₀ i - v₀ i - qHat₀ i)
    let φRef := (semigroupRef P).duhamel (refLiftedFL2 P r) (valH2L (uRef₀ - refLiftH2 P r 0))
    let φW i := (semigroupRef P).duhamel (fun s ↦ fL2 i s + refLiftedFL2 P (q i) s)
      (valH2L ((u₀ i - v₀ i) - refLiftH2 P (q i) 0))
    let qTildeL2 i := (semigroupObs P).duhamel (fL2 i) (qTilde₀ i)
    let qTilde i t := h2OfL2 (qTildeL2 i t)
    let qHatTrace i t := causalObsTrace P q fL2 qTilde₀ i t
    let ΦTrack := (semigroupA P).duhamel (trackingLiftedFL2 P q d₀ d₁ qHatTrace fL2)
      (WithLp.toLp 2 fun j ↦ valH2L ((u₀ j - uRef₀) -
        trackingLiftH2 P q d₀ d₁ qHatTrace j 0))
    let uRef t := h2OfL2 (φRef t) + refLiftH2 P r t
    let w i t := h2OfL2 (φW i t) + refLiftH2 P (q i) t
    let qHat i t := w i t - qTilde i t
    let uTilde i t := h2OfL2 (ΦTrack t i) + trackingLiftH2 P q d₀ d₁ qHatTrace i t
    let u i t := uTilde i t + uRef t
    let v i t := u i t - w i t
    WellPosedClassical (opRefL2 P) (refLiftedFL2 P r) (valH2L (uRef₀ - refLiftH2 P r 0)) φRef ∧
      (∀ i, WellPosedClassical (opRefL2 P) (fun s ↦ fL2 i s + refLiftedFL2 P (q i) s)
        (valH2L ((u₀ i - v₀ i) - refLiftH2 P (q i) 0)) (φW i)) ∧
      (∀ i, WellPosedClassical (opObsL2 P) (fL2 i) (qTilde₀ i) (qTildeL2 i)) ∧
      WellPosedClassical (opAL2 P) (trackingLiftedFL2 P q d₀ d₁ qHatTrace fL2)
        (WithLp.toLp 2 fun j ↦ valH2L ((u₀ j - uRef₀) -
          trackingLiftH2 P q d₀ d₁ qHatTrace j 0)) ΦTrack ∧
      IsH2ClosedLoopSolution P u uRef v qHat fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀ ∧
      (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → evalZeroH2L (qHat i t) = qHatTrace i t) ∧
      ∀ (u' : Fin N → ℝ → SobolevH201) (uRef' : ℝ → SobolevH201)
        (v' qHat' : Fin N → ℝ → SobolevH201),
        IsH2ClosedLoopSolution P u' uRef' v' qHat' fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀ →
        ∀ t : ℝ, 0 ≤ t → uRef' t = uRef t ∧ ∀ i : Fin N,
          u' i t = u i t ∧ v' i t = v i t ∧ qHat' i t = qHat i t := by
  intro qTilde₀ φRef φW qTildeL2 qTilde qHatTrace ΦTrack uRef w qHat uTilde u v
  have hh2 := theorem_4_2_h2_well_posedness P u₀ v₀ qHat₀ uRef₀ hcc hobs_left hobs_right
    hr hq hd₀ hd₁ hf hx₁ hx₂
  have hRef_wp := ref_cauchy_well_posedness P (isC1OnIci_refLiftedFL2 P hr)
    (uRef₀ - refLiftH2 P r 0) (by rw [map_sub, evalZeroH2L_refLiftH2, hcc.cc_ref_left, sub_self])
    (by rw [map_sub, map_sub, evalOneDerivH2L_refLiftH2, hcc.cc_ref_right]; ring)
  have hw_cc0 i : evalZeroH2L (u₀ i - v₀ i) = q i 0 := by
    have h1 := hcc.cc_tracking_left i; have h2 := hcc.cc_aux_left i; have h3 := hcc.cc_ref_left
    rw [map_sub] at h1 ⊢; linarith
  have hw_cc1 i : evalOneDerivH2L (u₀ i - v₀ i) = -P.l * evalOneH2L (u₀ i - v₀ i) := by
    have h1 := hcc.cc_tracking_right i; have h2 := hcc.cc_aux_right i; have h3 := hcc.cc_ref_right
    simp only [map_sub] at h1 h2 ⊢; linarith
  have hW_wp i := ref_cauchy_well_posedness P
    ((IsC3OnIci.isC2OnIci (hf i)).isC1OnIci.add (isC1OnIci_refLiftedFL2 P (hq i)))
    ((u₀ i - v₀ i) - refLiftH2 P (q i) 0)
    (by rw [map_sub, evalZeroH2L_refLiftH2, hw_cc0 i, sub_self])
    (by
      have hw1 := hw_cc1 i
      rw [map_sub, hw1, evalOneDerivH2L_refLiftH2]
      simp only [map_sub]; ring)
  have hObs_wp i := obs_cauchy_well_posedness P (hf i).1 (u₀ i - v₀ i - qHat₀ i)
    (by rw [map_sub, hobs_left i, sub_self]) (by
      have hw1 := hw_cc1 i; simp only [map_sub] at hw1 ⊢; rw [hw1, hobs_right i]; ring)
  have hqT_dom i : qTilde₀ i ∈ (opObsL2 P).domain := by
    dsimp only [qTilde₀]; rw [mem_opObsL2_domain_iff_h2]
    refine ⟨by rw [map_sub, hobs_left i, sub_self], ?_⟩
    have hw1 := hw_cc1 i; simp only [map_sub] at hw1 ⊢; rw [hw1, hobs_right i]; ring
  have hqt_c2 i := causalObsTrace_isC2OnIci P q fL2 qTilde₀ i (hq i) (hf i)
    (hqT_dom i) (hx₁ i) (hx₂ i)
  have hTrack_wp := prop_4_1_lifted_cauchy_well_posedness P
    (isC1OnIci_trackingLiftedFL2 P hq hd₀ hd₁ hqt_c2 fun i ↦ (IsC3OnIci.isC2OnIci
      (hf i)).isC1OnIci) (fun i ↦ (u₀ i - uRef₀) - trackingLiftH2 P q d₀ d₁ qHatTrace i 0)
    (fun i ↦ by
      have hq0 := hh2.2.1 i 0 le_rfl
      dsimp only at hq0
      rw [hh2.1.ic_qHat i] at hq0
      rw [map_sub, evalZeroH2L_trackingLiftH2, hcc.cc_tracking_left i, hq0]; ring)
    (fun i ↦ by
      have hcr := hcc.cc_tracking_right i
      rw [map_sub, hcr, evalOneDerivH2L_trackingLiftH2]
      simp only [map_sub]; ring)
  exact ⟨hRef_wp.1, fun i ↦ (hW_wp i).1, fun i ↦ (hObs_wp i).1, hTrack_wp.1,
    hh2.1, hh2.2.1, hh2.2.2⟩

/-- Explicit non-vacuity witness jointly inhabiting every hypothesis of
`theorem_4_2_repaired_well_posedness` on any parameter tuple `P : MASParams N` with
$\widetilde{q}_0^{(i)} \neq 0$, $q^{(i)} \neq 0$, $r \neq 0$, and $f^{(i)} \neq 0$. -/
theorem theorem_4_2_repaired_nonvacuity {N : ℕ} [NeZero N] (P : MASParams N) :
    ∃ (u₀ v₀ qHat₀ : Fin N → SobolevH201) (uRef₀ : SobolevH201)
      (fL2 : Fin N → ℝ → ScalarL2) (q d₀ d₁ : Fin N → ℝ → ℝ) (r : ℝ → ℝ)
      (u : Fin N → ℝ → SobolevH201) (uRef : ℝ → SobolevH201)
      (v qHat : Fin N → ℝ → SobolevH201),
      H2CompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r ∧
      (∀ i, evalZeroDerivH2L (qHat₀ i) = evalZeroDerivH2L (u₀ i - v₀ i)) ∧
      (∀ i, evalOneDerivH2L (qHat₀ i) = -P.l * evalOneH2L (qHat₀ i)) ∧
      IsC2OnIci r ∧ (∀ i, IsC2OnIci (q i)) ∧ (∀ i, IsC2OnIci (d₀ i)) ∧
      (∀ i, IsC2OnIci (d₁ i)) ∧ (∀ i, IsC3OnIci (fL2 i)) ∧
      IsH2ClosedLoopSolution P u uRef v qHat fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀ ∧
      (∀ i, valH2L (u₀ i - v₀ i - qHat₀ i) ≠ 0) ∧
      (∀ i, q i 0 ≠ 0) ∧ r 0 ≠ 0 ∧ (∀ i, fL2 i 0 ≠ 0) := by
  let φ₀ : ℝ → ℝ := fun x ↦ (P.l + 2) - P.l * x ^ 2
  have hφ₀ : Differentiable ℝ φ₀ :=
    (differentiable_const _).sub ((differentiable_id.pow 2).const_mul P.l)
  have hd_φ₀ : deriv φ₀ = fun x ↦ -2 * P.l * x := funext fun x ↦
    (((hasDerivAt_const x (P.l + 2)).sub ((hasDerivAt_pow 2 x).const_mul P.l)).congr_deriv
      (by ring)).deriv
  have hφ₀' : Differentiable ℝ (deriv φ₀) := by
    rw [hd_φ₀]; exact differentiable_id.const_mul (-2 * P.l)
  have hd2_φ₀ : deriv (deriv φ₀) = fun _ ↦ -2 * P.l := by
    rw [hd_φ₀]; exact funext fun x ↦ (((hasDerivAt_id x).const_mul (-2 * P.l)).congr_deriv
      (by ring)).deriv
  have hφ₀'' : ContinuousOn (deriv (deriv φ₀)) (Icc 0 1) := by
    rw [hd2_φ₀]; exact continuousOn_const
  let w₀ : SobolevH201 := ofC2H2 hφ₀ hφ₀' hφ₀''
  have hw₀_sp := ofC2H2_spec hφ₀ hφ₀' hφ₀''
  change valH2L w₀ = toScalarL2 φ₀ ∧ secondDerivH2L w₀ = toScalarL2 (deriv (deriv φ₀)) ∧
    evalZeroH2L w₀ = φ₀ 0 ∧ evalOneH2L w₀ = φ₀ 1 ∧
    evalZeroDerivH2L w₀ = deriv φ₀ 0 ∧ evalOneDerivH2L w₀ = deriv φ₀ 1 at hw₀_sp
  have hw₀_e0 : evalZeroDerivH2L w₀ = 0 := by rw [hw₀_sp.2.2.2.2.1, hd_φ₀]; ring
  have hw₀_e1 : evalOneDerivH2L w₀ = -P.l * evalOneH2L w₀ := by
    rw [hw₀_sp.2.2.2.2.2, hw₀_sp.2.2.2.1, hd_φ₀]; dsimp only [φ₀]; ring
  let ψ : ℝ → ℝ := fun x ↦ (P.l + 3) - (P.l + 4) * x + 2 * x ^ 2
  have hψ : Differentiable ℝ ψ :=
    ((differentiable_const _).sub (differentiable_id.const_mul _)).add
      ((differentiable_id.pow 2).const_mul 2)
  have hd_ψ : deriv ψ = fun x ↦ -(P.l + 4) + 4 * x := funext fun x ↦
    ((((hasDerivAt_const x (P.l + 3)).sub ((hasDerivAt_id x).const_mul (P.l + 4))).add
      ((hasDerivAt_pow 2 x).const_mul 2)).congr_deriv (by ring)).deriv
  have hψ' : Differentiable ℝ (deriv ψ) := by
    rw [hd_ψ]; exact (differentiable_const _).add (differentiable_id.const_mul 4)
  have hd2_ψ : deriv (deriv ψ) = fun _ ↦ 4 := by
    rw [hd_ψ]; exact funext fun x ↦ (((hasDerivAt_const x _).add
      ((hasDerivAt_id x).const_mul 4)).congr_deriv (by ring)).deriv
  have hψ'' : ContinuousOn (deriv (deriv ψ)) (Icc 0 1) := by
    rw [hd2_ψ]; exact continuousOn_const
  let u₀Common : SobolevH201 := ofC2H2 hψ hψ' hψ''
  have hu₀_sp := ofC2H2_spec hψ hψ' hψ''
  change valH2L u₀Common = toScalarL2 ψ ∧ secondDerivH2L u₀Common = toScalarL2 (deriv (deriv ψ)) ∧
    evalZeroH2L u₀Common = ψ 0 ∧ evalOneH2L u₀Common = ψ 1 ∧
    evalZeroDerivH2L u₀Common = deriv ψ 0 ∧ evalOneDerivH2L u₀Common = deriv ψ 1 at hu₀_sp
  have hu₀_z : evalZeroH2L u₀Common = P.l + 3 := by rw [hu₀_sp.2.2.1]; dsimp only [ψ]; ring
  have hu₀_o : evalOneH2L u₀Common = 1 := by rw [hu₀_sp.2.2.2.1]; dsimp only [ψ]; ring
  have hu₀_d1 : evalOneDerivH2L u₀Common = -P.l := by
    rw [hu₀_sp.2.2.2.2.2, hd_ψ]; ring
  let r : ℝ → ℝ := fun _ ↦ 1
  let q : Fin N → ℝ → ℝ := fun _ _ ↦ 2
  let d₀ : Fin N → ℝ → ℝ := 0
  let d₁ : Fin N → ℝ → ℝ := 0
  let f₀ : ScalarL2 := P.lam • valH2L w₀ - P.α • secondDerivH2L w₀
  let fL2 : Fin N → ℝ → ScalarL2 := fun _ _ ↦ f₀
  let uRef₀ : SobolevH201 := refLiftH2 P r 0
  let wInit : SobolevH201 := refLiftH2 P (fun _ ↦ (2 : ℝ)) 0
  let u₀ : Fin N → SobolevH201 := fun _ ↦ u₀Common
  let v₀ : Fin N → SobolevH201 := fun _ ↦ u₀Common - wInit
  let qHat₀ : Fin N → SobolevH201 := fun _ ↦ wInit - w₀
  have hsub_eq (i : Fin N) : u₀ i - v₀ i - qHat₀ i = w₀ := by
    dsimp only [u₀, v₀, qHat₀]; abel
  have hobs_l (i : Fin N) : evalZeroDerivH2L (qHat₀ i) = evalZeroDerivH2L (u₀ i - v₀ i) := by
    dsimp only [u₀, v₀, qHat₀]
    rw [map_sub, hw₀_e0, sub_zero, show u₀Common - (u₀Common - wInit) = wInit by abel]
  have hobs_r (i : Fin N) : evalOneDerivH2L (qHat₀ i) = -P.l * evalOneH2L (qHat₀ i) := by
    dsimp only [qHat₀, wInit]
    rw [map_sub, map_sub, evalOneDerivH2L_refLiftH2, hw₀_e1]; ring
  have hcc : H2CompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r :=
    { cc_tracking_left := fun i ↦ by
        dsimp only [u₀, uRef₀, qHat₀, q, d₀, wInit, r]
        rw [map_sub, hu₀_z, evalZeroH2L_refLiftH2, map_sub, evalZeroH2L_refLiftH2, hw₀_sp.2.2.1]
        simp only [Pi.zero_apply]; dsimp only [φ₀]; ring
      cc_tracking_right := fun i ↦ by
        dsimp only [u₀, uRef₀, d₁]
        rw [map_sub, map_sub, hu₀_d1, hu₀_o, evalOneDerivH2L_refLiftH2, evalOneH2L_refLiftH2]
        simp only [Pi.zero_apply]; dsimp only [r]; ring
      cc_ref_left := by dsimp only [uRef₀, r]; rw [evalZeroH2L_refLiftH2]
      cc_ref_right := by dsimp only [uRef₀]; rw [evalOneDerivH2L_refLiftH2]
      cc_aux_left := fun i ↦ by
        dsimp only [v₀, qHat₀, wInit, r, d₀]
        rw [map_sub, map_sub, hu₀_z, evalZeroH2L_refLiftH2, hw₀_sp.2.2.1]
        simp only [Pi.zero_apply]; dsimp only [φ₀]; ring
      cc_aux_right := fun i ↦ by
        dsimp only [u₀, v₀, uRef₀, wInit, d₁]
        rw [map_sub, map_sub, map_sub, hu₀_d1, hu₀_o, evalOneDerivH2L_refLiftH2,
          evalOneH2L_refLiftH2, evalOneH2L_refLiftH2]
        simp only [Pi.zero_apply]; dsimp only [r]; ring }
  have hr_c2 : IsC2OnIci r := isC2OnIci_const 1
  have hq_c2 : ∀ i, IsC2OnIci (q i) := fun _ ↦ isC2OnIci_const 2
  have hd₀_c2 : ∀ i, IsC2OnIci (d₀ i) := fun _ ↦ isC2OnIci_const 0
  have hd₁_c2 : ∀ i, IsC2OnIci (d₁ i) := fun _ ↦ isC2OnIci_const 0
  have hf_c3 : ∀ i, IsC3OnIci (fL2 i) := fun _ ↦ isC3OnIci_const f₀
  have hobs_dom : valH2L w₀ ∈ (opObsL2 P).domain :=
    (mem_opObsL2_domain_iff_h2 P w₀).mpr ⟨hw₀_e0, hw₀_e1⟩
  have hstep1 (i : Fin N) : ∀ hdom, opObsL2 P ⟨valH2L (u₀ i - v₀ i - qHat₀ i), hdom⟩ + fL2 i 0 =
      0 := fun hdom ↦ by
    have heq : (⟨valH2L (u₀ i - v₀ i - qHat₀ i), hdom⟩ : (opObsL2 P).domain) =
        ⟨valH2L w₀, hobs_dom⟩ := Subtype.ext (congrArg valH2L (hsub_eq i))
    rw [heq, opObsL2_apply_h2 P w₀ hobs_dom]
    dsimp only [fL2, f₀]; abel
  have hx₁ (i : Fin N) : opObsL2 P ⟨valH2L (u₀ i - v₀ i - qHat₀ i),
      (mem_opObsL2_domain_iff_h2 P _).mpr ⟨by rw [map_sub, hobs_l i, sub_self], by
        have hw1 : evalOneDerivH2L (u₀ i - v₀ i) = -P.l * evalOneH2L (u₀ i - v₀ i) := by
          have h1 := hcc.cc_tracking_right i; have h2 := hcc.cc_aux_right i
          have h3 := hcc.cc_ref_right; simp only [map_sub] at h1 h2 ⊢; linarith
        simp only [map_sub] at hw1 ⊢; rw [hw1, hobs_r i]; ring⟩⟩ + fL2 i 0 ∈
        (opObsL2 P).domain := by
    rw [hstep1 i]; exact (opObsL2 P).domain.zero_mem
  have hx₂ (i : Fin N) : opObsL2 P ⟨_, hx₁ i⟩ + derivWithin (fL2 i) (Ici 0) 0 ∈
      (opObsL2 P).domain := by
    have h1 : (⟨_, hx₁ i⟩ : (opObsL2 P).domain) = 0 := Subtype.ext (hstep1 i _)
    have hd0 : derivWithin (fL2 i) (Ici 0) 0 = 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) f₀).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
    rw [h1, LinearPMap.map_zero, hd0, zero_add]
    exact (opObsL2 P).domain.zero_mem
  have hwp := theorem_4_2_repaired_well_posedness P u₀ v₀ qHat₀ uRef₀ hcc hobs_l hobs_r
    hr_c2 hq_c2 hd₀_c2 hd₁_c2 hf_c3 hx₁ hx₂
  have hw₀_ne : valH2L w₀ ≠ 0 := fun h ↦ by
    have h0 : toScalarL2 φ₀ = toScalarL2 (0 : ℝ → ℝ) := by
      rw [← hw₀_sp.1, h]; exact (Lp.ext ((Lp.coeFn_zero ℝ 2 _).trans
        (toScalarL2_ae_eq continuousOn_const).symm))
    have hev := toScalarL2_injective_continuousOn (hφ₀.continuous.continuousOn) continuousOn_const
      h0 0 ⟨le_rfl, zero_le_one⟩
    change φ₀ 0 = (0 : ℝ) at hev; dsimp only [φ₀] at hev; linarith [P.l_pos]
  have hf_ne (i : Fin N) : fL2 i 0 ≠ 0 := fun h ↦ by
    let g : ℝ → ℝ := fun x ↦ P.lam * φ₀ x - P.α * (-2 * P.l)
    have hg : ContinuousOn g (Icc 0 1) :=
      ((hφ₀.continuous.continuousOn).const_mul P.lam).fun_sub continuousOn_const
    have hf_eq : f₀ = toScalarL2 g := by
      dsimp only [f₀]
      rw [hw₀_sp.1, hw₀_sp.2.1, hd2_φ₀, ← toScalarL2_smul P.lam (hφ₀.continuous.continuousOn),
        ← toScalarL2_smul P.α continuousOn_const,
        ← toScalarL2_sub ((hφ₀.continuous.continuousOn).const_mul P.lam) continuousOn_const]
    have h0 : toScalarL2 g = toScalarL2 (0 : ℝ → ℝ) := by
      rw [← hf_eq]; exact h.trans (Lp.ext ((Lp.coeFn_zero ℝ 2 _).trans
        (toScalarL2_ae_eq continuousOn_const).symm))
    have hev := toScalarL2_injective_continuousOn hg continuousOn_const h0 0 ⟨le_rfl, zero_le_one⟩
    change g 0 = (0 : ℝ) at hev; dsimp only [g, φ₀] at hev
    nlinarith [P.α_pos, P.lam_pos, P.l_pos]
  exact ⟨u₀, v₀, qHat₀, uRef₀, fL2, q, d₀, d₁, r, _, _, _, _,
    hcc, hobs_l, hobs_r, hr_c2, hq_c2, hd₀_c2, hd₁_c2, hf_c3, hwp.2.2.2.2.1,
    fun i ↦ by rw [hsub_eq i]; exact hw₀_ne, fun _ ↦ by norm_num [q], by norm_num [r], hf_ne⟩

end Papers.arxiv_2605_19992
end
