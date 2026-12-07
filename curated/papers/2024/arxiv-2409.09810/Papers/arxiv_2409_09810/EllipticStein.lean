module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09810.DiscreteULAResolvent

import PaperLib.Analysis.Convolution.HolderMollifier
import PaperLib.Analysis.EllipticPDE.SchauderDrift
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Block-Dominant Elliptic Stein–Poisson Existence, Uniqueness, and Duality

Global `C²` existence, bounded-gradient uniqueness up to a constant, and block-`ℓ₁` `L^∞` gradient
bounds for the whole-space elliptic Stein–Poisson equation `Δ u - ⟪∇ V, ∇ u⟫_ℝ = φ(xᵢ) - E[φ(Xᵢ)]`
for any `1`-Lipschitz block observable `φ` under uniform block-diagonal Hessian dominance, by
mollifying `φ`, applying the discrete ULA resolvent (`DiscreteULAResolvent`), bootstrapping interior
`C^{2,1/2}` Schauder estimates (`SchauderDrift`), and extracting a global `C²` diagonal limit,
together with the Boltzmann–Stein duality inequality (`\label{eq:Pf_ctr1}`).

## Main declarations

* `Papers.«arxiv-2409.09810».exists_stein_poisson_solution_of_block_dominance`: global `C²`
  existence, Stein–Poisson identity `Δ u - ⟪∇ V, ∇ u⟫_ℝ = φ(xᵢ) - c₀`, and `ℓ₁`-block gradient
  bound `∑ j, ‖∇_j u‖_{L^∞} ≤ κ⁻¹` (`\label{lem:PoisGrad}`).
* `Papers.«arxiv-2409.09810».stein_poisson_unique_up_to_const_of_block_dominance`: uniqueness of
  bounded-gradient `C²` Stein–Poisson solutions up to an additive constant.
* `Papers.«arxiv-2409.09810».abs_integral_block_lipschitz_le_inv_mul_max_block_grad_diff`: Stein
  duality bound `|∫ φ₀(xᵢ) dν₀ - ∫ φ₀(xᵢ) dν| ≤ κ⁻¹ * ⨆ j, ∫ ‖∇_j V - g₀,ⱼ‖ dν₀`
  (`\label{eq:Pf_ctr1}`).

## Source correspondence

* `arXiv:2409.09810v2` (`final.tex`), Appendix A.1 (`\label{eq:PoisEqn}`, `\label{eq:Pf_ctr1}`,
  lines 968–988) and Appendix A.1.1 (`\label{lem:PoisGrad}`, lines 1034–1053).

## Formalization notes

None.
-/

public section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff Convolution ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

/-! ### Section 1: Lipschitz Mollification, Higher Derivatives, and Isometric Laplacian -/

section MollificationAndSchauderHelpers

private lemma norm_fderiv_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K : ℝ≥0} (hf : Differentiable ℝ f) (hlip : LipschitzWith K f) (x : E) :
    ‖fderiv ℝ f x‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf_at : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using (hf x).hasFDerivAt
    exact hf_at.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hd.tendsto_slope_zero
  have hnorm : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (x + t • v) - f x)‖) (𝓝[≠] 0)
      (𝓝 ‖fderiv ℝ f x v‖) := by
    refine (continuous_norm.tendsto _).comp ?_
    simpa [slope, vsub_eq_sub, sub_zero, zero_smul, add_zero] using hslope
  refine le_of_tendsto hnorm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := mem_compl_singleton_iff.mp ht
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs]
  have hd_le : |f (x + t • v) - f x| ≤ K * dist (x + t • v) x := by
    simpa [Real.dist_eq] using hlip.dist_le_mul (x + t • v) x
  have hdist : dist (x + t • v) x = |t| * ‖v‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [hdist] at hd_le
  calc |t|⁻¹ * |f (x + t • v) - f x| ≤ |t|⁻¹ * (K * (|t| * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hd_le (inv_nonneg.mpr (abs_nonneg t))
    _ = (K : ℝ) * ‖v‖ := by field_simp [abs_ne_zero.mpr ht0]

private lemma lipschitzWith_radialMollification {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {φ u : E → ℝ} {δ : ℝ} {L : ℝ≥0} (hδ : 0 < δ) (hφ_cont : Continuous φ)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hφ_int : ∫ y : E, φ y = 1) (hu : LipschitzWith L u) :
    LipschitzWith L (radialMollification φ δ u) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  have hint : ∀ w, Integrable (fun y ↦ u (w - y) * rescaledMollifier φ δ y) volume := fun w ↦
    integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp
      hu.continuous.locallyIntegrable w
  rw [Real.dist_eq, radialMollification_apply, radialMollification_apply,
    ← integral_sub (hint w₁) (hint w₂), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hφ_cs : HasCompactSupport φ := by
    simpa only [rescaledMollifier_one] using
      hasCompactSupport_rescaledMollifier (φ := φ) zero_lt_one hφ_supp
  have hmaj : Integrable (fun y : E ↦ (L : ℝ) * dist w₁ w₂ * rescaledMollifier φ δ y) volume :=
    (integrable_rescaledMollifier hδ (hφ_cont.integrable_of_hasCompactSupport hφ_cs)).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hmaj
    (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · dsimp only
    rw [← sub_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (rescaledMollifier_nonneg hδ.le hφ_nn y)]
    refine mul_le_mul_of_nonneg_right ?_ (rescaledMollifier_nonneg hδ.le hφ_nn y)
    have hd := hu.dist_le_mul (w₁ - y) (w₂ - y)
    rwa [Real.dist_eq, dist_sub_right] at hd
  · rw [integral_const_mul, integral_rescaledMollifier hδ, hφ_int, mul_one]

private lemma exists_norm_iteratedFDeriv_three_radialMollification_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {φ u : E → ℝ} {δ : ℝ} {L : ℝ≥0} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 3 φ) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hu : LipschitzWith L u) :
    ∃ B₃ ≥ 0, ∀ x : E, ‖iteratedFDeriv ℝ 3 (radialMollification φ δ u) x‖ ≤ B₃ := by
  let g : E → ℝ := rescaledMollifier φ δ
  have hg_cd : ContDiff ℝ 3 g := contDiff_rescaledMollifier δ hφ_cd
  have hg_cs : HasCompactSupport g := hasCompactSupport_rescaledMollifier hδ hφ_supp
  let g₁ : E → E →L[ℝ] ℝ := fderiv ℝ g
  let g₂ : E → E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ g₁
  let g₃ : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ g₂
  have hg1_cd : ContDiff ℝ 2 g₁ := ((contDiff_succ_iff_fderiv (n := 2)).mp hg_cd).2.2
  have hg2_cd : ContDiff ℝ 1 g₂ := ((contDiff_succ_iff_fderiv (n := 1)).mp hg1_cd).2.2
  have hg1_cs : HasCompactSupport g₁ := hg_cs.fderiv ℝ
  have hg2_cs : HasCompactSupport g₂ := hg1_cs.fderiv ℝ
  have hg3_int : Integrable (fun y ↦ ‖g₃ y‖) volume :=
    ((hg2_cd.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
      ((hg2_cs.fderiv ℝ).norm)
  let F := E →L[ℝ] E →L[ℝ] ℝ
  let L₂ : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip
  have hu_loc : LocallyIntegrable u volume := hu.continuous.locallyIntegrable
  have hconv_eq : fderiv ℝ (fderiv ℝ (radialMollification φ δ u)) = g₂ ⋆[L₂, volume] u := by
    ext x a b
    rw [fderiv_fderiv_radialMollification_eq_integral_sub hδ hφ_supp (hφ_cd.of_le (by norm_num))
      hu_loc x, convolution_def]
    have h_int_u : Integrable (fun y ↦ u (x - y) • g₂ y) volume :=
      (hg2_cs.convolutionExists_left L₂ hg2_cd.continuous hu_loc x).integrable.congr
        (Eventually.of_forall fun _ ↦ by ext p q; simp [L₂])
    have h_int_c : Integrable (fun y ↦ u x • g₂ y) volume :=
      (hg2_cd.continuous.integrable_of_hasCompactSupport hg2_cs).smul (u x)
    have h_zero : ∫ y : E, u x • g₂ y = 0 := by
      rw [integral_smul, hg1_cs.integral_fderiv_eq_zero (hg1_cd.of_le one_le_two), smul_zero]
    have hsub_eq : ∫ y : E, (u (x - y) - u x) • g₂ y = ∫ y : E, u (x - y) • g₂ y := by
      simp_rw [sub_smul]
      rw [integral_sub h_int_u h_int_c, h_zero, sub_zero]
    rw [hsub_eq]
    have hcongr : (fun y : E ↦ u (x - y) • g₂ y) = fun y ↦ L₂ (g₂ y) (u (x - y)) := by
      ext y p q; simp [L₂]
    rw [hcongr]
  have hf3_eq : ∀ x, fderiv ℝ (fderiv ℝ (fderiv ℝ (radialMollification φ δ u))) x =
      ∫ y : E, (u (x - y) - u x) • g₃ y := fun x ↦ by
    have h_hd := hg2_cs.hasFDerivAt_convolution_left L₂ hg2_cd hu_loc x
    have h_un : fderiv ℝ (g₂ ⋆[L₂, volume] u) x = ∫ y : E, u (x - y) • g₃ y := by
      rw [h_hd.fderiv, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); ext p q r; simp [L₂, g₃]
    have h_int_u : Integrable (fun y ↦ u (x - y) • g₃ y) volume :=
      ((hg2_cs.fderiv ℝ).convolutionExists_left (L₂.precompL E)
        (hg2_cd.continuous_fderiv one_ne_zero) hu_loc x).integrable.congr
        (Eventually.of_forall fun _ ↦ by ext p q r; simp [L₂, g₃])
    have h_int_c : Integrable (fun y ↦ u x • g₃ y) volume :=
      ((hg2_cd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
        (hg2_cs.fderiv ℝ)).smul (u x)
    have h_zero : ∫ y : E, u x • g₃ y = 0 := by
      rw [integral_smul, hg2_cs.integral_fderiv_eq_zero hg2_cd, smul_zero]
    rw [hconv_eq, h_un, ← sub_zero (∫ y, _), ← h_zero, ← integral_sub h_int_u h_int_c]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ (sub_smul _ _ _).symm)
  have hg3_supp : ∀ y : E, δ < ‖y‖ → g₃ y = 0 := fun y hy ↦ by
    have hev_g : g =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact rescaledMollifier_eq_zero_of_le_norm hδ hφ_supp hz.le
    have hev_g1 : g₁ =ᶠ[𝓝 y] 0 := by
      filter_upwards [hev_g.eventuallyEq_nhds] with z hz
      exact hz.fderiv_eq.trans (fderiv_const_apply 0)
    have hev_g2 : g₂ =ᶠ[𝓝 y] 0 := by
      filter_upwards [hev_g1.eventuallyEq_nhds] with z hz
      exact hz.fderiv_eq.trans (fderiv_const_apply 0)
    exact hev_g2.fderiv_eq.trans (fderiv_const_apply 0)
  have hcd3 : ContDiff ℝ 3 (radialMollification φ δ u) :=
    contDiff_radialMollification hδ hφ_supp hφ_cd hu_loc
  refine ⟨(L : ℝ) * δ * ∫ y : E, ‖g₃ y‖,
    mul_nonneg (mul_nonneg L.coe_nonneg hδ.le) (integral_nonneg fun _ ↦ norm_nonneg _), fun x ↦ ?_⟩
  rw [← norm_fderiv_third_eq_iteratedFDeriv_three hcd3 x, hf3_eq x]
  refine (norm_integral_le_of_norm_le (hg3_int.const_mul ((L : ℝ) * δ))
    (Eventually.of_forall fun y ↦ ?_)).trans_eq (integral_const_mul ((L : ℝ) * δ) _)
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hy : ‖y‖ ≤ δ
  · have hu_le : |u (x - y) - u x| ≤ (L : ℝ) * δ := by
      have hd := hu.dist_le_mul (x - y) x
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hy L.coe_nonneg)
    exact mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
  · push Not at hy; rw [hg3_supp y hy, norm_zero, mul_zero, mul_zero]

private lemma laplacian_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]
    (e : E ≃ₗᵢ[ℝ] F) (b : OrthonormalBasis ι ℝ F) {u : E → ℝ} (hu : ContDiff ℝ 2 u) (y : F) :
    Δ (u ∘ e.symm) y = Δ u (e.symm y) := by
  classical
  let L_symm : F →L[ℝ] E := e.symm
  have hcd_v : ContDiff ℝ 2 (u ∘ e.symm) := hu.comp L_symm.contDiff
  have hv2 : DifferentiableAt ℝ (fderiv ℝ (u ∘ e.symm)) y :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hcd_v).2.2.differentiable one_ne_zero y
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) (e.symm y) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero (e.symm y)
  let b' : OrthonormalBasis ι ℝ E := b.map e.symm
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hv2,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b' hu2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv_fderiv : ∀ z, fderiv ℝ (u ∘ e.symm) z (b i) = fderiv ℝ u (e.symm z) (b' i) := fun z ↦ by
    have hhd : HasFDerivAt (u ∘ e.symm) ((fderiv ℝ u (e.symm z)).comp L_symm) z :=
      (hu.differentiable (by norm_num) (e.symm z)).hasFDerivAt.comp z L_symm.hasFDerivAt
    rw [hhd.fderiv]; rfl
  simp_rw [hv_fderiv]
  have hev_eq : (fun z ↦ fderiv ℝ u (e.symm z) (b' i)) =
      (fun w ↦ fderiv ℝ u w (b' i)) ∘ e.symm := rfl
  have hdir_diff : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w (b' i)) (e.symm y) :=
    (ContinuousLinearMap.apply ℝ ℝ (b' i)).differentiableAt.comp (e.symm y) hu2
  rw [hev_eq, (hdir_diff.hasFDerivAt.comp y L_symm.hasFDerivAt).fderiv]
  rfl

private lemma holderOnWith_of_lipschitzWith_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {L : ℝ≥0} (hf : LipschitzWith L f) (x₀ : E) {r : ℝ}
    (hr : 0 ≤ r) {α : ℝ≥0} (hα : α ≤ 1) :
    HolderOnWith (L * ((2 * r) ^ (1 - (α : ℝ))).toNNReal) α f (closedBall x₀ r) := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hdiam : dist x y ≤ 2 * r := by
    rw [mem_closedBall] at hx hy; linarith [dist_triangle_right x y x₀]
  have h1α : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr hα
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg (by positivity) _)]
  calc dist (f x) (f y) ≤ L * dist x y := hf.dist_le_mul x y
    _ = L * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
        rw [← Real.rpow_add_of_nonneg dist_nonneg h1α α.coe_nonneg, sub_add_cancel, Real.rpow_one]
    _ ≤ L * ((2 * r) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
    _ = (L : ℝ) * (2 * r) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring

private lemma holderOnWith_of_lipschitzWith_ball {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {L : ℝ≥0} (hf : LipschitzWith L f) (x₀ : E) {r : ℝ}
    (hr : 0 ≤ r) {α : ℝ≥0} (hα : α ≤ 1) :
    HolderOnWith (L * ((2 * r) ^ (1 - (α : ℝ))).toNNReal) α f (ball x₀ r) :=
  (holderOnWith_of_lipschitzWith_closedBall hf x₀ hr hα).mono ball_subset_closedBall

private lemma schauder_principal_eq_laplacian {d : ℕ} {v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hv : ContDiff ℝ 2 v) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    (∑ p : Fin (d + 1), ∑ q : Fin (d + 1),
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) p q •
          fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) =
      Δ v y := by
  let b₀ := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  have hv2 : DifferentiableAt ℝ (fderiv ℝ v) y :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hv).2.2.differentiable one_ne_zero y
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b₀ hv2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrow : ∀ q : Fin (d + 1),
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) p q •
        fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
      if q = p then fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single p 1) (EuclideanSpace.single p 1)
      else 0 := fun q ↦ by
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp, Matrix.one_apply_ne (Ne.symm hqp)]
  simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hb0 : b₀ p = EuclideanSpace.single p (1 : ℝ) := by simp [b₀]
  have hdir : HasFDerivAt (fun z ↦ fderiv ℝ v z (b₀ p))
      ((ContinuousLinearMap.apply ℝ ℝ (b₀ p)).comp (fderiv ℝ (fderiv ℝ v) y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ (b₀ p)).hasFDerivAt.comp y hv2.hasFDerivAt
  rw [hdir.fderiv]; simp [hb0]

end MollificationAndSchauderHelpers

/-! ### Section 2: Stein–Poisson `C²` Existence, Uniqueness, and Duality (`\label{lem:PoisGrad}`) -/

section BlockDominantSteinPoisson

private lemma opNorm_compContinuousLinearMap_le_of_isometry {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ∀ w, ‖L w‖ = ‖w‖)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ F) ℝ) :
    ‖T.compContinuousLinearMap (fun _ ↦ L)‖ ≤ ‖T‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg T) fun w ↦ by
    calc ‖T (fun j ↦ L (w j))‖ ≤ ‖T‖ * ∏ j : Fin 2, ‖L (w j)‖ := T.le_opNorm _
      _ = ‖T‖ * ∏ j : Fin 2, ‖w j‖ := by simp_rw [hL]

private lemma schauder_radius_c2alpha_bound_of_block_dominance {n m : ℕ} (hm : m ∣ n)
    (hn : 0 < n) {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {uSeq : ℕ → GridSpace n → ℝ} {φSeq : ℕ → GridSpace n → ℝ} {L_H_Seq : ℕ → ℝ}
    (hu_cd : ∀ k, ContDiff ℝ 2 (uSeq k)) (hu0 : ∀ k, uSeq k 0 = 0)
    (hPDE : ∀ k x, Δ (uSeq k) x - ⟪∇ V x, ∇ (uSeq k) x⟫_ℝ = φSeq k x)
    (hu_grad_bd : ∀ k x, ‖∇ (uSeq k) x‖ ≤ κ⁻¹)
    (hu_hess_lip : ∀ k, LipschitzWith (L_H_Seq k).toNNReal (iteratedFDeriv ℝ 2 (uSeq k)))
    (hφ_lip : ∀ k, LipschitzWith 1 (φSeq k)) (R : ℕ) :
    ∃ M_R : ℝ≥0, ∀ k,
      HolderOnWith M_R (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 (uSeq k))
        (closedBall (0 : GridSpace n) ((R : ℝ) + 1)) ∧
      (∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1), ‖fderiv ℝ (uSeq k) x‖ ≤ M_R) ∧
      (∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1),
        ‖iteratedFDeriv ℝ 2 (uSeq k) x‖ ≤ M_R) := by
  obtain ⟨hVcd, hκ, hL2, _, _, hV_hess, _, _⟩ := hasUniformBlockHessianDominance_data hV
  let d : ℕ := n * n - 1
  have hd : n * n = d + 1 := by have : 0 < n * n := Nat.mul_pos hn hn; omega
  have he_nonempty : Nonempty (GridSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv.trans (finCongr hd))⟩
  obtain ⟨e⟩ := he_nonempty
  let L_fwd : GridSpace n →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := e
  let L_symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] GridSpace n := e.symm
  let b₀ := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let r : ℝ := (R : ℝ) + 1
  have hr : 0 < r := by positivity
  let α : ℝ≥0 := 1 / 2
  have hα : 0 < α := by norm_num
  have hα1 : α < 1 := by norm_num
  obtain ⟨Mb, hMb_eq⟩ : ∃ M : ℝ≥0, M = (‖∇ V 0‖ + L₂ * (2 * r)).toNNReal := ⟨_, rfl⟩
  obtain ⟨K_rhs, hK_rhs_eq⟩ :
      ∃ K : ℝ≥0, K = ((2 * (2 * r)) ^ (1 - (α : ℝ))).toNNReal := ⟨_, rfl⟩
  obtain ⟨Kb, hKb_eq⟩ : ∃ K : ℝ≥0, K = L₂.toNNReal * K_rhs := ⟨_, rfl⟩
  obtain ⟨C_S, hC_S, hSchauder⟩ :=
    TauCeti.PDE.exists_c2alpha_interior_bounds_of_sum_smul_fderiv_fderiv_add_fderiv
      (n := d) hα hα1 1 1 hr 0 Mb Kb
  obtain ⟨Mu, hMu_eq⟩ : ∃ M : ℝ≥0, M = (κ⁻¹ * (2 * r)).toNNReal := ⟨_, rfl⟩
  obtain ⟨M_R, hM_R_def⟩ : ∃ M : ℝ≥0, M = (C_S * ((Mu : ℝ) + K_rhs)).toNNReal := ⟨_, rfl⟩
  have hMb_coe : (Mb : ℝ) = ‖∇ V 0‖ + L₂ * (2 * r) := by
    rw [hMb_eq, Real.coe_toNNReal _ (by positivity)]
  have hMu_coe : (Mu : ℝ) = κ⁻¹ * (2 * r) := by
    rw [hMu_eq, Real.coe_toNNReal _ (by positivity)]
  have hM_R_eq : (M_R : ℝ) = C_S * ((Mu : ℝ) + K_rhs) := by
    rw [hM_R_def, Real.coe_toNNReal _ (by positivity)]
  let a_ell : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun _ ↦ 1
  let b_ell : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun y ↦ -e (∇ V (e.symm y))
  have ha_ell : TauCeti.PDE.UniformlyEllipticOn (ball 0 (2 * r)) a_ell 1 1 :=
    TauCeti.PDE.uniformlyEllipticOn_const_one_one _
  have ha_hol : ∀ p q, HolderOnWith 0 α (fun y ↦ a_ell y p q) (ball 0 (2 * r)) := fun p q ↦
    HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp [a_ell]
  have hb_lip : LipschitzWith L₂.toNNReal b_ell := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L₂ hL2]
    have heq : b_ell y₁ - b_ell y₂ = -e (∇ V (e.symm y₁) - ∇ V (e.symm y₂)) := by
      dsimp only [b_ell]; rw [map_sub]; abel
    rw [heq, norm_neg, e.norm_map]
    have hVg_diff : Differentiable ℝ (∇ V) :=
      ((hVcd.of_le (by norm_num)).gradient_right (m := 1) le_rfl).differentiable one_ne_zero
    have hdiff := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hVg_diff z)
      (fun z _ ↦ hV_hess z) (mem_univ (e.symm y₂)) (mem_univ (e.symm y₁))
    rwa [← map_sub, e.symm.norm_map] at hdiff
  have hMb : ∀ y ∈ ball 0 (2 * r), ‖b_ell y‖ ≤ Mb := fun y hy ↦ by
    rw [mem_ball, dist_zero_right] at hy
    rw [hMb_coe]
    have hnb : ‖b_ell y‖ = ‖∇ V (e.symm y)‖ := by simp [b_ell]
    rw [hnb]
    refine (norm_gradient_le_linear_of_blockDominance hV (e.symm y)).trans ?_
    have hnorm : ‖e.symm y‖ ≤ 2 * r := by rw [e.symm.norm_map]; exact hy.le
    gcongr
  have hKb : HolderOnWith Kb α b_ell (ball 0 (2 * r)) := by
    have hpre := holderOnWith_of_lipschitzWith_ball hb_lip 0 (r := 2 * r) (by positivity) hα1.le
    rwa [← hK_rhs_eq, ← hKb_eq] at hpre
  refine ⟨M_R, fun k ↦ ?_⟩
  let v_k : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := uSeq k ∘ e.symm
  have hv_cd : ContDiffOn ℝ 2 v_k (ball 0 (2 * r)) :=
    ((hu_cd k).comp L_symm.contDiff).contDiffOn
  have hv_Mu : ∀ y ∈ ball 0 (2 * r), |v_k y| ≤ Mu := fun y hy ↦ by
    rw [mem_ball, dist_zero_right] at hy
    rw [hMu_coe]
    have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hu_cd k).differentiable (by norm_num) z)
      (fun z _ ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hu_grad_bd k z)
      (mem_univ 0) (mem_univ (e.symm y))
    rw [hu0 k, sub_zero, sub_zero, Real.norm_eq_abs, e.symm.norm_map] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hy.le (by positivity))
  have hv_qual : ∀ ρ < 2 * r,
      ∃ V' : ℝ≥0, HolderOnWith V' α (iteratedFDeriv ℝ 2 v_k) (closedBall 0 ρ) := fun ρ _ ↦ by
    by_cases hρ : 0 ≤ ρ
    · have hv_lip2 : LipschitzWith ((L_H_Seq k).toNNReal * 1) (iteratedFDeriv ℝ 2 v_k) := by
        refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
        rw [dist_eq_norm, dist_eq_norm, mul_one]
        have hiter_eq : ∀ y, iteratedFDeriv ℝ 2 v_k y =
            (iteratedFDeriv ℝ 2 (uSeq k) (e.symm y)).compContinuousLinearMap (fun _ ↦ L_symm) :=
          fun y ↦ L_symm.iteratedFDeriv_comp_right_of_rightInverse L_fwd
            (fun z ↦ e.symm_apply_apply z) (uSeq k) y
        rw [hiter_eq y₁, hiter_eq y₂]
        have hsub :
            (iteratedFDeriv ℝ 2 (uSeq k) (e.symm y₁)).compContinuousLinearMap (fun _ ↦ L_symm) -
              (iteratedFDeriv ℝ 2 (uSeq k) (e.symm y₂)).compContinuousLinearMap
                (fun _ ↦ L_symm) =
            (iteratedFDeriv ℝ 2 (uSeq k) (e.symm y₁) -
              iteratedFDeriv ℝ 2 (uSeq k) (e.symm y₂)).compContinuousLinearMap
                (fun _ ↦ L_symm) := ContinuousMultilinearMap.ext fun w ↦ rfl
        rw [hsub]
        refine (opNorm_compContinuousLinearMap_le_of_isometry L_symm
          (fun w ↦ e.symm.norm_map w) _).trans ?_
        have hd := (hu_hess_lip k).dist_le_mul (e.symm y₁) (e.symm y₂)
        rwa [dist_eq_norm, dist_eq_norm, ← map_sub, e.symm.norm_map] at hd
      exact ⟨_, holderOnWith_of_lipschitzWith_closedBall hv_lip2 0 hρ hα1.le⟩
    · exact ⟨0, HolderOnWith.of_dist_le fun y₁ hy₁ ↦ by
        rw [mem_closedBall, dist_zero_right] at hy₁; linarith [norm_nonneg y₁]⟩
  have hv_L_eq : ∀ y,
      (∑ p : Fin (d + 1), ∑ q : Fin (d + 1), a_ell y p q •
        fderiv ℝ (fderiv ℝ v_k) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
        fderiv ℝ v_k y (b_ell y)) = φSeq k (e.symm y) := fun y ↦ by
    have hv_c2 : ContDiff ℝ 2 v_k := (hu_cd k).comp L_symm.contDiff
    rw [schauder_principal_eq_laplacian hv_c2 y,
      laplacian_comp_linearIsometryEquiv e b₀ (hu_cd k) y]
    have hgrad_inner : fderiv ℝ v_k y (b_ell y) = -⟪∇ V (e.symm y), ∇ (uSeq k) (e.symm y)⟫_ℝ := by
      have hv1 : HasFDerivAt v_k ((fderiv ℝ (uSeq k) (e.symm y)).comp L_symm) y :=
        ((hu_cd k).differentiable (by norm_num) (e.symm y)).hasFDerivAt.comp y
          L_symm.hasFDerivAt
      rw [hv1.fderiv]; dsimp only [b_ell, L_symm]
      simp [e.symm_apply_apply]
    rw [hgrad_inner, ← sub_eq_add_neg, hPDE k (e.symm y)]
  have hv_K : HolderOnWith K_rhs α (fun y ↦
      ∑ p : Fin (d + 1), ∑ q : Fin (d + 1), a_ell y p q •
        fderiv ℝ (fderiv ℝ v_k) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
        fderiv ℝ v_k y (b_ell y)) (ball 0 (2 * r)) := by
    have heq_fn : (fun y ↦
        ∑ p : Fin (d + 1), ∑ q : Fin (d + 1), a_ell y p q •
          fderiv ℝ (fderiv ℝ v_k) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
          fderiv ℝ v_k y (b_ell y)) = fun y ↦ φSeq k (e.symm y) := funext hv_L_eq
    rw [heq_fn]
    have hL_lip : LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ φSeq k (e.symm y)) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        have hd := (hφ_lip k).dist_le_mul (e.symm y₁) (e.symm y₂)
        rw [dist_eq_norm (e.symm y₁), ← map_sub, e.symm.norm_map, ← dist_eq_norm y₁ y₂,
          dist_eq_norm] at hd
        exact hd
    have hpre := holderOnWith_of_lipschitzWith_ball hL_lip 0 (r := 2 * r) (by positivity) hα1.le
    rwa [one_mul, ← hK_rhs_eq] at hpre
  obtain ⟨hv_hol, hv_1, hv_2⟩ :=
    hSchauder ha_ell ha_hol hMb hKb hv_cd hv_Mu hv_qual hv_K
  have hcomp_fwd : ∀ x,
      iteratedFDeriv ℝ 2 (uSeq k) x =
        (iteratedFDeriv ℝ 2 v_k (e x)).compContinuousLinearMap (fun _ ↦ L_fwd) := fun x ↦ by
    have hu_eq : uSeq k = v_k ∘ e := funext fun z ↦ by simp [v_k]
    conv_lhs => rw [hu_eq]
    exact L_fwd.iteratedFDeriv_comp_right_of_rightInverse L_symm
      (fun z ↦ e.apply_symm_apply z) v_k x
  refine ⟨HolderOnWith.of_dist_le fun x₁ hx₁ x₂ hx₂ ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [dist_eq_norm, hcomp_fwd x₁, hcomp_fwd x₂]
    have hsub :
        (iteratedFDeriv ℝ 2 v_k (e x₁)).compContinuousLinearMap (fun _ ↦ L_fwd) -
          (iteratedFDeriv ℝ 2 v_k (e x₂)).compContinuousLinearMap (fun _ ↦ L_fwd) =
        (iteratedFDeriv ℝ 2 v_k (e x₁) -
          iteratedFDeriv ℝ 2 v_k (e x₂)).compContinuousLinearMap (fun _ ↦ L_fwd) := by
      ext w; simp
    rw [hsub]
    refine (opNorm_compContinuousLinearMap_le_of_isometry L_fwd (fun w ↦ e.norm_map w) _).trans ?_
    have hx₁' : e x₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r := by
      simpa [mem_closedBall, dist_zero_right] using hx₁
    have hx₂' : e x₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r := by
      simpa [mem_closedBall, dist_zero_right] using hx₂
    have hd := hv_hol.dist_le hx₁' hx₂'
    rw [dist_eq_norm, dist_eq_norm (e x₁), ← map_sub, e.norm_map, ← hM_R_def,
      ← dist_eq_norm x₁ x₂] at hd
    exact hd
  · have hu_eq : uSeq k = v_k ∘ e := funext fun z ↦ by simp [v_k]
    have hf1 : fderiv ℝ (uSeq k) x = (fderiv ℝ v_k (e x)).comp L_fwd := by
      rw [hu_eq]
      exact (((hu_cd k).comp L_symm.contDiff).differentiable (by norm_num) (e x)).hasFDerivAt.comp
        x L_fwd.hasFDerivAt |>.fderiv
    rw [hf1]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hx' : e x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r := by
      simpa [mem_closedBall, dist_zero_right] using hx
    have hL1 : ‖L_fwd‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simp [L_fwd]
    calc ‖fderiv ℝ v_k (e x)‖ * ‖L_fwd‖
        ≤ (C_S * ((Mu : ℝ) + K_rhs)) * 1 :=
          mul_le_mul (hv_1 (e x) hx') hL1 (norm_nonneg _) (by positivity)
      _ = M_R := by rw [mul_one, hM_R_eq]
  · have hx' : e x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r := by
      simpa [mem_closedBall, dist_zero_right] using hx
    rw [hcomp_fwd x]
    exact (opNorm_compContinuousLinearMap_le_of_isometry L_fwd (fun w ↦ e.norm_map w) _).trans
      ((hv_2 (e x) hx').trans_eq hM_R_eq.symm)

/-- Global `C²` existence, elliptic Stein–Poisson identity `Δ u - ⟪∇ V, ∇ u⟫_ℝ = φ(xᵢ) - E[φ(Xᵢ)]`,
and `ℓ₁`-block gradient control `∑ j, ‖∇_j u‖_{L^∞} ≤ κ⁻¹` for any `1`-Lipschitz block
observable `φ₀ : GridSpace m → ℝ` under uniform block-diagonal Hessian dominance
(`\label{lem:PoisGrad}`). -/
theorem exists_stein_poisson_solution_of_block_dominance {n m : ℕ} (hm : m ∣ n) (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    (i : Fin (n / m) × Fin (n / m)) {φ₀ : GridSpace m → ℝ} (hφ₀ : LipschitzWith 1 φ₀) :
    let ν := normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    let c₀ := ∫ z, φ₀ (imageBlock hm i z) ∂ν
    ∃ (u : GridSpace n → ℝ) (B : Fin (n / m) × Fin (n / m) → ℝ),
      ContDiff ℝ 2 u ∧
      u 0 = 0 ∧
      (∀ x, Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ = φ₀ (imageBlock hm i x) - c₀) ∧
      (∀ j, 0 ≤ B j) ∧
      (∀ x j, ‖imageBlock hm j (∇ u x)‖ ≤ B j) ∧
      (∑ j, B j ≤ κ⁻¹) ∧
      (∀ x, ‖∇ u x‖ ≤ κ⁻¹) ∧
      (∃ B₂, ∀ x, |Δ u x| ≤ B₂ * (1 + ‖x‖ ^ 2)) := by
  intro ν c₀
  classical
  obtain ⟨hVcd, hκ, hL2, _, _, hV_hess, _, _⟩ := hasUniformBlockHessianDominance_data hV
  obtain ⟨c_coerc, hc_coerc, C_coerc, hV_low⟩ := quadratic_coercivity_of_blockDominance hV
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_boltzmann hVcd.continuous ⟨c_coerc, hc_coerc, C_coerc, hV_low⟩
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rcases zero_dvd_iff.mp hm with rfl; omega
    · exact hpos
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
  let ψ : ℕ → GridSpace m → ℝ := fun k ↦
    radialMollification normalizedRadialBump (δ k) φ₀
  have hbump_supp : ∀ y : GridSpace m, 1 ≤ ‖y‖ → normalizedRadialBump y = 0 := fun _ ↦
    normalizedRadialBump_eq_zero_of_one_le_norm
  have hψ_cd : ∀ k, ContDiff ℝ 3 (ψ k) := fun k ↦
    contDiff_radialMollification (hδ_pos k) hbump_supp contDiff_normalizedRadialBump
      hφ₀.continuous.locallyIntegrable
  have hψ_lip : ∀ k, LipschitzWith 1 (ψ k) := fun k ↦
    lipschitzWith_radialMollification (hδ_pos k)
      (contDiff_normalizedRadialBump (n := 0)).continuous normalizedRadialBump_nonneg
      hbump_supp integral_normalizedRadialBump hφ₀
  have hψ_grad : ∀ k w, ‖∇ (ψ k) w‖ ≤ 1 := fun k w ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzWith ((hψ_cd k).differentiable (by norm_num)) (hψ_lip k) w
  have hψ_sub : ∀ k w, |ψ k w - φ₀ w| ≤ δ k := fun k w ↦ by
    simpa only [NNReal.coe_one, one_mul] using
      abs_radialMollification_sub_le_of_lipschitzWith (hδ_pos k) normalizedRadialBump_nonneg
        hbump_supp integral_normalizedRadialBump hφ₀
  have hψ_int : ∀ k, Integrable (fun z ↦ ψ k (imageBlock hm i z)) ν := fun k ↦ by
    refine integrable_boltzmann_of_poly_growth hVcd.continuous.measurable hc_coerc hV_low
      ((hψ_cd k).continuous.comp (imageBlock hm i).continuous).aestronglyMeasurable
      (B := |ψ k 0| + 1) (k := 1) fun z ↦ ?_
    have hdist := (hψ_lip k).dist_le_mul (imageBlock hm i z) 0
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right] at hdist
    have htri : |ψ k (imageBlock hm i z)| ≤ |ψ k 0| + ‖imageBlock hm i z‖ := by
      linarith [abs_sub_abs_le_abs_sub (ψ k (imageBlock hm i z)) (ψ k 0)]
    have hnorm := norm_imageBlock_le hm i z
    have hnn : 0 ≤ |ψ k 0| := abs_nonneg _
    nlinarith [pow_one ‖z‖, norm_nonneg z]
  have hφ0_int : Integrable (fun z ↦ φ₀ (imageBlock hm i z)) ν := by
    refine integrable_boltzmann_of_poly_growth hVcd.continuous.measurable hc_coerc hV_low
      (hφ₀.continuous.comp (imageBlock hm i).continuous).aestronglyMeasurable
      (B := |φ₀ 0| + 1) (k := 1) fun z ↦ ?_
    have hdist := hφ₀.dist_le_mul (imageBlock hm i z) 0
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right] at hdist
    have htri : |φ₀ (imageBlock hm i z)| ≤ |φ₀ 0| + ‖imageBlock hm i z‖ := by
      linarith [abs_sub_abs_le_abs_sub (φ₀ (imageBlock hm i z)) (φ₀ 0)]
    have hnorm := norm_imageBlock_le hm i z
    have hnn : 0 ≤ |φ₀ 0| := abs_nonneg _
    nlinarith [pow_one ‖z‖, norm_nonneg z]
  let cSeq : ℕ → ℝ := fun k ↦ ∫ z, ψ k (imageBlock hm i z) ∂ν
  have hc_sub : ∀ k, |cSeq k - c₀| ≤ δ k := fun k ↦ by
    dsimp only [cSeq, c₀]
    rw [← integral_sub (hψ_int k) hφ0_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ z, ‖ψ k (imageBlock hm i z) - φ₀ (imageBlock hm i z)‖ ∂ν
        ≤ ∫ _z, δ k ∂ν :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun z ↦ hψ_sub k (imageBlock hm i z))
      _ = δ k := by simp
  let φSeq : ℕ → GridSpace n → ℝ := fun k x ↦ ψ k (imageBlock hm i x) - cSeq k
  have hφ_sub : ∀ k x, |φSeq k x - (φ₀ (imageBlock hm i x) - c₀)| ≤ 2 * δ k := fun k x ↦ by
    have heq : φSeq k x - (φ₀ (imageBlock hm i x) - c₀) =
        (ψ k (imageBlock hm i x) - φ₀ (imageBlock hm i x)) - (cSeq k - c₀) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [hψ_sub k (imageBlock hm i x), hc_sub k])
  have hφ_lip : ∀ k, LipschitzWith 1 (φSeq k) := fun k ↦ by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    have h1 := (hψ_lip k).dist_le_mul (imageBlock hm i x₁) (imageBlock hm i x₂)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub] at h1
    calc |φSeq k x₁ - φSeq k x₂| = |ψ k (imageBlock hm i x₁) - ψ k (imageBlock hm i x₂)| := by
          simp [φSeq]
      _ ≤ ‖imageBlock hm i (x₁ - x₂)‖ := h1
      _ ≤ ‖x₁ - x₂‖ := norm_imageBlock_le hm i (x₁ - x₂)
      _ = dist x₁ x₂ := (dist_eq_norm _ _).symm
  let g : Fin (n / m) × Fin (n / m) → ℝ := fun j ↦ if j = i then 1 else 0
  have hg_nn : ∀ j, 0 ≤ g j := fun j ↦ by dsimp only [g]; split_ifs <;> norm_num
  have hg_sum : ∑ j, g j = 1 := by simp [g]
  have hφ_grad_blk : ∀ k x j, ‖imageBlock hm j (∇ (φSeq k) x)‖ ≤ g j := fun k x j ↦ by
    have hgrad : ∇ (φSeq k) x = embedImageBlock hm i (∇ (ψ k) (imageBlock hm i x)) := by
      have hdiff_ψ : DifferentiableAt ℝ (ψ k) (imageBlock hm i x) :=
        (hψ_cd k).differentiable (by norm_num) _
      have hhas :
          HasGradientAt (φSeq k) (embedImageBlock hm i (∇ (ψ k) (imageBlock hm i x))) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hf : HasFDerivAt (fun z ↦ ψ k (imageBlock hm i z) - cSeq k)
            ((fderiv ℝ (ψ k) (imageBlock hm i x)).comp (imageBlock hm i)) x :=
          (hdiff_ψ.hasFDerivAt.comp x (imageBlock hm i).hasFDerivAt).sub_const _
        refine hf.congr_fderiv ?_
        ext v
        simp [toDual_apply_apply, inner_embedImageBlock_left, inner_gradient_left]
      exact hhas.gradient
    rw [hgrad]
    by_cases hji : j = i
    · rw [hji]; simp [g, hψ_grad k (imageBlock hm i x)]
    · rw [imageBlock_embedImageBlock_of_ne hm hji, norm_zero]; exact hg_nn j
  have hRes : ∀ k, ∃ (u : GridSpace n → ℝ) (B : Fin (n / m) × Fin (n / m) → ℝ) (C₂ L_H : ℝ),
      ContDiff ℝ 2 u ∧ u 0 = 0 ∧
      (∀ x, Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ = φSeq k x) ∧
      (∀ j, 0 ≤ B j) ∧
      (∀ x j, ‖imageBlock hm j (∇ u x)‖ ≤ B j) ∧
      (∑ j, B j ≤ κ⁻¹) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂) ∧
      LipschitzWith L_H.toNNReal (iteratedFDeriv ℝ 2 u) := fun k ↦ by
    let B₂k : ℝ :=
      mollifierSecondDerivConst (normalizedRadialBump : GridSpace m → ℝ) *
        (1 : ℝ≥0) * (δ k) ^ ((1 : ℝ) - 2)
    have hB2_nn : 0 ≤ B₂k :=
      mul_nonneg (mul_nonneg (mollifierSecondDerivConst_nonneg _) zero_le_one)
        (Real.rpow_nonneg (hδ_pos k).le _)
    have hψ2 : ∀ w, ‖iteratedFDeriv ℝ 2 (ψ k) w‖ ≤ B₂k := fun w ↦
      norm_iteratedFDeriv_two_radialMollification_le_of_holderOnWith (hδ_pos k) hbump_supp
        (contDiff_normalizedRadialBump (n := 2))
        hφ₀.continuous.locallyIntegrable ((hφ₀.holderWith).holderOnWith (closedBall w (δ k)))
    obtain ⟨B₃k, hB3_nn, hψ3⟩ := exists_norm_iteratedFDeriv_three_radialMollification_le (hδ_pos k)
      (contDiff_normalizedRadialBump (n := 3)) hbump_supp hφ₀
    have hφk_cd : ContDiff ℝ 3 (φSeq k) :=
      ((hψ_cd k).comp (imageBlock hm i).contDiff).sub contDiff_const
    have hφk_2 : ∀ x, ‖iteratedFDeriv ℝ 2 (φSeq k) x‖ ≤ B₂k := fun x ↦ by
      have heq : φSeq k = (fun w ↦ ψ k w - cSeq k) ∘ imageBlock hm i := rfl
      have hcd2 : ContDiff ℝ 2 (fun w ↦ ψ k w - cSeq k) :=
        ((hψ_cd k).of_le (by norm_num)).sub contDiff_const
      rw [heq]
      refine ((imageBlock hm i).norm_iteratedFDeriv_comp_right_le hcd2 x le_rfl).trans ?_
      have hsub : iteratedFDeriv ℝ 2 (fun w ↦ ψ k w - cSeq k) (imageBlock hm i x) =
          iteratedFDeriv ℝ 2 (ψ k) (imageBlock hm i x) := by
        have heq_add : (fun w ↦ ψ k w - cSeq k) = ψ k + fun _ ↦ -cSeq k :=
          funext fun w ↦ sub_eq_add_neg _ _
        rw [heq_add, iteratedFDeriv_add_apply ((hψ_cd k).of_le (by norm_num)).contDiffAt
          contDiffAt_const, iteratedFDeriv_const_of_ne (by decide), Pi.zero_apply, add_zero]
      rw [hsub]
      calc ‖iteratedFDeriv ℝ 2 (ψ k) (imageBlock hm i x)‖ * ‖imageBlock hm i‖ ^ 2
          ≤ B₂k * 1 ^ 2 := mul_le_mul (hψ2 _) (pow_le_pow_left₀ (norm_nonneg _)
            (opNorm_imageBlock_le_one hm i) 2) (by positivity) hB2_nn
        _ = B₂k := by ring
    have hφk_3 : ∀ x, ‖iteratedFDeriv ℝ 3 (φSeq k) x‖ ≤ B₃k := fun x ↦ by
      have heq : φSeq k = (fun w ↦ ψ k w - cSeq k) ∘ imageBlock hm i := rfl
      have hcd3 : ContDiff ℝ 3 (fun w ↦ ψ k w - cSeq k) := (hψ_cd k).sub contDiff_const
      rw [heq]
      refine ((imageBlock hm i).norm_iteratedFDeriv_comp_right_le hcd3 x le_rfl).trans ?_
      have hsub : iteratedFDeriv ℝ 3 (fun w ↦ ψ k w - cSeq k) (imageBlock hm i x) =
          iteratedFDeriv ℝ 3 (ψ k) (imageBlock hm i x) := by
        have heq_add : (fun w ↦ ψ k w - cSeq k) = ψ k + fun _ ↦ -cSeq k :=
          funext fun w ↦ sub_eq_add_neg _ _
        rw [heq_add, iteratedFDeriv_add_apply (hψ_cd k).contDiffAt contDiffAt_const,
          iteratedFDeriv_const_of_ne (by decide), Pi.zero_apply, add_zero]
      rw [hsub]
      calc ‖iteratedFDeriv ℝ 3 (ψ k) (imageBlock hm i x)‖ * ‖imageBlock hm i‖ ^ 3
          ≤ B₃k * 1 ^ 3 := mul_le_mul (hψ3 _) (pow_le_pow_left₀ (norm_nonneg _)
            (opNorm_imageBlock_le_one hm i) 3) (by positivity) hB3_nn
        _ = B₃k := by ring
    have hφk_int : ∫ x, φSeq k x ∂ν = 0 := by
      dsimp only [φSeq, cSeq]
      rw [integral_sub (hψ_int k) (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    obtain ⟨u, B, C₂, L_H, hu_cd, hu0, hPDE, hB_nn, hu_blk, hB_sum, hu_f2, hu_lip⟩ :=
      exists_smooth_stein_poisson_solution_of_block_dominance hn hV hφk_cd hg_nn (hφ_grad_blk k)
        hB2_nn hB3_nn hφk_2 hφk_3 hφk_int
    rw [hg_sum, mul_one] at hB_sum
    exact ⟨u, B, C₂, L_H, hu_cd, hu0, hPDE, hB_nn, hu_blk, hB_sum, hu_f2, hu_lip⟩
  let uSeq : ℕ → GridSpace n → ℝ := fun k ↦ Classical.choose (hRes k)
  let BSeq : ℕ → Fin (n / m) × Fin (n / m) → ℝ := fun k ↦
    Classical.choose (Classical.choose_spec (hRes k))
  let L_H_Seq : ℕ → ℝ := fun k ↦
    Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hRes k))))
  have huSpec : ∀ k,
      ContDiff ℝ 2 (uSeq k) ∧ uSeq k 0 = 0 ∧
      (∀ x, Δ (uSeq k) x - ⟪∇ V x, ∇ (uSeq k) x⟫_ℝ = φSeq k x) ∧
      (∀ j, 0 ≤ BSeq k j) ∧
      (∀ x j, ‖imageBlock hm j (∇ (uSeq k) x)‖ ≤ BSeq k j) ∧
      (∑ j, BSeq k j ≤ κ⁻¹) ∧
      LipschitzWith (L_H_Seq k).toNNReal (iteratedFDeriv ℝ 2 (uSeq k)) := fun k ↦ by
    have h := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hRes k))))
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  have hu_grad_bd : ∀ k x, ‖∇ (uSeq k) x‖ ≤ κ⁻¹ := fun k x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← sum_norm_imageBlock_sq hm]
    calc ∑ j, ‖imageBlock hm j (∇ (uSeq k) x)‖ ^ 2
        ≤ ∑ j, BSeq k j ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((huSpec k).2.2.2.2.1 x j) 2
      _ ≤ (∑ j, BSeq k j) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ (huSpec k).2.2.2.1 j
      _ ≤ κ⁻¹ ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ (huSpec k).2.2.2.1 j)
          (huSpec k).2.2.2.2.2.1 2
  have hS_est : ∀ R : ℕ, ∃ M_R : ℝ≥0, ∀ k,
      HolderOnWith M_R (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 (uSeq k))
        (closedBall (0 : GridSpace n) ((R : ℝ) + 1)) ∧
      (∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1), ‖fderiv ℝ (uSeq k) x‖ ≤ M_R) ∧
      (∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1),
        ‖iteratedFDeriv ℝ 2 (uSeq k) x‖ ≤ M_R) := fun R ↦
    schauder_radius_c2alpha_bound_of_block_dominance hm hn hV (fun k ↦ (huSpec k).1)
      (fun k ↦ (huSpec k).2.1) (fun k x ↦ (huSpec k).2.2.1 x) hu_grad_bd
      (fun k ↦ (huSpec k).2.2.2.2.2.2) hφ_lip R
  let M_base : ℕ → ℝ≥0 := fun R ↦ (κ⁻¹ * ((R : ℝ) + 1)).toNNReal
  let M_sch : ℕ → ℝ≥0 := fun R ↦ Classical.choose (hS_est R)
  let M_uni : ℕ → ℝ≥0 := fun R ↦ max (M_base R) (M_sch R)
  have hM_spec : ∀ (R : ℕ) k,
      (∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1), |uSeq k x| ≤ M_uni R) ∧
      (∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1), ‖fderiv ℝ (uSeq k) x‖ ≤ M_uni R) ∧
      (∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1),
        ‖iteratedFDeriv ℝ 2 (uSeq k) x‖ ≤ M_uni R) ∧
      HolderOnWith (M_uni R) (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 (uSeq k))
        (closedBall (0 : GridSpace n) ((R : ℝ) + 1)) := fun R k ↦ by
    have hS := Classical.choose_spec (hS_est R) k
    have h1 : (M_sch R : ℝ) ≤ M_uni R := NNReal.coe_le_coe.mpr (le_max_right _ _)
    have h2 : (M_base R : ℝ) ≤ M_uni R := NNReal.coe_le_coe.mpr (le_max_left _ _)
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ (hS.2.1 x hx).trans h1, fun x hx ↦ (hS.2.2 x hx).trans h1,
      hS.1.mono_const (le_max_right _ _)⟩
    rw [mem_closedBall, dist_zero_right] at hx
    have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (huSpec k).1.differentiable (by norm_num) z)
      (fun z _ ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hu_grad_bd k z)
      (mem_univ 0) (mem_univ x)
    rw [(huSpec k).2.1, sub_zero, sub_zero, Real.norm_eq_abs] at hlip
    have hmb : κ⁻¹ * ((R : ℝ) + 1) ≤ M_base R := le_max_left _ _
    exact hlip.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans (hmb.trans h2))
  obtain ⟨ψ_sub, u, hψ_mono, hu_cd, hlim0, hlim1, hlim2⟩ :=
    exists_c2_subseq_global_of_uniform_c2alpha hn (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (fun k ↦ (huSpec k).1) (fun R k ↦ (hM_spec R k).1) (fun R k ↦ (hM_spec R k).2.1)
      (fun R k ↦ (hM_spec R k).2.2.1) (fun R k ↦ (hM_spec R k).2.2.2)
  let K_B : Set (Fin (n / m) × Fin (n / m) → ℝ) := Set.univ.pi fun _ ↦ Icc 0 κ⁻¹
  have hK_mem : ∀ k, BSeq (ψ_sub k) ∈ K_B := fun k j _ ↦
    ⟨(huSpec (ψ_sub k)).2.2.2.1 j,
      (Finset.single_le_sum (fun l _ ↦ (huSpec (ψ_sub k)).2.2.2.1 l) (Finset.mem_univ j)).trans
        (huSpec (ψ_sub k)).2.2.2.2.2.1⟩
  obtain ⟨B_lim, -, σ, hσ_mono, hB_lim⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq
    hK_mem
  let χ : ℕ → ℕ := ψ_sub ∘ σ
  have hχ_mono : StrictMono χ := hψ_mono.comp hσ_mono
  have hu_at : ∀ x, Tendsto (fun m ↦ uSeq (χ m) x) atTop (𝓝 (u x)) := fun x ↦ by
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    exact ((hlim0 R).tendsto_at (by simp [mem_closedBall, dist_zero_right]; linarith)).comp
      hσ_mono.tendsto_atTop
  have hf1_at : ∀ x, Tendsto (fun m ↦ fderiv ℝ (uSeq (χ m)) x) atTop (𝓝 (fderiv ℝ u x)) :=
    fun x ↦ by
      obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
      exact ((hlim1 R).tendsto_at (by simp [mem_closedBall, dist_zero_right]; linarith)).comp
        hσ_mono.tendsto_atTop
  have hf2_at : ∀ x, Tendsto (fun m ↦ fderiv ℝ (fderiv ℝ (uSeq (χ m))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ u) x)) := fun x ↦ by
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    exact ((hlim2 R).tendsto_at (by simp [mem_closedBall, dist_zero_right]; linarith)).comp
      hσ_mono.tendsto_atTop
  have hgrad_at : ∀ x, Tendsto (fun m ↦ ∇ (uSeq (χ m)) x) atTop (𝓝 (∇ u x)) := fun x ↦
    ((toDual ℝ (GridSpace n)).symm.continuous.tendsto _).comp (hf1_at x)
  have hu0 : u 0 = 0 :=
    tendsto_nhds_unique (hu_at 0) (tendsto_const_nhds.congr fun m ↦ ((huSpec (χ m)).2.1).symm)
  have hB_nn : ∀ j, 0 ≤ B_lim j := fun j ↦
    ge_of_tendsto ((continuous_apply j).tendsto _ |>.comp hB_lim)
      (Eventually.of_forall fun m ↦ (huSpec (χ m)).2.2.2.1 j)
  have hB_sum : ∑ j, B_lim j ≤ κ⁻¹ :=
    le_of_tendsto (tendsto_finsetSum Finset.univ fun j _ ↦
        (continuous_apply j).tendsto _ |>.comp hB_lim)
      (Eventually.of_forall fun m ↦ (huSpec (χ m)).2.2.2.2.2.1)
  have hu_blk : ∀ x j, ‖imageBlock hm j (∇ u x)‖ ≤ B_lim j := fun x j ↦
    le_of_tendsto_of_tendsto (((imageBlock hm j).continuous.norm.tendsto _).comp (hgrad_at x))
      ((continuous_apply j).tendsto _ |>.comp hB_lim)
      (Eventually.of_forall fun m ↦ (huSpec (χ m)).2.2.2.2.1 x j)
  have hu_grad : ∀ x, ‖∇ u x‖ ≤ κ⁻¹ := fun x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← sum_norm_imageBlock_sq hm]
    calc ∑ j, ‖imageBlock hm j (∇ u x)‖ ^ 2
        ≤ ∑ j, B_lim j ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hu_blk x j) 2
      _ ≤ (∑ j, B_lim j) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hB_nn j
      _ ≤ κ⁻¹ ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hB_nn j) hB_sum 2
  have hPDE : ∀ x, Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ = φ₀ (imageBlock hm i x) - c₀ := fun x ↦ by
    let bGrid := EuclideanSpace.basisFun (Fin n × Fin n) ℝ
    have hΔ_at : Tendsto (fun m ↦ Δ (uSeq (χ m)) x) atTop (𝓝 (Δ u x)) := by
      have hdiff2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
        ((contDiff_succ_iff_fderiv (n := 1)).mp hu_cd).2.2.differentiable one_ne_zero x
      have hdiff2_m : ∀ m, DifferentiableAt ℝ (fderiv ℝ (uSeq (χ m))) x := fun m ↦
        ((contDiff_succ_iff_fderiv (n := 1)).mp (huSpec (χ m)).1).2.2.differentiable one_ne_zero x
      have hΔ_eq : ∀ {f : GridSpace n → ℝ}, DifferentiableAt ℝ (fderiv ℝ f) x →
          Δ f x = ∑ α : Fin n × Fin n, fderiv ℝ (fderiv ℝ f) x (bGrid α) (bGrid α) :=
        fun {f} hdf ↦ by
          rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply bGrid hdf]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have h1 : HasFDerivAt (fun z ↦ fderiv ℝ f z (bGrid α))
              ((ContinuousLinearMap.apply ℝ ℝ (bGrid α)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
            (ContinuousLinearMap.apply ℝ ℝ (bGrid α)).hasFDerivAt.comp x hdf.hasFDerivAt
          rw [h1.fderiv]; rfl
      rw [hΔ_eq hdiff2]
      simp_rw [fun m ↦ hΔ_eq (hdiff2_m m)]
      exact tendsto_finsetSum Finset.univ fun α _ ↦
        ((ContinuousLinearMap.apply ℝ ℝ (bGrid α)).continuous.comp
          (ContinuousLinearMap.apply ℝ (GridSpace n →L[ℝ] ℝ)
            (bGrid α)).continuous).tendsto _ |>.comp (hf2_at x)
    have hL_at : Tendsto (fun m ↦ Δ (uSeq (χ m)) x - ⟪∇ V x, ∇ (uSeq (χ m)) x⟫_ℝ) atTop
        (𝓝 (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)) :=
      hΔ_at.sub ((continuous_const.inner continuous_id).tendsto _ |>.comp (hgrad_at x))
    have hφ_lim : Tendsto (fun m ↦ φSeq (χ m) x) atTop (𝓝 (φ₀ (imageBlock hm i x) - c₀)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hδ0 : Tendsto (fun m : ℕ ↦ 2 * δ (χ m)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ δ (χ m)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp hχ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        simpa [mul_zero] using h1.const_mul 2
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ by rw [Real.norm_eq_abs]; exact hφ_sub (χ m) x) hδ0
    exact tendsto_nhds_unique (hL_at.congr (fun m ↦ (huSpec (χ m)).2.2.1 x)) hφ_lim
  refine ⟨u, B_lim, hu_cd, hu0, hPDE, hB_nn, hu_blk, hB_sum, hu_grad, ?_⟩
  let B₂ : ℝ := |φ₀ 0 - c₀| + ‖∇ V 0‖ * κ⁻¹ + 1 + L₂ * κ⁻¹
  refine ⟨B₂, fun x ↦ ?_⟩
  have h1 : |φ₀ (imageBlock hm i x) - c₀| ≤ |φ₀ 0 - c₀| + ‖x‖ := by
    have hlip := hφ₀.dist_le_mul (imageBlock hm i x) 0
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right] at hlip
    have hsub : (φ₀ (imageBlock hm i x) - c₀) - (φ₀ 0 - c₀) = φ₀ (imageBlock hm i x) - φ₀ 0 := by
      ring
    calc |φ₀ (imageBlock hm i x) - c₀|
        ≤ |(φ₀ (imageBlock hm i x) - c₀) - (φ₀ 0 - c₀)| + |φ₀ 0 - c₀| := by
          linarith [abs_sub_abs_le_abs_sub (φ₀ (imageBlock hm i x) - c₀) (φ₀ 0 - c₀)]
      _ ≤ ‖imageBlock hm i x‖ + |φ₀ 0 - c₀| := by rw [hsub]; linarith
      _ ≤ ‖x‖ + |φ₀ 0 - c₀| := by linarith [norm_imageBlock_le hm i x]
      _ = |φ₀ 0 - c₀| + ‖x‖ := add_comm _ _
  have h2 : |⟪∇ V x, ∇ u x⟫_ℝ| ≤ (‖∇ V 0‖ + L₂ * ‖x‖) * κ⁻¹ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_gradient_le_linear_of_blockDominance hV x) (hu_grad x)
        (norm_nonneg _) (by positivity))
  have hΔ : Δ u x = (φ₀ (imageBlock hm i x) - c₀) + ⟪∇ V x, ∇ u x⟫_ℝ := by linarith [hPDE x]
  have hr1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hr2 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  calc |Δ u x| ≤ |φ₀ (imageBlock hm i x) - c₀| + |⟪∇ V x, ∇ u x⟫_ℝ| := by
        rw [hΔ]; exact abs_add_le _ _
    _ ≤ (|φ₀ 0 - c₀| + ‖∇ V 0‖ * κ⁻¹) * 1 + (1 + L₂ * κ⁻¹) * ‖x‖ := by linarith
    _ ≤ (|φ₀ 0 - c₀| + ‖∇ V 0‖ * κ⁻¹) * (1 + ‖x‖ ^ 2) + (1 + L₂ * κ⁻¹) * (1 + ‖x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hr1 (by positivity))
          (mul_le_mul_of_nonneg_left hr2 (by positivity))
    _ = B₂ * (1 + ‖x‖ ^ 2) := by simp only [B₂]; ring

/-- Bounded-gradient uniqueness up to a constant for `C²` Stein–Poisson solutions under uniform
block-diagonal Hessian dominance. -/
theorem stein_poisson_unique_up_to_const_of_block_dominance {n m : ℕ} {hm : m ∣ n}
    {V u₁ u₂ : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hu_grad : ∃ B, ∀ x, ‖∇ u₁ x‖ ≤ B ∧ ‖∇ u₂ x‖ ≤ B)
    (heq : ∀ x, Δ u₁ x - ⟪∇ V x, ∇ u₁ x⟫_ℝ = Δ u₂ x - ⟪∇ V x, ∇ u₂ x⟫_ℝ) :
    ∀ x, u₁ x - u₂ x = u₁ 0 - u₂ 0 :=
  stein_poisson_unique_up_to_const ((hasUniformBlockHessianDominance_data hV).1.of_le (by norm_num))
    (quadratic_coercivity_of_blockDominance hV) hu₁ hu₂ hu_grad heq

/-- Stein's method duality bound (`\label{eq:Pf_ctr1}`): if `V` satisfies uniform block Hessian
dominance with margin `κ > 0`, and `V₀` with a.e. drift `g₀` is the dominated limit of `C²`
coercive potentials `V_seq`, then for every `1`-Lipschitz block observable `φ₀ : GridSpace m → ℝ`,
`|∫ φ₀(xᵢ) dν_{V₀} - ∫ φ₀(xᵢ) dν_V| ≤ κ⁻¹ * ⨆ j, ∫ ‖imageBlock hm j (∇ V x - g₀ x)‖ dν_{V₀}`. -/
theorem abs_integral_block_lipschitz_le_inv_mul_max_block_grad_diff {n m : ℕ} (hm : m ∣ n)
    (hn : 0 < n) {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {V₀ : GridSpace n → ℝ} {g₀ : GridSpace n → GridSpace n}
    {V_seq : ℕ → GridSpace n → ℝ} (hV₀_meas : Measurable V₀)
    (hV_seq : ∀ k, ContDiff ℝ 2 (V_seq k)) {c₀ C₀ L₀ : ℝ} (hc₀ : 0 < c₀) (hL₀ : 0 ≤ L₀)
    (hV_low : ∀ k x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V_seq k x) (hV₀_low : ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V₀ x)
    (hV_grad : ∀ k x, ‖∇ (V_seq k) x‖ ≤ L₀ * (1 + ‖x‖))
    (hV_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ V_seq k x) atTop (𝓝 (V₀ x)))
    (hg_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ ∇ (V_seq k) x) atTop (𝓝 (g₀ x)))
    (hdiff_int : ∀ j : Fin (n / m) × Fin (n / m),
      Integrable (fun x ↦ ‖imageBlock hm j (∇ V x - g₀ x)‖)
        (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V₀ x)))))
    (i : Fin (n / m) × Fin (n / m)) {φ₀ : GridSpace m → ℝ} (hφ₀ : LipschitzWith 1 φ₀) :
    let ν := normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    let ν₀ := normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V₀ x)))
    |∫ x, φ₀ (imageBlock hm i x) ∂ν₀ - ∫ x, φ₀ (imageBlock hm i x) ∂ν| ≤
      κ⁻¹ * ⨆ j : Fin (n / m) × Fin (n / m), ∫ x, ‖imageBlock hm j (∇ V x - g₀ x)‖ ∂ν₀ := by
  intro ν ν₀
  obtain ⟨hVcd, hκ, _, _, _, _, _, _⟩ := hasUniformBlockHessianDominance_data hV
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rcases zero_dvd_iff.mp hm with rfl; omega
    · exact hpos
  have hq_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hm) hm_pos
  have : Nonempty (Fin (n / m) × Fin (n / m)) := ⟨(⟨0, hq_pos⟩, ⟨0, hq_pos⟩)⟩
  let cV : ℝ := ∫ z, φ₀ (imageBlock hm i z) ∂ν
  obtain ⟨u, B, hu_cd, _, hPDE, hB_nn, hu_blk, hB_sum, hu_grad, hu_lap⟩ :=
    exists_stein_poisson_solution_of_block_dominance hm hn hV i hφ₀
  obtain ⟨hpos0, htop0⟩ := lintegral_exp_neg_pos_and_ne_top hV₀_meas hc₀ hV₀_low
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_normalizedDensityMeasure hpos0 htop0
  have hIBP := integral_laplacian_sub_inner_boltzmann_of_tendsto hV₀_meas hV_seq hc₀ hL₀ hV_low
    hV₀_low hV_grad hV_lim hg_lim hu_cd ⟨κ⁻¹, hu_grad⟩ hu_lap
  have hφ0_int : Integrable (fun x ↦ φ₀ (imageBlock hm i x)) ν₀ := by
    refine integrable_boltzmann_of_poly_growth hV₀_meas hc₀ hV₀_low
      (hφ₀.continuous.comp (imageBlock hm i).continuous).aestronglyMeasurable
      (B := |φ₀ 0| + 1) (k := 1) fun z ↦ ?_
    have hdist := hφ₀.dist_le_mul (imageBlock hm i z) 0
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right] at hdist
    have htri : |φ₀ (imageBlock hm i z)| ≤ |φ₀ 0| + ‖imageBlock hm i z‖ := by
      linarith [abs_sub_abs_le_abs_sub (φ₀ (imageBlock hm i z)) (φ₀ 0)]
    have hnorm := norm_imageBlock_le hm i z
    have hnn : 0 ≤ |φ₀ 0| := abs_nonneg _
    nlinarith [pow_one ‖z‖, norm_nonneg z]
  have hφ_int : Integrable (fun x ↦ φ₀ (imageBlock hm i x) - cV) ν₀ :=
    hφ0_int.sub (integrable_const _)
  have hν0_ac : ν₀ ≪ volume := by
    change normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V₀ x))) ≪ volume
    rw [normalizedDensityMeasure_def]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  have hg0_meas : AEStronglyMeasurable g₀ ν₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ ((hV_seq k).continuous_gradient (by norm_num)).aestronglyMeasurable)
      (hν0_ac.ae_le hg_lim)
  have hVgrad_cont : Continuous (∇ V) := hVcd.continuous_gradient (by norm_num)
  have hugrad_cont : Continuous (∇ u) := hu_cd.continuous_gradient (by norm_num)
  have h_gap_meas : AEStronglyMeasurable (fun x ↦ ⟪g₀ x - ∇ V x, ∇ u x⟫_ℝ) ν₀ :=
    ((hg0_meas.sub hVgrad_cont.aestronglyMeasurable).inner hugrad_cont.aestronglyMeasurable)
  have h_gap_bd : ∀ x, ‖⟪g₀ x - ∇ V x, ∇ u x⟫_ℝ‖ ≤
      ∑ j, B j * ‖imageBlock hm j (∇ V x - g₀ x)‖ := fun x ↦ by
    rw [Real.norm_eq_abs, inner_eq_sum_inner_imageBlock hm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    calc |⟪imageBlock hm j (g₀ x - ∇ V x), imageBlock hm j (∇ u x)⟫_ℝ|
        ≤ ‖imageBlock hm j (g₀ x - ∇ V x)‖ * ‖imageBlock hm j (∇ u x)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖imageBlock hm j (∇ V x - g₀ x)‖ * ‖imageBlock hm j (∇ u x)‖ := by
          rw [← neg_sub (∇ V x) (g₀ x), map_neg, norm_neg]
      _ ≤ ‖imageBlock hm j (∇ V x - g₀ x)‖ * B j :=
          mul_le_mul_of_nonneg_left (hu_blk x j) (norm_nonneg _)
      _ = B j * ‖imageBlock hm j (∇ V x - g₀ x)‖ := mul_comm _ _
  have h_maj_int : Integrable (fun x ↦ ∑ j, B j * ‖imageBlock hm j (∇ V x - g₀ x)‖) ν₀ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hdiff_int j).const_mul (B j)
  have h_gap_int : Integrable (fun x ↦ ⟪g₀ x - ∇ V x, ∇ u x⟫_ℝ) ν₀ :=
    h_maj_int.mono' h_gap_meas (Eventually.of_forall h_gap_bd)
  have h_pde_eq : (fun x ↦ φ₀ (imageBlock hm i x) - cV) =
      fun x ↦ (Δ u x - ⟪g₀ x, ∇ u x⟫_ℝ) + ⟪g₀ x - ∇ V x, ∇ u x⟫_ℝ := funext fun x ↦ by
    rw [← hPDE x, inner_sub_left]; ring
  have hL_int : Integrable (fun x ↦ Δ u x - ⟪g₀ x, ∇ u x⟫_ℝ) ν₀ := by
    have heq : (fun x ↦ Δ u x - ⟪g₀ x, ∇ u x⟫_ℝ) =
        fun x ↦ (φ₀ (imageBlock hm i x) - cV) - ⟪g₀ x - ∇ V x, ∇ u x⟫_ℝ := funext fun x ↦ by
      rw [← hPDE x, inner_sub_left]; ring
    rw [heq]; exact hφ_int.sub h_gap_int
  have h_lhs_eq : ∫ x, φ₀ (imageBlock hm i x) ∂ν₀ - ∫ x, φ₀ (imageBlock hm i x) ∂ν =
      ∫ x, ⟪g₀ x - ∇ V x, ∇ u x⟫_ℝ ∂ν₀ := by
    change ∫ x, φ₀ (imageBlock hm i x) ∂ν₀ - cV = _
    have hcV_eq : cV = ∫ _x, cV ∂ν₀ := by simp
    conv_lhs => rhs; rw [hcV_eq]
    rw [← integral_sub hφ0_int (integrable_const cV (μ := ν₀)), h_pde_eq,
      integral_add hL_int h_gap_int, hIBP, zero_add]
  rw [h_lhs_eq]
  have h_sum_int_eq : ∫ x, (∑ j, B j * ‖imageBlock hm j (∇ V x - g₀ x)‖) ∂ν₀ =
      ∑ j, B j * ∫ x, ‖imageBlock hm j (∇ V x - g₀ x)‖ ∂ν₀ := by
    rw [integral_finsetSum _ fun j _ ↦ (hdiff_int j).const_mul (B j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  let S : ℝ := ⨆ j : Fin (n / m) × Fin (n / m), ∫ x, ‖imageBlock hm j (∇ V x - g₀ x)‖ ∂ν₀
  have hS_le : ∀ j, ∫ x, ‖imageBlock hm j (∇ V x - g₀ x)‖ ∂ν₀ ≤ S := fun j ↦
    le_ciSup (Finite.bddAbove_range
      (fun j ↦ ∫ x, ‖imageBlock hm j (∇ V x - g₀ x)‖ ∂ν₀)) j
  have hS_nn : 0 ≤ S :=
    (integral_nonneg fun _ ↦ norm_nonneg _).trans (hS_le (Classical.arbitrary _))
  calc |∫ x, ⟪g₀ x - ∇ V x, ∇ u x⟫_ℝ ∂ν₀|
      ≤ ∫ x, ‖⟪g₀ x - ∇ V x, ∇ u x⟫_ℝ‖ ∂ν₀ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, (∑ j, B j * ‖imageBlock hm j (∇ V x - g₀ x)‖) ∂ν₀ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) h_maj_int
          (Eventually.of_forall h_gap_bd)
    _ = ∑ j, B j * ∫ x, ‖imageBlock hm j (∇ V x - g₀ x)‖ ∂ν₀ := h_sum_int_eq
    _ ≤ ∑ j, B j * S := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hS_le j) (hB_nn j)
    _ = (∑ j, B j) * S := by rw [Finset.sum_mul]
    _ ≤ κ⁻¹ * S := mul_le_mul_of_nonneg_right hB_sum hS_nn

end BlockDominantSteinPoisson

end Papers.arxiv_2409_09810
