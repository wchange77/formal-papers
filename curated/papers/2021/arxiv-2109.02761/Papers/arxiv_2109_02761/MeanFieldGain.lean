module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.MeanFieldKernel

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mean-Field Diffusion Map Gain Estimates under Strong Log-Concavity

This module formalizes the gradient contraction of the diffusion map operator `T_ε`, the Neumann
series fixed-point solution of the continuous mean-field Poisson equation, and uniform spatial
bounds on the mean-field gain and the Frobenius norm of its spatial Fréchet derivative on
`EuclideanSpace ℝ (Fin d)`.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d : ℕ}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Part 1: Gradient Contraction of `T_ε` and Neumann Series Fixed Point -/

private lemma slc_pos {V : E d → ℝ} {c_v : ℝ} (hV : IsStronglyLogConcavePotential V c_v) :
    0 < c_v :=
  ((isStronglyLogConcavePotential_iff V c_v).mp hV).2.1

private lemma two_mul_eps_cgConst_gt_one {ε c_v : ℝ} (hε : 0 < ε) (hcv : 1 / (4 * ε) < c_v) :
    1 < 2 * ε * cgConst ε c_v := by
  rw [cgConst_apply]
  have h1 : 2 * ε * (1 / (4 * ε) + c_v) = 1 / 2 + 2 * ε * c_v := by field_simp [hε.ne']; ring
  have h2 := mul_lt_mul_of_pos_left hcv (by positivity : 0 < 2 * ε)
  have h3 : 2 * ε * (1 / (4 * ε)) = 1 / 2 := by field_simp [hε.ne']; ring
  linarith
private lemma abs_covariance_inner_le_of_lip {κ L : ℝ} {W f : E d → ℝ} (hκ : 0 < κ)
    (hW : StrongConvexOn Set.univ κ W) (hf : ContDiff ℝ 1 f) (hL : ∀ z, ‖fderiv ℝ f z‖ ≤ L)
    (v : E d) :
    |ProbabilityTheory.covariance f (fun z ↦ ⟪z, v⟫) (logConcaveMeasure W)| ≤ (L / κ) * ‖v‖ := by
  set μ := logConcaveMeasure W; have _ := hW.isProbabilityMeasure_logConcaveMeasure hκ
  have hL_nn : 0 ≤ L := (norm_nonneg (fderiv ℝ f 0)).trans (hL 0)
  have hdf_lp : MemLp (fun z ↦ ‖fderiv ℝ f z‖) 2 μ :=
    (memLp_const L).mono' (hf.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hL z)
  have hd_lin : ∀ z, fderiv ℝ (fun u ↦ ⟪u, v⟫) z = innerSL ℝ v := fun z ↦ by
    simpa only [sub_zero] using (hasFDerivAt_int_inner_sub z 0 v).fderiv
  have hdv_lp : MemLp (fun z ↦ ‖fderiv ℝ (fun u ↦ ⟪u, v⟫) z‖) 2 μ := by
    rw [show (fun z ↦ ‖fderiv ℝ (fun u ↦ ⟪u, v⟫) z‖) = fun _ ↦ ‖v‖ from
      funext fun z ↦ by rw [hd_lin z, innerSL_apply_norm]]; exact memLp_const ‖v‖
  have hbl := hW.abs_covariance_le_logConcaveMeasure hκ hf
    (show ContDiff ℝ 1 (fun z : E d ↦ ⟪z, v⟫) from contDiff_id.inner ℝ contDiff_const)
    (memLp_two_of_norm_fderiv_le hκ hW (hf.differentiable one_ne_zero) hL)
    (memLp_two_inner_logConcaveMeasure hκ hW v) hdf_lp hdv_lp
  have hint_df : Real.sqrt (∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂μ) ≤ L := by
    rw [← Real.sqrt_sq hL_nn]
    exact Real.sqrt_le_sqrt ((integral_mono hdf_lp.integrable_sq (integrable_const _) fun z ↦
      pow_le_pow_left₀ (norm_nonneg _) (hL z) 2).trans_eq (by simp))
  rw [show Real.sqrt (∫ z, ‖fderiv ℝ (fun u ↦ ⟪u, v⟫) z‖ ^ 2 ∂μ) = ‖v‖ from by
    rw [show (fun z ↦ ‖fderiv ℝ (fun u ↦ ⟪u, v⟫) z‖ ^ 2) = fun _ ↦ ‖v‖ ^ 2 from
      funext fun z ↦ by rw [hd_lin z, innerSL_apply_norm],
      integral_const, probReal_univ, one_smul, Real.sqrt_sq (norm_nonneg v)]] at hbl
  exact (hbl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hint_df (by positivity)) (norm_nonneg v))).trans_eq (by ring)

private lemma hasFDerivAt_div_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → ℝ} {f' g' : F →L[ℝ] ℝ} {x : F}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (((hasDerivAt_inv hgx).hasFDerivAt).comp x hg).congr_fderiv (by ext v; simp [mul_comm])
  rw [show (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ from funext fun y ↦ div_eq_mul_inv _ _]
  exact (hf.mul hinv).congr_fderiv (by
    ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]; ring)
private lemma weighted_nuEps_contDiff_one {ε c_v : ℝ} {V g : E d → ℝ} {C : ℝ} {m : ℕ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (hg_cont : Continuous g)
    (hg_le : ∀ z, |g z| ≤ C * (1 + ‖z‖ ^ m)) (hC : 0 ≤ C) :
    ContDiff ℝ 1 (fun x ↦ ∫ z, gaussKernel ε x z * (nuEps ε (logConcaveDensity V) z * g z)) ∧
      ∀ x v, fderiv ℝ (fun u ↦ ∫ z, gaussKernel ε u z *
          (nuEps ε (logConcaveDensity V) z * g z)) x v =
        -(1 / (2 * ε)) * gaussConv ε (nuEps ε (logConcaveDensity V)) x *
          ∫ z, g z * ⟪x - z, v⟫ ∂(logConcaveMeasure (transPotential ε V x)) := by
  set ν := nuEps ε (logConcaveDensity V)
  obtain ⟨hν_pos, hν_cont, hS_pos⟩ := nuEps_pos_and_cont hε hV
  set φ : E d → ℝ := fun z ↦ C * (ν z + ‖z‖ ^ m * ν z)
  have h0 : Integrable ν volume := by
    simpa only [pow_zero, one_mul] using integrable_pow_norm_mul_nuEps hε hV 0
  obtain ⟨hd, happly, hcont'⟩ := hasFDerivAt_weighted_gaussConv_and_cont (φ := φ) hε
    (show Continuous (fun z ↦ ν z * g z) from hν_cont.mul hg_cont)
    (fun z ↦ by positivity [hν_pos z])
    (fun z ↦ by
      rw [abs_mul, abs_of_pos (hν_pos z)]
      exact (mul_le_mul_of_nonneg_left (hg_le z) (hν_pos z).le).trans_eq (by dsimp only [φ]; ring))
    ((h0.add (integrable_pow_norm_mul_nuEps hε hV m)).const_mul C)
    ((((integrable_pow_norm_mul_nuEps hε hV 1).add
      (integrable_pow_norm_mul_nuEps hε hV (m + 1))).const_mul C).congr
      (.of_forall fun z ↦ by dsimp only [Pi.add_apply, φ]; rw [pow_one, pow_succ']; ring))
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    hcont'.congr fun x ↦ ((hd x).fderiv).symm⟩, fun x v ↦ ?_⟩
  rw [happly x v, integral_logConcaveMeasure_eq (cgConst_pos hε (slc_pos hV))
    (lemma_logconc_strongConvexOn hε hV x), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [smul_eq_mul, ← transDensity_eq_logConcaveDensity hε hV x z, transDensity_apply]
    dsimp only [ν]; have hne := (hS_pos x).ne'; field_simp [hne])
private lemma diffMapOp_poly_contDiff_one {ε c_v C : ℝ} {m : ℕ} {V g : E d → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) (hg_cont : Continuous g)
    (hg_le : ∀ z, |g z| ≤ C * (1 + ‖z‖ ^ m)) (hC : 0 ≤ C) :
    ContDiff ℝ 1 (diffMapOp ε (logConcaveDensity V) g) ∧
      ∀ x v : E d, fderiv ℝ (diffMapOp ε (logConcaveDensity V) g) x v = (1 / (2 * ε)) *
        ((∫ z, g z * ⟪z, v⟫ ∂(logConcaveMeasure (transPotential ε V x))) -
          (∫ z, g z ∂(logConcaveMeasure (transPotential ε V x))) *
            ∫ z, ⟪z, v⟫ ∂(logConcaveMeasure (transPotential ε V x))) := by
  set ρ := logConcaveDensity V; set ν := nuEps ε ρ
  obtain ⟨_, _, hS_pos⟩ := nuEps_pos_and_cont hε hV
  obtain ⟨hc_num, hd_num⟩ := weighted_nuEps_contDiff_one hε hV hg_cont hg_le hC
  obtain ⟨hc_den, hd_den⟩ := weighted_nuEps_contDiff_one (g := fun _ ↦ 1) (C := 1) (m := 0)
    hε hV continuous_const (fun _ ↦ by simp) zero_le_one
  rw [show (fun x ↦ ∫ z, gaussKernel ε x z * (ν z * 1)) = gaussConv ε ν from by
    ext x; rw [gaussConv_apply]; simp only [mul_one]] at hc_den hd_den
  have hquot_eq : diffMapOp ε ρ g =
      fun x ↦ (∫ z, gaussKernel ε x z * (ν z * g z)) / gaussConv ε ν x := by
    ext x; rw [diffMapOp_apply, ← integral_div]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only [ν]; rw [transDensity_apply]; ring)
  refine ⟨by rw [hquot_eq]; exact hc_num.div hc_den fun x ↦ (hS_pos x).ne', fun x v ↦ ?_⟩
  set μ_x := logConcaveMeasure (transPotential ε V x); have hcg := cgConst_pos hε (slc_pos hV)
  have hsc_x := lemma_logconc_strongConvexOn hε hV x
  have _ := hsc_x.isProbabilityMeasure_logConcaveMeasure hcg
  have hnum_val : ∫ z, gaussKernel ε x z * (ν z * g z) = gaussConv ε ν x * ∫ z, g z ∂μ_x := by
    have h1 := diffMapOp_eq_integral_transPotential (f := g) hε hV x
    have h2 := congrFun hquot_eq x
    dsimp only [ρ, μ_x] at h1 h2 ⊢; rw [h2, div_eq_iff (hS_pos x).ne'] at h1; linarith
  rw [hquot_eq, (hasFDerivAt_div_real ((hc_num.differentiable one_ne_zero x).hasFDerivAt)
    ((hc_den.differentiable one_ne_zero x).hasFDerivAt) (hS_pos x).ne').fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  rw [hd_num x v, hd_den x v, hnum_val]; simp only [one_mul]
  have hg_int := integrable_of_poly_bound hcg hsc_x hg_cont hg_le
  have hgz_int : Integrable (fun z ↦ g z * ⟪x - z, v⟫) μ_x :=
    ((((integrable_const (1 : ℝ)).add (integrable_pow_norm_logConcaveMeasure hcg hsc_x m)).const_mul
      (C * ‖v‖ * ‖x‖)).add (((integrable_pow_norm_logConcaveMeasure hcg hsc_x 1).add
        (integrable_pow_norm_logConcaveMeasure hcg hsc_x (m + 1))).const_mul (C * ‖v‖))).mono'
      (hg_cont.mul ((continuous_const.sub continuous_id).inner
        continuous_const)).aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
        exact (mul_le_mul (hg_le z) ((abs_real_inner_le_norm (x - z) v).trans
          (mul_le_mul_of_nonneg_right (norm_sub_le x z) (norm_nonneg v)))
          (abs_nonneg _) (by positivity)).trans_eq (by rw [pow_one, pow_succ]; ring))
  have hxz_int : Integrable (fun z ↦ ⟪x - z, v⟫) μ_x := by
    rw [show (fun z ↦ ⟪x - z, v⟫) = fun z ↦ ⟪x, v⟫ - ⟪z, v⟫ from
      funext fun z ↦ inner_sub_left x z v]
    exact (integrable_const _).sub
      ((memLp_two_inner_logConcaveMeasure hcg hsc_x v).integrable one_le_two)
  rw [show ∫ z, g z * ⟪z, v⟫ ∂μ_x = (∫ z, g z ∂μ_x) * ⟪x, v⟫ - ∫ z, g z * ⟪x - z, v⟫ ∂μ_x from by
      rw [show (fun z ↦ g z * ⟪z, v⟫) = fun z ↦ g z * ⟪x, v⟫ - g z * ⟪x - z, v⟫ from
        funext fun z ↦ by rw [inner_sub_left]; ring,
        integral_sub (hg_int.mul_const _) hgz_int, integral_mul_const],
    show ∫ z, ⟪z, v⟫ ∂μ_x = ⟪x, v⟫ - ∫ z, ⟪x - z, v⟫ ∂μ_x from by
      rw [show (fun z ↦ ⟪z, v⟫) = fun z ↦ ⟪x, v⟫ - ⟪x - z, v⟫ from
        funext fun z ↦ by rw [inner_sub_left]; ring,
        integral_sub (integrable_const _) hxz_int]; simp]
  dsimp only [ν, ρ, μ_x]; set Sx := gaussConv ε (nuEps ε (logConcaveDensity V)) x
  have hS_ne : Sx ≠ 0 := (hS_pos x).ne'
  change Sx⁻¹ * _ - Sx * _ / Sx ^ 2 * _ = _; field_simp [hS_ne]; ring

/-- For any globally Lipschitz `C¹` function `f`, `diffMapOp ε (logConcaveDensity V) f` is `C¹`
and its Fréchet derivative in direction `v` equals `(1 / (2ε)) Cov_{p_ε(x, ·)}(f, ⟪·, v⟫)`. -/
theorem contDiff_one_and_fderiv_diffMapOp {ε c_v : ℝ} {V f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L_f : ℝ} (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v)
    (hf : ContDiff ℝ 1 f) (hLf : ∀ z, ‖fderiv ℝ f z‖ ≤ L_f) :
    ContDiff ℝ 1 (diffMapOp ε (logConcaveDensity V) f) ∧
      ∀ x v : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (diffMapOp ε (logConcaveDensity V) f) x v =
          (1 / (2 * ε)) * ProbabilityTheory.covariance f (fun z ↦ ⟪z, v⟫)
            (logConcaveMeasure (transPotential ε V x)) := by
  have hL_nn : 0 ≤ L_f := (norm_nonneg (fderiv ℝ f 0)).trans (hLf 0)
  obtain ⟨hc1, hderiv⟩ := diffMapOp_poly_contDiff_one (C := max |f 0| L_f) (m := 1) hε hV
    hf.continuous (fun z ↦ (growth_of_norm_fderiv_le (hf.differentiable one_ne_zero) hLf z).trans
      (by rw [pow_one]; nlinarith [le_max_left |f 0| L_f, le_max_right |f 0| L_f, norm_nonneg z]))
    (le_max_of_le_right hL_nn)
  refine ⟨hc1, fun x v ↦ ?_⟩
  have hcg := cgConst_pos hε (slc_pos hV); have hsc_x := lemma_logconc_strongConvexOn hε hV x
  have _ := hsc_x.isProbabilityMeasure_logConcaveMeasure hcg
  rw [hderiv x v, ProbabilityTheory.covariance_eq_sub
    (memLp_two_of_norm_fderiv_le hcg hsc_x (hf.differentiable one_ne_zero) hLf)
    (memLp_two_inner_logConcaveMeasure hcg hsc_x v)]
  simp only [Pi.mul_apply]

/-- Gradient contraction bound (`eq:gradTbound`) for the diffusion map operator `T_ε`. -/
theorem norm_fderiv_diffMapOp_le {ε c_v L_f : ℝ} {V f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v)
    (hf : ContDiff ℝ 1 f) (hLf : ∀ z, ‖fderiv ℝ f z‖ ≤ L_f) (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (diffMapOp ε (logConcaveDensity V) f) y‖ ≤ L_f / (2 * ε * cgConst ε c_v) := by
  have hL_nn : 0 ≤ L_f := (norm_nonneg (fderiv ℝ f 0)).trans (hLf 0)
  have hcg := cgConst_pos hε (slc_pos hV)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [(contDiff_one_and_fderiv_diffMapOp hε hV hf hLf).2 y v, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (2 * ε))]
  exact (mul_le_mul_of_nonneg_left (abs_covariance_inner_le_of_lip hcg
    (lemma_logconc_strongConvexOn hε hV y) hf hLf v) (by positivity)).trans_eq
      (by field_simp [hε.ne', hcg.ne'])

/-- `n`-fold iterate `T_ε^n` of the diffusion map operator `diffMapOp ε ρ`. -/
def diffMapIter (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ := (diffMapOp ε ρ)^[n] f

theorem diffMapIter_def (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    diffMapIter ε ρ n = (diffMapOp ε ρ)^[n] := by rfl
@[simp] theorem diffMapIter_apply (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diffMapIter ε ρ n f x = ((diffMapOp ε ρ)^[n] f) x := by rfl

/-- Neumann series solution `φ_ε^∞(y) = ε ∑_{n=0}^∞ T_ε^n (h - ∫ h π_ε)(y)` to the mean-field
Poisson fixed-point equation. -/
def neumannPhi (ε : ℝ) (ρ h : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ε * ∑' n : ℕ, diffMapIter ε ρ n (fun z ↦ h z - ∫ w, h w * piEps ε ρ w) y

theorem neumannPhi_def (ε : ℝ) (ρ h : EuclideanSpace ℝ (Fin d) → ℝ) :
    neumannPhi ε ρ h = fun y ↦
      ε * ∑' n : ℕ, diffMapIter ε ρ n (fun z ↦ h z - ∫ w, h w * piEps ε ρ w) y := by rfl
@[simp] theorem neumannPhi_apply (ε : ℝ) (ρ h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    neumannPhi ε ρ h y =
      ε * ∑' n : ℕ, diffMapIter ε ρ n (fun z ↦ h z - ∫ w, h w * piEps ε ρ w) y := by rfl

private lemma diffMapIter_properties {ε c_v L_h : ℝ} {V h : E d → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) (hh : ContDiff ℝ 1 h)
    (hLh : ∀ z, ‖fderiv ℝ h z‖ ≤ L_h) (hL_nn : 0 ≤ L_h) (n : ℕ) :
    let ρ := logConcaveDensity V; let h₀ : E d → ℝ := fun z ↦ h z - ∫ w, h w * piEps ε ρ w
    let γ : ℝ := (2 * ε * cgConst ε c_v)⁻¹
    ContDiff ℝ 1 (diffMapIter ε ρ n h₀) ∧ (∀ y, ‖fderiv ℝ (diffMapIter ε ρ n h₀) y‖ ≤ γ ^ n * L_h) ∧
      (∫ y, diffMapIter ε ρ n h₀ y * piEps ε ρ y = 0) ∧
      ∀ y, |diffMapIter ε ρ n h₀ y| ≤ γ ^ n * L_h * (‖y‖ + ∫ z, ‖z‖ * piEps ε ρ z) := by
  set ρ := logConcaveDensity V; set h₀ : E d → ℝ := fun z ↦ h z - ∫ w, h w * piEps ε ρ w
  set γ : ℝ := (2 * ε * cgConst ε c_v)⁻¹
  have hcg := cgConst_pos hε (slc_pos hV); have hγ_nn : 0 ≤ γ := inv_nonneg.mpr (by positivity)
  obtain ⟨hpi_pos, hpi_int, hpi_one, hpi_int1, hpi_inv⟩ := piEps_isProbability_and_invariant hε hV
  have hh_int := (hpi_inv (hh.differentiable one_ne_zero) hLh).1
  have hcore : ContDiff ℝ 1 (diffMapIter ε ρ n h₀) ∧
      (∀ y, ‖fderiv ℝ (diffMapIter ε ρ n h₀) y‖ ≤ γ ^ n * L_h) ∧
      (∫ y, diffMapIter ε ρ n h₀ y * piEps ε ρ y = 0) := by
    induction n with
    | zero =>
      rw [show diffMapIter ε ρ 0 h₀ = h₀ from funext fun y ↦ by simp [diffMapIter_apply]]
      refine ⟨hh.sub contDiff_const, fun y ↦ ?_, ?_⟩
      · have hd : fderiv ℝ h₀ y = fderiv ℝ h y :=
          (((hh.differentiable one_ne_zero y).hasFDerivAt).sub
            (hasFDerivAt_const _ y)).fderiv.trans (sub_zero _)
        rw [pow_zero, one_mul, hd]; exact hLh y
      · rw [show (fun y ↦ h₀ y * piEps ε ρ y) =
          fun y ↦ h y * piEps ε ρ y - (∫ w, h w * piEps ε ρ w) * piEps ε ρ y from
            funext fun y ↦ by dsimp only [h₀]; ring,
          integral_sub hh_int (hpi_int.const_mul _), integral_const_mul, hpi_one, mul_one, sub_self]
    | succ m ih =>
      obtain ⟨hcm, hbdm, hmeanm⟩ := ih
      rw [show diffMapIter ε ρ (m + 1) h₀ = diffMapOp ε ρ (diffMapIter ε ρ m h₀) from
        funext fun y ↦ by simp [diffMapIter_apply, Function.iterate_succ_apply']]
      exact ⟨(contDiff_one_and_fderiv_diffMapOp hε hV hcm hbdm).1,
        fun y ↦ (norm_fderiv_diffMapOp_le hε hV hcm hbdm y).trans_eq
          (by dsimp only [γ]; rw [pow_succ]; ring),
        by rw [(hpi_inv (hcm.differentiable one_ne_zero) hbdm).2, hmeanm]⟩
  refine ⟨hcore.1, hcore.2.1, hcore.2.2, fun y ↦ ?_⟩
  set fn := diffMapIter ε ρ n h₀
  rw [show fn y = ∫ z, (fn y - fn z) * piEps ε ρ z from by
    rw [show (fun z ↦ (fn y - fn z) * piEps ε ρ z) =
        fun z ↦ fn y * piEps ε ρ z - fn z * piEps ε ρ z from funext fun z ↦ by ring,
      integral_sub (hpi_int.const_mul _) (hpi_inv (hcore.1.differentiable one_ne_zero) hcore.2.1).1,
      integral_const_mul, hpi_one, mul_one, hcore.2.2, sub_zero]]
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ ↦
      abs_nonneg _) (((hpi_int.const_mul ‖y‖).add hpi_int1).const_mul (γ ^ n * L_h))
      (.of_forall fun z ↦ by
        dsimp only [Pi.add_apply]; rw [abs_mul, abs_of_pos (hpi_pos z)]
        have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ ↦ (hcore.1.differentiable one_ne_zero) w) (fun w _ ↦ hcore.2.1 w)
          (mem_univ z) (mem_univ y)
        rw [Real.norm_eq_abs] at hmvt
        exact (mul_le_mul_of_nonneg_right (hmvt.trans (mul_le_mul_of_nonneg_left (norm_sub_le y z)
          (mul_nonneg (pow_nonneg hγ_nn n) hL_nn))) (hpi_pos z).le).trans_eq (by ring)))).trans_eq
    (by
      rw [integral_const_mul,
        show (fun z ↦ ((fun x ↦ ‖y‖ * piEps ε ρ x) + fun x ↦ ‖x‖ * piEps ε ρ x) z) =
          fun z ↦ ‖y‖ * piEps ε ρ z + ‖z‖ * piEps ε ρ z from rfl,
        integral_add (hpi_int.const_mul ‖y‖) hpi_int1, integral_const_mul, hpi_one, mul_one])

/-- Under `1 / (4ε) < c_v` (so `2 ε c_g > 1`), the Neumann series `neumannPhi` is `C¹`, solves the
mean-field fixed-point equation `IsMeanFieldFixedPoint`, and satisfies the gradient bound
`‖fderiv (neumannPhi ε ρ h) y‖ ≤ (2 ε² c_g / (2 ε c_g - 1)) L_h`. -/
theorem neumannPhi_contDiff_and_fixedPoint {ε c_v L_h : ℝ} {V h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (hcv : 1 / (4 * ε) < c_v)
    (hh : ContDiff ℝ 1 h) (hLh : ∀ z, ‖fderiv ℝ h z‖ ≤ L_h) :
    ContDiff ℝ 1 (neumannPhi ε (logConcaveDensity V) h) ∧
      IsMeanFieldFixedPoint ε (logConcaveDensity V) h (neumannPhi ε (logConcaveDensity V) h) ∧
      ∀ y : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (neumannPhi ε (logConcaveDensity V) h) y‖ ≤
          (2 * ε ^ 2 * cgConst ε c_v / (2 * ε * cgConst ε c_v - 1)) * L_h := by
  set ρ := logConcaveDensity V; set c_g := cgConst ε c_v; set γ : ℝ := (2 * ε * c_g)⁻¹
  have hL_nn : 0 ≤ L_h := (norm_nonneg (fderiv ℝ h 0)).trans (hLh 0)
  have hcg_pos : 0 < c_g := cgConst_pos hε (slc_pos hV)
  have h2εcg_gt_one : 1 < 2 * ε * c_g := two_mul_eps_cgConst_gt_one hε hcv
  have hγ_nn : 0 ≤ γ := inv_nonneg.mpr (by positivity)
  have hγ_lt_one : γ < 1 := inv_lt_one_of_one_lt₀ h2εcg_gt_one
  have hγ_sum : Summable (fun n : ℕ ↦ γ ^ n) := summable_geometric_of_lt_one hγ_nn hγ_lt_one
  set h₀ : E d → ℝ := fun z ↦ h z - ∫ w, h w * piEps ε ρ w
  set fn : ℕ → E d → ℝ := fun n ↦ diffMapIter ε ρ n h₀
  have hprops := fun n ↦ diffMapIter_properties hε hV hh hLh hL_nn n
  set M₁ : ℝ := ∫ z, ‖z‖ * piEps ε ρ z
  have hfn_sum : ∀ y, Summable (fun n ↦ fn n y) := fun y ↦
    Summable.of_norm_bounded ((hγ_sum.mul_right L_h).mul_right (‖y‖ + M₁)) fun n ↦ by
      rw [Real.norm_eq_abs]; exact (hprops n).2.2.2 y
  have hu_sum : Summable (fun n ↦ γ ^ n * L_h) := hγ_sum.mul_right L_h
  set S : E d → ℝ := fun y ↦ ∑' n : ℕ, fn n y
  have hS_diff : Differentiable ℝ S := fun y ↦
    (hasFDerivAt_tsum hu_sum (fun n z ↦ ((hprops n).1.differentiable one_ne_zero z).hasFDerivAt)
      (fun n z ↦ (hprops n).2.1 z) (hfn_sum 0) y).differentiableAt
  have hS_fderiv : ∀ y, fderiv ℝ S y = ∑' n : ℕ, fderiv ℝ (fn n) y :=
    fderiv_tsum_apply hu_sum (fun n ↦ (hprops n).1.differentiable one_ne_zero)
      (fun n z ↦ (hprops n).2.1 z) (hfn_sum 0)
  have hS_c1 : ContDiff ℝ 1 S := contDiff_one_iff_fderiv.mpr ⟨hS_diff, by
    rw [show fderiv ℝ S = fun y ↦ ∑' n : ℕ, fderiv ℝ (fn n) y from funext hS_fderiv]
    exact continuous_tsum (fun n ↦ (hprops n).1.continuous_fderiv one_ne_zero) hu_sum
      fun n z ↦ (hprops n).2.1 z⟩
  have hphi_eq : neumannPhi ε ρ h = fun y ↦ ε * S y := funext fun y ↦ neumannPhi_apply ε ρ h y
  refine ⟨by rw [hphi_eq]; exact contDiff_const.mul hS_c1,
    isMeanFieldFixedPoint_iff ε ρ h (neumannPhi ε ρ h) |>.mpr fun x ↦ ?_, fun y ↦ ?_⟩
  · set μ_x := logConcaveMeasure (transPotential ε V x)
    have hsc_x := lemma_logconc_strongConvexOn hε hV x
    have _ := hsc_x.isProbabilityMeasure_logConcaveMeasure hcg_pos
    have hfn_int_μ : ∀ n, Integrable (fn n) μ_x := fun n ↦
      (memLp_two_of_norm_fderiv_le hcg_pos hsc_x ((hprops n).1.differentiable one_ne_zero)
        (hprops n).2.1).integrable one_le_two
    have hnorm_int_sum : Summable (fun n ↦ ∫ z, ‖fn n z‖ ∂μ_x) := by
      have hz_int : Integrable (fun z ↦ ‖z‖ + M₁) μ_x :=
        ((hsc_x.memLp_id_two_logConcaveMeasure hcg_pos).norm.integrable one_le_two).add
          (integrable_const M₁)
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (hu_sum.mul_right (∫ z, (‖z‖ + M₁) ∂μ_x))
      rw [← integral_const_mul]
      exact integral_mono (hfn_int_μ n).norm (hz_int.const_mul _) fun z ↦ by
        dsimp only; rw [Real.norm_eq_abs]; exact (hprops n).2.2.2 z
    have hT_phi : diffMapOp ε ρ (neumannPhi ε ρ h) x = ε * ∑' n : ℕ, diffMapOp ε ρ (fn n) x := by
      rw [diffMapOp_eq_integral_transPotential hε hV x, hphi_eq]; dsimp only [ρ, μ_x]
      rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hfn_int_μ hnorm_int_sum,
        tsum_congr fun n ↦ (diffMapOp_eq_integral_transPotential hε hV x).symm]
    have hshift : S x = h₀ x + ∑' n : ℕ, diffMapOp ε ρ (fn n) x := by
      have hsucc : ∀ n, fn (n + 1) x = diffMapOp ε ρ (fn n) x := fun n ↦ by
        simp only [fn, diffMapIter_apply, Function.iterate_succ_apply']; rfl
      dsimp only [S]
      rw [(hfn_sum x).tsum_eq_zero_add,
        show fn 0 x = h₀ x by simp only [fn, diffMapIter_apply]; rfl, tsum_congr hsucc]
    rw [congrFun hphi_eq x, hshift, hT_phi]; dsimp only [h₀]; ring
  · rw [show fderiv ℝ (neumannPhi ε ρ h) y = ε • fderiv ℝ S y from by
        rw [hphi_eq]; exact fderiv_const_mul (hS_diff y) ε,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε, hS_fderiv y]
    have hnorm_sum : Summable (fun n ↦ ‖fderiv ℝ (fn n) y‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (hprops n).2.1 y) hu_sum
    have hle1 : ‖∑' n : ℕ, fderiv ℝ (fn n) y‖ ≤ (1 - γ)⁻¹ * L_h :=
      ((norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun n ↦ (hprops n).2.1 y)
        hu_sum)).trans_eq (by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ_nn hγ_lt_one])
    refine (mul_le_mul_of_nonneg_left hle1 hε.le).trans_eq ?_
    dsimp only [γ]
    have h1 : 2 * ε * c_g ≠ 0 := by positivity
    have h2 : 2 * ε * c_g - 1 ≠ 0 := by linarith
    have h3 : 1 - (2 * ε * c_g)⁻¹ ≠ 0 := fun heq ↦ h2 (by
      have := congrArg (· * (2 * ε * c_g)) heq
      simp only [sub_mul, one_mul, inv_mul_cancel₀ h1, zero_mul] at this; linarith)
    field_simp [h1, h2, h3]

/-- Gradient bound (`eq:lipconstg`) on the auxiliary potential `R_ε = φ_ε^∞ + ε h`. -/
theorem norm_fderiv_meanFieldR_le {ε c_v L_h : ℝ} {V h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (hcv : 1 / (4 * ε) < c_v)
    (hh : ContDiff ℝ 1 h) (hLh : ∀ z, ‖fderiv ℝ h z‖ ≤ L_h) (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (meanFieldR ε h (neumannPhi ε (logConcaveDensity V) h)) y‖ ≤
      ε * L_h * ((4 * ε * cgConst ε c_v - 1) / (2 * ε * cgConst ε c_v - 1)) := by
  set ρ := logConcaveDensity V; set c_g := cgConst ε c_v
  obtain ⟨hphi_c1, _, hphi_lip⟩ := neumannPhi_contDiff_and_fixedPoint hε hV hcv hh hLh
  have h2εcg : 0 < 2 * ε * c_g - 1 := sub_pos.mpr (two_mul_eps_cgConst_gt_one hε hcv)
  rw [show fderiv ℝ (meanFieldR ε h (neumannPhi ε ρ h)) y =
      fderiv ℝ (neumannPhi ε ρ h) y + ε • fderiv ℝ h y from by
    rw [meanFieldR_def]; exact (((hphi_c1.differentiable one_ne_zero y).hasFDerivAt).add
      (((hh.differentiable one_ne_zero y).hasFDerivAt).const_mul ε)).fderiv]
  have hstep : ‖ε • fderiv ℝ h y‖ ≤ ε * L_h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hLh y) hε.le
  exact ((norm_add_le _ _).trans (add_le_add (hphi_lip y) hstep)).trans_eq
    (by have hne : 2 * ε * cgConst ε c_v - 1 ≠ 0 := h2εcg.ne'; field_simp [hne]; ring)

/-! ### Part 2: Uniform Bounds on `meanFieldGain` and Its Spatial Fréchet Derivative -/

private lemma contDiff_one_meanFieldR {ε c_v L_h : ℝ} {V h : E d → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) (hcv : 1 / (4 * ε) < c_v) (hh : ContDiff ℝ 1 h)
    (hLh : ∀ z, ‖fderiv ℝ h z‖ ≤ L_h) :
    ContDiff ℝ 1 (meanFieldR ε h (neumannPhi ε (logConcaveDensity V) h)) := by
  rw [meanFieldR_def]
  exact (neumannPhi_contDiff_and_fixedPoint hε hV hcv hh hLh).1.add (contDiff_const.mul hh)
private lemma inner_meanFieldGain_eq_covariance {ε c_v L_R : ℝ} {V h φ : E d → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) (hR_diff : Differentiable ℝ (meanFieldR ε h φ))
    (hR_lip : ∀ z, ‖fderiv ℝ (meanFieldR ε h φ) z‖ ≤ L_R) (x v : E d) :
    ⟪meanFieldGain ε (logConcaveDensity V) h φ x, v⟫ =
      (1 / (2 * ε)) * ProbabilityTheory.covariance (meanFieldR ε h φ) (fun y ↦ ⟪y, v⟫)
        (logConcaveMeasure (transPotential ε V x)) := by
  set ρ := logConcaveDensity V; set R := meanFieldR ε h φ
  have hcg := cgConst_pos hε (slc_pos hV); have hsc_x := lemma_logconc_strongConvexOn hε hV x
  have _ := hsc_x.isProbabilityMeasure_logConcaveMeasure hcg
  have hR_lp := memLp_two_of_norm_fderiv_le hcg hsc_x hR_diff hR_lip
  have hid_lp := hsc_x.memLp_id_two_logConcaveMeasure hcg
  have hRp_int : Integrable (fun y ↦ (R y * transDensity ε ρ x y) • y) volume :=
    ((integrable_logConcaveMeasure_iff hcg hsc_x (fun y ↦ R y • y)).mp
      ((MemLp.integrable_mul hR_lp.norm hid_lp.norm).mono'
        (hR_diff.continuous.smul continuous_id).aestronglyMeasurable
        (.of_forall fun y ↦ by dsimp only [Pi.mul_apply, id_eq]; rw [norm_smul]))).congr
      (.of_forall fun y ↦ by
        dsimp only; rw [← transDensity_eq_logConcaveDensity hε hV x y, smul_smul, mul_comm])
  have hp_int : Integrable (fun y ↦ transDensity ε ρ x y • y) volume :=
    ((integrable_logConcaveMeasure_iff hcg hsc_x id).mp (hid_lp.integrable one_le_two)).congr
      (.of_forall fun y ↦ by dsimp only [id_eq]; rw [← transDensity_eq_logConcaveDensity hε hV x y])
  have hcomp : ∀ {f : E d → E d}, Integrable f volume → ⟪∫ y, f y, v⟫ = ∫ y, ⟪f y, v⟫ :=
    fun {f} hf ↦ by
      rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) v, ← (innerSL ℝ v).integral_comp_comm hf]
      exact integral_congr_ae (.of_forall fun y ↦ by simp [real_inner_comm])
  rw [meanFieldGain_apply, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    ProbabilityTheory.covariance_eq_sub hR_lp (memLp_two_inner_logConcaveMeasure hcg hsc_x v),
    hcomp hRp_int, hcomp hp_int, integral_logConcaveMeasure_eq hcg hsc_x,
    integral_logConcaveMeasure_eq hcg hsc_x, integral_logConcaveMeasure_eq hcg hsc_x]
  congr 1; congr 1
  · exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only [Pi.mul_apply]
      rw [real_inner_smul_left, smul_eq_mul, ← transDensity_eq_logConcaveDensity hε hV x y]; ring)
  · congr 1
    · exact integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [smul_eq_mul, ← transDensity_eq_logConcaveDensity hε hV x y]; ring)
    · exact integral_congr_ae (.of_forall fun y ↦ by
        dsimp only
        rw [real_inner_smul_left, smul_eq_mul, ← transDensity_eq_logConcaveDensity hε hV x y])

/-- **Lemma (`lem:boundKbar`, norm bound `eq:Kepsbound`)**: uniform spatial bound on the
mean-field diffusion map gain `meanFieldGain ε (logConcaveDensity V) h (neumannPhi ...) x`. -/
theorem lemma_boundKbar_norm {ε c_v L_h : ℝ} {V h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (hcv : 1 / (4 * ε) < c_v)
    (hh : ContDiff ℝ 1 h) (hLh : ∀ z, ‖fderiv ℝ h z‖ ≤ L_h) (x : EuclideanSpace ℝ (Fin d)) :
    ‖meanFieldGain ε (logConcaveDensity V) h (neumannPhi ε (logConcaveDensity V) h) x‖ ≤
      (L_h / (2 * cgConst ε c_v)) *
        ((4 * ε * cgConst ε c_v - 1) / (2 * ε * cgConst ε c_v - 1)) := by
  set ρ := logConcaveDensity V; set φ := neumannPhi ε ρ h
  set R := meanFieldR ε h φ; set c_g := cgConst ε c_v; set Kx := meanFieldGain ε ρ h φ x
  have hcg := cgConst_pos hε (slc_pos hV); have h2εcg := two_mul_eps_cgConst_gt_one hε hcv
  have hR_c1 := contDiff_one_meanFieldR hε hV hcv hh hLh
  have hR_lip := norm_fderiv_meanFieldR_le hε hV hcv hh hLh
  have hL_nn : 0 ≤ L_h := (norm_nonneg (fderiv ℝ h 0)).trans (hLh 0)
  by_cases hKx : Kx = 0
  · rw [hKx, norm_zero]; exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))
  · refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hKx)
    calc ‖Kx‖ * ‖Kx‖ = ⟪Kx, Kx⟫ := by rw [real_inner_self_eq_norm_sq, sq]
      _ ≤ |⟪Kx, Kx⟫| := le_abs_self _
      _ = (1 / (2 * ε)) * |ProbabilityTheory.covariance R (fun y ↦ ⟪y, Kx⟫)
            (logConcaveMeasure (transPotential ε V x))| := by
          rw [inner_meanFieldGain_eq_covariance hε hV (hR_c1.differentiable one_ne_zero)
            hR_lip x Kx, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * ε))]
      _ ≤ (1 / (2 * ε)) *
            ((ε * L_h * ((4 * ε * c_g - 1) / (2 * ε * c_g - 1)) / c_g) * ‖Kx‖) :=
          mul_le_mul_of_nonneg_left (abs_covariance_inner_le_of_lip hcg
            (lemma_logconc_strongConvexOn hε hV x) hR_c1 hR_lip Kx) (by positivity)
      _ = ((L_h / (2 * c_g)) * ((4 * ε * c_g - 1) / (2 * ε * c_g - 1))) * ‖Kx‖ := by
          field_simp [hε.ne', hcg.ne', (show 2 * ε * c_g - 1 ≠ 0 by linarith)]

/-- Frobenius norm `‖A‖_F = (∑_i ∑_j (A e_j)_i²)^(1/2)` of a continuous linear endomorphism on
`EuclideanSpace ℝ (Fin d)`. -/
def frobeniusNormCLM (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single j 1) i) ^ 2)

theorem frobeniusNormCLM_def : frobeniusNormCLM (d := d) = fun A ↦
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single j 1) i) ^ 2) := by rfl
@[simp] theorem frobeniusNormCLM_apply
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : frobeniusNormCLM A =
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single j 1) i) ^ 2) := by rfl

private lemma integral_centered_triple_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {a b c : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hab : Integrable (fun y ↦ a y * b y) μ)
    (hac : Integrable (fun y ↦ a y * c y) μ) (hbc : Integrable (fun y ↦ b y * c y) μ)
    (habc : Integrable (fun y ↦ a y * b y * c y) μ) :
    ∫ y, (a y - ∫ w, a w ∂μ) * (b y - ∫ w, b w ∂μ) * (c y - ∫ w, c w ∂μ) ∂μ =
      (∫ y, a y * b y * c y ∂μ) - (∫ w, c w ∂μ) * (∫ y, a y * b y ∂μ) -
        (∫ w, b w ∂μ) * (∫ y, a y * c y ∂μ) - (∫ w, a w ∂μ) * (∫ y, b y * c y ∂μ) +
        2 * (∫ w, a w ∂μ) * (∫ w, b w ∂μ) * (∫ w, c w ∂μ) := by
  set ma := ∫ w, a w ∂μ; set mb := ∫ w, b w ∂μ; set mc := ∫ w, c w ∂μ
  have h1 : Integrable (fun y ↦ a y * b y * c y + (mb * mc) * a y) μ := habc.add (ha.const_mul _)
  have h2 : Integrable (fun y ↦ (ma * mc) * b y + (ma * mb) * c y) μ :=
    (hb.const_mul _).add (hc.const_mul _)
  have h3 : Integrable (fun y ↦ mc * (a y * b y) + mb * (a y * c y)) μ :=
    (hab.const_mul _).add (hac.const_mul _)
  have h4 : Integrable (fun y ↦ ma * (b y * c y) + ma * mb * mc) μ :=
    (hbc.const_mul _).add (integrable_const _)
  have hpos : Integrable (fun y ↦ (a y * b y * c y + (mb * mc) * a y) +
      ((ma * mc) * b y + (ma * mb) * c y)) μ := h1.add h2
  have hneg : Integrable (fun y ↦ (mc * (a y * b y) + mb * (a y * c y)) +
      (ma * (b y * c y) + ma * mb * mc)) μ := h3.add h4
  rw [show (fun y ↦ (a y - ma) * (b y - mb) * (c y - mc)) = fun y ↦
      ((a y * b y * c y + (mb * mc) * a y) + ((ma * mc) * b y + (ma * mb) * c y)) -
      ((mc * (a y * b y) + mb * (a y * c y)) + (ma * (b y * c y) + ma * mb * mc)) from
      funext fun y ↦ by ring,
    integral_sub hpos hneg, integral_add h1 h2, integral_add habc (ha.const_mul _),
    integral_add (hb.const_mul _) (hc.const_mul _), integral_add h3 h4,
    integral_add (hab.const_mul _) (hac.const_mul _),
    integral_add (hbc.const_mul _) (integrable_const _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  dsimp only [ma, mb, mc]; ring

/-- Spatial differentiability and exact partial-derivative formula for `meanFieldGain`. -/
theorem fderiv_meanFieldGain_coord {ε c_v L_h : ℝ} {V h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (hcv : 1 / (4 * ε) < c_v)
    (hh : ContDiff ℝ 1 h) (hLh : ∀ z, ‖fderiv ℝ h z‖ ≤ L_h) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ
        (meanFieldGain ε (logConcaveDensity V) h (neumannPhi ε (logConcaveDensity V) h)) x ∧
      ∀ i j : Fin d,
        fderiv ℝ (meanFieldGain ε (logConcaveDensity V) h
            (neumannPhi ε (logConcaveDensity V) h)) x (EuclideanSpace.single j 1) i =
          (1 / (4 * ε ^ 2)) *
            ∫ y, (meanFieldR ε h (neumannPhi ε (logConcaveDensity V) h) y -
                ∫ w, meanFieldR ε h (neumannPhi ε (logConcaveDensity V) h) w
                  ∂(logConcaveMeasure (transPotential ε V x))) *
              (y i - ∫ w, w i ∂(logConcaveMeasure (transPotential ε V x))) *
              (y j - ∫ w, w j ∂(logConcaveMeasure (transPotential ε V x)))
              ∂(logConcaveMeasure (transPotential ε V x)) := by
  set ρ := logConcaveDensity V; set φ := neumannPhi ε ρ h
  set R := meanFieldR ε h φ; set K := meanFieldGain ε ρ h φ; set c_g := cgConst ε c_v
  have hcg := cgConst_pos hε (slc_pos hV); have hR_c1 := contDiff_one_meanFieldR hε hV hcv hh hLh
  have hR_lip := norm_fderiv_meanFieldR_le hε hV hcv hh hLh
  set L_R := ε * L_h * ((4 * ε * c_g - 1) / (2 * ε * c_g - 1)); set C_R : ℝ := max |R 0| L_R
  have hCR_nn : 0 ≤ C_R := le_max_of_le_right ((norm_nonneg (fderiv ℝ R 0)).trans (hR_lip 0))
  have hR_growth : ∀ z, |R z| ≤ C_R * (1 + ‖z‖ ^ 1) := fun z ↦
    (growth_of_norm_fderiv_le (hR_c1.differentiable one_ne_zero) hR_lip z).trans
      (by rw [pow_one]; nlinarith [le_max_left |R 0| L_R, le_max_right |R 0| L_R, norm_nonneg z])
  have hcoord_le : ∀ (i : Fin d) (z : E d), |z i| ≤ ‖z‖ := fun i z ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hcoord_cont : ∀ i : Fin d, Continuous (fun z : E d ↦ z i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hRY_bd : ∀ (i : Fin d) (z : E d), |R z * z i| ≤ 2 * C_R * (1 + ‖z‖ ^ 2) := fun i z ↦ by
    rw [abs_mul]; have h1 := mul_le_mul (hR_growth z) (hcoord_le i z) (abs_nonneg _) (by positivity)
    rw [pow_one] at h1; nlinarith [hCR_nn, norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  have hR_op := diffMapOp_poly_contDiff_one hε hV hR_c1.continuous hR_growth hCR_nn
  have hY_op := fun i : Fin d ↦ diffMapOp_poly_contDiff_one (C := 1) (m := 1) hε hV
    (hcoord_cont i) (fun z ↦ by rw [one_mul, pow_one]; linarith [hcoord_le i z]) zero_le_one
  have hRY_op := fun i : Fin d ↦ diffMapOp_poly_contDiff_one (C := 2 * C_R) (m := 2) hε hV
    (show Continuous (fun z ↦ R z * z i) from hR_c1.continuous.mul (hcoord_cont i))
    (hRY_bd i) (by positivity)
  have hK_coord : ∀ (i : Fin d) (u : E d), K u i = (1 / (2 * ε)) *
      (diffMapOp ε ρ (fun z ↦ R z * z i) u - diffMapOp ε ρ R u *
        diffMapOp ε ρ (fun z ↦ z i) u) := fun i u ↦ by
    have hev : ∀ z : E d, ⟪z, EuclideanSpace.single i 1⟫ = z i := fun z ↦ by
      simp [EuclideanSpace.inner_single_right]
    have hsc_u := lemma_logconc_strongConvexOn hε hV u
    have _ := hsc_u.isProbabilityMeasure_logConcaveMeasure hcg
    rw [← hev (K u), inner_meanFieldGain_eq_covariance hε hV (hR_c1.differentiable one_ne_zero)
        hR_lip u (EuclideanSpace.single i 1), ProbabilityTheory.covariance_eq_sub
        (memLp_two_of_norm_fderiv_le hcg hsc_u (hR_c1.differentiable one_ne_zero) hR_lip)
        (memLp_two_inner_logConcaveMeasure hcg hsc_u (EuclideanSpace.single i 1)),
      diffMapOp_eq_integral_transPotential hε hV u, diffMapOp_eq_integral_transPotential hε hV u,
      diffMapOp_eq_integral_transPotential hε hV u]; simp only [Pi.mul_apply, hev]; rfl
  have hKi_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun u ↦ K u i) x := fun i ↦ by
    rw [funext (hK_coord i)]
    exact (((hRY_op i).1.differentiable one_ne_zero x).sub
      ((hR_op.1.differentiable one_ne_zero x).mul
        ((hY_op i).1.differentiable one_ne_zero x))).const_mul _
  have hK_diff : DifferentiableAt ℝ K x := by
    let e := EuclideanSpace.equiv (Fin d) ℝ
    have hpi : DifferentiableAt ℝ (e ∘ K) x := differentiableAt_pi.mpr hKi_diff
    simpa [Function.comp_def] using e.symm.differentiableAt.comp x hpi
  refine ⟨hK_diff, fun i j ↦ ?_⟩
  have hproj_eq : fderiv ℝ K x (EuclideanSpace.single j 1) i =
      fderiv ℝ (fun u ↦ K u i) x (EuclideanSpace.single j 1) :=
    (congrArg (· (EuclideanSpace.single j 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hK_diff.hasFDerivAt).fderiv).symm
  have hhd : fderiv ℝ (fun u ↦ (1 / (2 * ε)) * (diffMapOp ε ρ (fun z ↦ R z * z i) u -
      diffMapOp ε ρ R u * diffMapOp ε ρ (fun z ↦ z i) u)) x = (1 / (2 * ε)) •
      (fderiv ℝ (diffMapOp ε ρ (fun z ↦ R z * z i)) x - (diffMapOp ε ρ R x •
        fderiv ℝ (diffMapOp ε ρ (fun z ↦ z i)) x + diffMapOp ε ρ (fun z ↦ z i) x •
        fderiv ℝ (diffMapOp ε ρ R) x)) :=
    ((((hRY_op i).1.differentiable one_ne_zero x).hasFDerivAt.sub
      (((hR_op.1.differentiable one_ne_zero x).hasFDerivAt).mul
        ((hY_op i).1.differentiable one_ne_zero x).hasFDerivAt)).const_mul (1 / (2 * ε))).fderiv
  rw [hproj_eq, funext (hK_coord i), hhd]; simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  rw [(hRY_op i).2 x, hR_op.2 x, (hY_op i).2 x,
    diffMapOp_eq_integral_transPotential hε hV x, diffMapOp_eq_integral_transPotential hε hV x]
  set μ_x := logConcaveMeasure (transPotential ε V x)
  have hsc_x := lemma_logconc_strongConvexOn hε hV x
  have _ := hsc_x.isProbabilityMeasure_logConcaveMeasure hcg
  have hej : ∀ z : E d, ⟪z, EuclideanSpace.single j 1⟫ = z j := fun z ↦ by
    simp [EuclideanSpace.inner_single_right]
  simp only [hej]
  have hYi : ∀ k : Fin d, Integrable (fun z : E d ↦ z k) μ_x := fun k ↦
    integrable_of_poly_bound (C := 1) (k := 1) hcg hsc_x (hcoord_cont k) fun z ↦ by
      rw [one_mul, pow_one]; linarith [hcoord_le k z]
  have hR_Y : ∀ k : Fin d, Integrable (fun z ↦ R z * z k) μ_x := fun k ↦
    integrable_of_poly_bound hcg hsc_x (hR_c1.continuous.mul (hcoord_cont k)) (hRY_bd k)
  rw [integral_centered_triple_eq (integrable_of_poly_bound hcg hsc_x hR_c1.continuous hR_growth)
    (hYi i) (hYi j) (hR_Y i) (hR_Y j)
    (integrable_of_poly_bound (C := 1) (k := 2) hcg hsc_x ((hcoord_cont i).mul (hcoord_cont j))
      fun z ↦ by
        rw [abs_mul, one_mul]
        exact (mul_le_mul (hcoord_le i z) (hcoord_le j z) (abs_nonneg _) (norm_nonneg z)).trans
          (by rw [← sq]; linarith [sq_nonneg ‖z‖]))
    (integrable_of_poly_bound (C := 2 * C_R) (k := 3) hcg hsc_x
      ((hR_c1.continuous.mul (hcoord_cont i)).mul (hcoord_cont j)) fun z ↦ by
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (mul_le_mul (hR_growth z) (hcoord_le i z) (abs_nonneg _)
          (by positivity)) (hcoord_le j z) (abs_nonneg _) (by positivity)
        have h2 : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 3 := by
          rcases le_or_gt ‖z‖ 1 with _ | _
          · nlinarith [norm_nonneg z, pow_nonneg (norm_nonneg z) 3]
          · nlinarith [sq_nonneg ‖z‖]
        rw [pow_one] at h1; nlinarith [hCR_nn, norm_nonneg z, sq_nonneg ‖z‖])]
  ring

private lemma memLp_four_coord_sub {κ : ℝ} {W : E d → ℝ} (hκ : 0 < κ)
    (hW : StrongConvexOn Set.univ κ W) (i : Fin d) (c : ℝ) :
    MemLp (fun y : E d ↦ y i - c) 4 (logConcaveMeasure W) :=
  have _ := hW.isProbabilityMeasure_logConcaveMeasure hκ
  ((memLp_id_logConcaveMeasure hκ hW (p := 4) (by norm_num)).norm.mono'
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le y i)).sub (memLp_const c)
private lemma memLp_sq_two_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 4 μ) : MemLp (fun y ↦ (f y) ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr
    ((hf.integrable_norm_pow (by norm_num)).congr (.of_forall fun y ↦ by
      dsimp only [Pi.pow_apply]
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]))
private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ y, f y * g y ∂μ| ≤ Real.sqrt (∫ y, f y ^ 2 ∂μ) * Real.sqrt (∫ y, g y ^ 2 ∂μ) := by
  have h1 := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by simpa [ENNReal.ofReal_ofNat] using hf) (by simpa [ENNReal.ofReal_ofNat] using hg)
  have h2 : ∀ u : ℝ, u ^ (1 / (2 : ℝ)) = Real.sqrt u := fun u ↦ (Real.sqrt_eq_rpow u).symm
  simp only [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    sq_abs] at h1
  rw [show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / (2 : ℝ) by norm_num, h2, h2] at h1
  exact (abs_integral_le_integral_abs.trans_eq
    (integral_congr_ae (.of_forall fun y ↦ abs_mul (f y) (g y)))).trans h1

/-- Fourth central moment bound `∫ (y_i - E[y_i])⁴ dμ_x ≤ 5 / c_g²` for the transition measure
`logConcaveMeasure (transPotential ε V x)`. -/
theorem integral_pow_four_coord_sub_le {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∫ y, (y i - ∫ w, w i ∂(logConcaveMeasure (transPotential ε V x))) ^ 4
        ∂(logConcaveMeasure (transPotential ε V x)) ≤
      5 / cgConst ε c_v ^ 2 := by
  set μ_x := logConcaveMeasure (transPotential ε V x); set c_g := cgConst ε c_v
  have hcg := cgConst_pos hε (slc_pos hV); have hsc_x := lemma_logconc_strongConvexOn hε hV x
  have _ := hsc_x.isProbabilityMeasure_logConcaveMeasure hcg
  set m_i : ℝ := ∫ w, w i ∂μ_x; set f : E d → ℝ := fun y ↦ y i - m_i
  set q : E d → ℝ := fun y ↦ (f y) ^ 2
  have hfi_c1 : ContDiff ℝ 1 (fun y : E d ↦ y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hfi_deriv : ∀ y, fderiv ℝ (fun z : E d ↦ z i) y = EuclideanSpace.proj i := fun y ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv
  have hproj_norm : ‖(EuclideanSpace.proj i : E d →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul, Real.norm_eq_abs]; exact PiLp.norm_apply_le z i
  have hf_lp2 : MemLp (fun y : E d ↦ y i) 2 μ_x :=
    (hsc_x.memLp_id_two_logConcaveMeasure hcg).norm.mono'
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le y i)
  have hq_lp2 : MemLp q 2 μ_x := memLp_sq_two_of_memLp_four (memLp_four_coord_sub hcg hsc_x i m_i)
  have hf_var : ∫ y, q y ∂μ_x ≤ 1 / c_g := by
    rw [show ∫ y, q y ∂μ_x = ProbabilityTheory.variance (fun y : E d ↦ y i) μ_x from
      (ProbabilityTheory.variance_eq_integral hf_lp2.aemeasurable).symm]
    have hdv : MemLp (fun y ↦ ‖fderiv ℝ (fun z : E d ↦ z i) y‖) 2 μ_x := by
      rw [show (fun y ↦ ‖fderiv ℝ (fun z : E d ↦ z i) y‖) =
          fun _ ↦ ‖(EuclideanSpace.proj i : E d →L[ℝ] ℝ)‖ from
        funext fun y ↦ by rw [hfi_deriv y]]; exact memLp_const _
    refine (hsc_x.variance_le_logConcaveMeasure hcg hfi_c1 hf_lp2 hdv).trans
      ((mul_le_mul_of_nonneg_left ((integral_mono hdv.integrable_sq (integrable_const 1) fun y ↦ by
        rw [hfi_deriv y]; nlinarith [norm_nonneg (EuclideanSpace.proj i : E d →L[ℝ] ℝ)]).trans_eq
          (by simp)) (by positivity)).trans_eq (mul_one _))
  have hq_c1 : ContDiff ℝ 1 q := (hfi_c1.sub contDiff_const).pow 2
  have hq_deriv : ∀ y, fderiv ℝ q y = (2 * f y) • (EuclideanSpace.proj i) := fun y ↦ by
    have hf_d : HasFDerivAt f (EuclideanSpace.proj (𝕜 := ℝ) i) y := by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub (hasFDerivAt_const m_i y)
      rwa [sub_zero] at h1
    rw [show q = fun z ↦ f z * f z from funext fun z ↦ sq (f z)]
    exact ((hf_d.mul hf_d).congr_fderiv (by ext v; simp; ring)).fderiv
  have hdq_lp : MemLp (fun y ↦ ‖fderiv ℝ q y‖) 2 μ_x :=
    ((hf_lp2.sub (memLp_const m_i)).norm.const_mul 2).mono'
      (hq_c1.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable (.of_forall fun y ↦ by
        rw [hq_deriv y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
          (norm_nonneg _)), Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
        dsimp only [Pi.sub_apply]
        exact (mul_le_mul_of_nonneg_left hproj_norm (by positivity)).trans_eq
          (by rw [mul_one, Real.norm_eq_abs]))
  have hdq_int : ∫ y, ‖fderiv ℝ q y‖ ^ 2 ∂μ_x ≤ 4 * ∫ y, q y ∂μ_x := by
    rw [← integral_const_mul]
    refine integral_mono hdq_lp.integrable_sq
      ((hq_lp2.integrable one_le_two).const_mul 4) fun y ↦ ?_
    rw [hq_deriv y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have : ‖(EuclideanSpace.proj i : E d →L[ℝ] ℝ)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (EuclideanSpace.proj i : E d →L[ℝ] ℝ)]
    dsimp only [q]; nlinarith [sq_nonneg (f y)]
  rw [show ∫ y, (f y) ^ 4 ∂μ_x = ProbabilityTheory.variance q μ_x + (∫ y, q y ∂μ_x) ^ 2 from by
    have heq : ∫ y, (q ^ 2) y ∂μ_x = ∫ y, (f y) ^ 4 ∂μ_x :=
      integral_congr_ae (.of_forall fun y ↦ by dsimp only [Pi.pow_apply, q]; ring)
    rw [ProbabilityTheory.variance_eq_sub hq_lp2, heq]; ring]
  exact (add_le_add ((hsc_x.variance_le_logConcaveMeasure hcg hq_c1 hq_lp2 hdq_lp).trans
      (mul_le_mul_of_nonneg_left hdq_int (by positivity))) le_rfl |>.trans
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_var (by norm_num))
      (by positivity)) (pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hf_var 2))).trans_eq
    (by ring)

/-- **Lemma (`lem:boundKbar`, Frobenius derivative bound `eq:gradKepsbound`)**: uniform bound on
`frobeniusNormCLM (fderiv ℝ (meanFieldGain ε (logConcaveDensity V) h (neumannPhi ...)) x)`. -/
theorem lemma_boundKbar_fderiv_frobenius {ε c_v L_h : ℝ} {V h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (hcv : 1 / (4 * ε) < c_v)
    (hh : ContDiff ℝ 1 h) (hLh : ∀ z, ‖fderiv ℝ h z‖ ≤ L_h) (x : EuclideanSpace ℝ (Fin d)) :
    frobeniusNormCLM
        (fderiv ℝ (meanFieldGain ε (logConcaveDensity V) h
          (neumannPhi ε (logConcaveDensity V) h)) x) ≤
      ((d : ℝ) * L_h / ε) * (1 / cgConst ε c_v ^ ((3 : ℝ) / 2)) *
        ((4 * ε * cgConst ε c_v - 1) / (2 * ε * cgConst ε c_v - 1)) := by
  set ρ := logConcaveDensity V; set φ := neumannPhi ε ρ h; set R := meanFieldR ε h φ
  set c_g := cgConst ε c_v; set μ_x := logConcaveMeasure (transPotential ε V x)
  have hcg := cgConst_pos hε (slc_pos hV); have h2εcg := two_mul_eps_cgConst_gt_one hε hcv
  have hL_nn : 0 ≤ L_h := (norm_nonneg (fderiv ℝ h 0)).trans (hLh 0)
  have hsc_x := lemma_logconc_strongConvexOn hε hV x
  have _ := hsc_x.isProbabilityMeasure_logConcaveMeasure hcg
  have hR_c1 := contDiff_one_meanFieldR hε hV hcv hh hLh
  have hR_lip := norm_fderiv_meanFieldR_le hε hV hcv hh hLh
  set L_R := ε * L_h * ((4 * ε * c_g - 1) / (2 * ε * c_g - 1))
  have hR_lp := memLp_two_of_norm_fderiv_le hcg hsc_x (hR_c1.differentiable one_ne_zero) hR_lip
  have hdR_lp : MemLp (fun z ↦ ‖fderiv ℝ R z‖) 2 μ_x :=
    (memLp_const L_R).mono' (hR_c1.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hR_lip z)
  have hvarR : ∫ y, (R y - ∫ w, R w ∂μ_x) ^ 2 ∂μ_x ≤ L_R ^ 2 / c_g := by
    rw [← ProbabilityTheory.variance_eq_integral hR_lp.aemeasurable]
    refine (hsc_x.variance_le_logConcaveMeasure hcg hR_c1 hR_lp hdR_lp).trans
      ((mul_le_mul_of_nonneg_left ((integral_mono hdR_lp.integrable_sq (integrable_const (L_R ^ 2))
        fun y ↦ pow_le_pow_left₀ (norm_nonneg _) (hR_lip y) 2).trans_eq
          (by rw [integral_const, probReal_univ, one_smul]))
        (by positivity)).trans_eq (by dsimp only [c_g]; ring))
  have hentry : ∀ i j : Fin d,
      (fderiv ℝ (meanFieldGain ε ρ h φ) x (EuclideanSpace.single j 1) i) ^ 2 ≤
        (5 / (16 * ε ^ 4)) * (L_R ^ 2 / c_g ^ 3) := fun i j ↦ by
    rw [(fderiv_meanFieldGain_coord hε hV hcv hh hLh x).2 i j, mul_pow]
    set fR : E d → ℝ := fun y ↦ R y - ∫ w, R w ∂μ_x
    set gi : E d → ℝ := fun y ↦ y i - ∫ w, w i ∂μ_x
    set gj : E d → ℝ := fun y ↦ y j - ∫ w, w j ∂μ_x
    have hgi4 := memLp_four_coord_sub hcg hsc_x i (∫ w, w i ∂μ_x)
    have hgj4 := memLp_four_coord_sub hcg hsc_x j (∫ w, w j ∂μ_x)
    have hgi2 := memLp_sq_two_of_memLp_four hgi4; have hgj2 := memLp_sq_two_of_memLp_four hgj4
    have hgigj_lp2 : MemLp (fun y ↦ gi y * gj y) 2 μ_x :=
      (memLp_two_iff_integrable_sq (hgi4.aestronglyMeasurable.mul hgj4.aestronglyMeasurable)).mpr
        ((MemLp.integrable_mul hgi2 hgj2).congr (.of_forall fun y ↦ by
          dsimp only [Pi.mul_apply]; ring))
    have hcs1 : |∫ y, fR y * gi y * gj y ∂μ_x| ≤
        Real.sqrt (∫ y, (fR y) ^ 2 ∂μ_x) * Real.sqrt (∫ y, (gi y * gj y) ^ 2 ∂μ_x) := by
      rw [integral_congr_ae (.of_forall fun y ↦ mul_assoc (fR y) (gi y) (gj y))]
      exact abs_integral_mul_le_sqrt_mul_sqrt (hR_lp.sub (memLp_const _)) hgigj_lp2
    have hcs2 : ∫ y, (gi y * gj y) ^ 2 ∂μ_x ≤ 5 / c_g ^ 2 := by
      rw [integral_congr_ae (.of_forall fun y ↦ mul_pow (gi y) (gj y) 2),
        ← abs_of_nonneg (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact (abs_integral_mul_le_sqrt_mul_sqrt hgi2 hgj2).trans
        ((mul_le_mul (Real.sqrt_le_sqrt ((integral_congr_ae (.of_forall fun y ↦ by ring)).trans_le
            (integral_pow_four_coord_sub_le hε hV x i)))
          (Real.sqrt_le_sqrt ((integral_congr_ae (.of_forall fun y ↦ by ring)).trans_le
            (integral_pow_four_coord_sub_le hε hV x j)))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity)))
    have hsq_int : (∫ y, fR y * gi y * gj y ∂μ_x) ^ 2 ≤ (L_R ^ 2 / c_g) * (5 / c_g ^ 2) := by
      rw [← sq_abs]
      exact ((pow_le_pow_left₀ (abs_nonneg _) hcs1 2).trans_eq (by
          rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)])).trans
        (mul_le_mul hvarR hcs2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq_int (by positivity)).trans_eq (by ring)
  rw [frobeniusNormCLM_apply, ← Real.sqrt_sq (mul_nonneg
    (mul_nonneg (by positivity) (by positivity)) (div_nonneg (by linarith) (by linarith)))]
  refine Real.sqrt_le_sqrt ?_
  have hsum : ∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (meanFieldGain ε ρ h φ) x (EuclideanSpace.single j 1) i) ^ 2 ≤
      (d : ℝ) ^ 2 * ((5 / (16 * ε ^ 4)) * (L_R ^ 2 / c_g ^ 3)) :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hrpow_sq : (c_g ^ ((3 : ℝ) / 2)) ^ 2 = c_g ^ 3 := by
    rw [← Real.rpow_natCast (c_g ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hcg.le,
      show ((3 : ℝ) / 2) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show (((d : ℝ) * L_h / ε) * (1 / c_g ^ ((3 : ℝ) / 2)) *
      ((4 * ε * c_g - 1) / (2 * ε * c_g - 1))) ^ 2 =
      (d : ℝ) ^ 2 * ((1 / ε ^ 4) * (L_R ^ 2 / c_g ^ 3)) from by
    dsimp only [L_R]; rw [mul_pow, mul_pow, div_pow, div_pow, one_pow, hrpow_sq]
    field_simp [hε.ne', hcg.ne', (show 2 * ε * c_g - 1 ≠ 0 by linarith)]]
  exact hsum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [pow_pos hε 4]))
    (by positivity)) (sq_nonneg _))

end
end

end Papers.arxiv_2109_02761
