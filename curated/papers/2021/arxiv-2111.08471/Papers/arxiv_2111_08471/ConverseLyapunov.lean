module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang,
   "Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
   Directed Networks", arXiv:2111.08471 (v1), https://arxiv.org/abs/2111.08471, DOI:
   https://doi.org/10.1109/TCYB.2022.3191938. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Converse-Lyapunov Quadratic Functional for Nonautonomous Systems (`arXiv:2111.08471v1`)

This module constructs and establishes the regularity, quadratic bounds, trajectory dissipation,
and continuity properties of the finite-horizon converse-Lyapunov functional
`V(t, x) = ∫_t^{t+T} ‖φ(τ; t, x)‖² dτ` for an exponentially stable `C^1` nonautonomous ODE
`ẋ = g(t, x)` on a real Hilbert space `E`, supporting Lemma 4 of Jin Zhang, Lu Liu, Haibo Ji,
and Xinghu Wang, *Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over
Weight-Unbalanced Directed Networks* (`arXiv:2111.08471v1`).

## Main declarations

* `continuous_uncurry_of_iter0`, `lipschitz_of_fderiv_bound`: Continuity and uniform Lipschitz
  extraction from `C^1` hypotheses on `g`.
* `converseLyap`, `converseLyap_def`: Finite-horizon quadratic converse-Lyapunov functional
  `V(t, x) = ∫ τ in t..(t + T), ‖ODE.nonautFlowGlobal g t x τ‖ ^ 2`.
* `converseLyap_bounds`: Quadratic lower and upper bounds `c₁ ‖x‖² ≤ V(t, x) ≤ c₂ ‖x‖²`.
* `converseLyap_traj_deriv`: Right-hand derivative dissipation inequality along perturbed
  trajectories `ẋ = g(t, x) + κ(t, x)`.
* `converseLyap_continuousOn`: Continuity of `t ↦ V(t, x(t))` along continuous curves.

## Source correspondence

* Lemma 4 (``, `arXiv.tex:143-153`): converse-Lyapunov construction used in the
  proof of exponential stability under vanishing perturbations.

## Formalization Notes

* None in this construction.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval RealInnerProductSpace

namespace Papers.arxiv_2111_08471

section IteratedFDerivHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extract joint continuity of `Function.uncurry g` from continuity of `iteratedFDeriv ℝ 0`. -/
lemma continuous_uncurry_of_iter0 {g : ℝ → E → E}
    (h0 : Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (g p.1) p.2)) :
    Continuous (Function.uncurry g) := by
  have hfun : Function.uncurry g =
      (continuousMultilinearCurryFin0 ℝ E E) ∘
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (g p.1) p.2) := by
    ext p; simp [Function.uncurry, continuousMultilinearCurryFin0_apply]
  rw [hfun]
  exact (continuousMultilinearCurryFin0 ℝ E E).continuous.comp h0

/-- Extract uniform Lipschitz bound for `g t` from a uniform bound on `‖fderiv ℝ (g t) x‖`. -/
lemma lipschitz_of_fderiv_bound {g : ℝ → E → E} {M_J : ℝ}
    (hg_smooth : ∀ t, ContDiff ℝ 1 (g t))
    (hg_jac : ∀ t x, ‖fderiv ℝ (g t) x‖ ≤ M_J) (t : ℝ) (x y : E) :
    ‖g t x - g t y‖ ≤ M_J * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hg_smooth t).differentiable one_ne_zero z)
    (fun z _ ↦ hg_jac t z) (mem_univ y) (mem_univ x)

private lemma hasFDerivAt_norm_sq_hilbert (v₀ : E) :
    HasFDerivAt (fun v : E ↦ ‖v‖ ^ 2) (2 • innerSL ℝ v₀) v₀ := by
  have h1 : HasFDerivAt (fun v : E ↦ ⟪v, v⟫) (2 • innerSL ℝ v₀) v₀ := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) v₀).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) v₀)).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply, id_eq]
    rw [two_smul, real_inner_comm w v₀]
  simpa only [real_inner_self_eq_norm_sq] using h1

private lemma norm_innerSL_le_self (v₀ : E) : ‖innerSL ℝ v₀‖ ≤ ‖v₀‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v₀) fun w ↦ by
    rw [Real.norm_eq_abs]
    simpa only [innerSL_apply_apply, mul_comm] using abs_real_inner_le_norm v₀ w

/-- Finite-horizon quadratic converse-Lyapunov functional
`V(t, x) = ∫ τ in t..(t + T), ‖φ(τ; t, x)‖ ^ 2`. -/
noncomputable def converseLyap (g : ℝ → E → E) (T t : ℝ) (x : E) : ℝ :=
  ∫ τ in t..(t + T), ‖ODE.nonautFlowGlobal g t x τ‖ ^ 2

/-- Definitional equation for `converseLyap`. -/
theorem converseLyap_def (g : ℝ → E → E) (T t : ℝ) (x : E) :
    converseLyap g T t x = ∫ τ in t..(t + T), ‖ODE.nonautFlowGlobal g t x τ‖ ^ 2 := by
  rfl

end IteratedFDerivHelpers

section ConverseLyapunovConstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma nonautFlow_differentiable {g : ℝ → E → E} {a b M_J u τ : ℝ}
    (hu : u ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hg_smooth : ∀ s, ContDiff ℝ 1 (g s))
    (hg_iter : ∀ k : ℕ, k ≤ 1 → Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2))
    (hg_lip : ∀ r x y, ‖g r x - g r y‖ ≤ M_J * ‖x - y‖) :
    Differentiable ℝ (fun z ↦ ODE.nonautFlow g a b u z τ) :=
  (ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) hu hτ (fun s _ ↦ hg_smooth s)
    (fun k hk ↦ (hg_iter k (by exact_mod_cast hk)).continuousOn)
    (fun r _ ↦ hg_lip r)).differentiable one_ne_zero

private lemma nonautFlow_zero_eq_zero {g : ℝ → E → E} {a b M_J t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hg_cont : Continuous (Function.uncurry g))
    (hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖)
    (hg_zero : ∀ τ, g τ 0 = 0) :
    ODE.nonautFlow g a b t₀ 0 t = 0 :=
  (ODE.eq_nonautFlow_of_hasDerivAt ht₀ hg_cont.continuousOn (fun τ _ ↦ hg_lip τ)
    (γ := fun _ ↦ (0 : E)) continuousOn_const rfl
    (fun τ _ ↦ by rw [hg_zero τ]; exact hasDerivAt_const τ (0 : E)) ht).symm

private lemma converseLyap_eq_local (g : ℝ → E → E) {a b T t : ℝ}
    (hT : 0 < T) (hta : a ≤ t) (htb : t + T ≤ b)
    (hg_cont : Continuous (Function.uncurry g)) {M_J : ℝ}
    (hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖) (x : E) :
    converseLyap g T t x = ∫ τ in t..(t + T), ‖ODE.nonautFlow g a b t x τ‖ ^ 2 := by
  rw [converseLyap_def]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le (by linarith)] at hτ
  have ht_mem : t ∈ Icc a b := ⟨hta, by linarith⟩
  have hτ_mem : τ ∈ Icc a b := ⟨hta.trans hτ.1, hτ.2.trans htb⟩
  rw [ODE.nonautFlowGlobal_eq_nonautFlow ht_mem hτ_mem hg_cont.continuousOn
    (fun r _ ↦ hg_lip r) x]

/-- Quadratic lower and upper bounds for `converseLyap`:
`T * exp (-2 * M_J * T) * ‖x‖ ^ 2 ≤ V(t, x) ≤ T * K_0 ^ 2 * ‖x‖ ^ 2`. -/
theorem converseLyap_bounds {g : ℝ → E → E} {M_J K_0 α_0 T : ℝ}
    (hMJ : 0 < M_J) (hK0 : 0 < K_0) (hα0 : 0 < α_0) (hT : 0 < T)
    (hg_cont : Continuous (Function.uncurry g))
    (hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖)
    (hg_zero : ∀ τ, g τ 0 = 0)
    (hg_exp : ∀ t₀ ≥ 0, ∀ x₀, ∀ t ≥ t₀,
      ‖ODE.nonautFlowGlobal g t₀ x₀ t‖ ≤ K_0 * ‖x₀‖ * Real.exp (-α_0 * (t - t₀)))
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    T * Real.exp (-2 * M_J * T) * ‖x‖ ^ 2 ≤ converseLyap g T t x ∧
      converseLyap g T t x ≤ T * K_0 ^ 2 * ‖x‖ ^ 2 := by
  have hloc := converseLyap_eq_local g hT (le_refl t) (le_refl (t + T)) hg_cont hg_lip x
  have hflow_cont : ContinuousOn (fun τ ↦ ‖ODE.nonautFlow g t (t + T) t x τ‖ ^ 2)
      [[t, t + T]] := by
    rw [uIcc_of_le (by linarith)]
    exact ((ODE.continuousOn_nonautFlow ⟨le_refl t, by linarith⟩ hg_cont.continuousOn
      (fun r _ ↦ hg_lip r) x).norm).pow 2
  refine ⟨?_, ?_⟩
  · rw [hloc]
    have hlow : ∀ τ ∈ Icc t (t + T),
        Real.exp (-2 * M_J * T) * ‖x‖ ^ 2 ≤ ‖ODE.nonautFlow g t (t + T) t x τ‖ ^ 2 := by
      intro τ hτ
      have hbi := ODE.exp_neg_mul_norm_sub_le_nonautFlow ⟨le_refl t, by linarith⟩ hτ
        hg_cont.continuousOn (fun r _ ↦ hg_lip r) x 0
      rw [nonautFlow_zero_eq_zero ⟨le_refl t, by linarith⟩ hτ hg_cont hg_lip hg_zero,
        sub_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr hτ.1)] at hbi
      have hexp : Real.exp (-M_J * T) * ‖x‖ ≤ ‖ODE.nonautFlow g t (t + T) t x τ‖ := by
        refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg x)).trans hbi
        nlinarith [hτ.2]
      calc Real.exp (-2 * M_J * T) * ‖x‖ ^ 2
        _ = (Real.exp (-M_J * T) * ‖x‖) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ ‖ODE.nonautFlow g t (t + T) t x τ‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hexp 2
    have hint := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_const (μ := volume)) hflow_cont.intervalIntegrable hlow
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint
    linarith
  · rw [hloc]
    have hup : ∀ τ ∈ Icc t (t + T),
        ‖ODE.nonautFlow g t (t + T) t x τ‖ ^ 2 ≤ K_0 ^ 2 * ‖x‖ ^ 2 := by
      intro τ hτ
      have heq := ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_refl t, by linarith⟩ hτ
        hg_cont.continuousOn (fun r _ ↦ hg_lip r) x
      have hexp : ‖ODE.nonautFlow g t (t + T) t x τ‖ ≤ K_0 * ‖x‖ := by
        rw [← heq]
        refine (hg_exp t ht x τ hτ.1).trans ?_
        have hle1 : Real.exp (-α_0 * (τ - t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
        calc K_0 * ‖x‖ * Real.exp (-α_0 * (τ - t))
          _ ≤ K_0 * ‖x‖ * 1 := by gcongr
          _ = K_0 * ‖x‖ := mul_one _
      calc ‖ODE.nonautFlow g t (t + T) t x τ‖ ^ 2
        _ ≤ (K_0 * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hexp 2
        _ = K_0 ^ 2 * ‖x‖ ^ 2 := by ring
    have hint := intervalIntegral.integral_mono_on (by linarith) hflow_cont.intervalIntegrable
      (intervalIntegrable_const (μ := volume)) hup
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint
    linarith

private lemma continuousOn_flow_and_fderiv {g : ℝ → E → E} {a b M_J : ℝ}
    (hab : a ≤ b)
    (hg_smooth : ∀ t, ContDiff ℝ 1 (g t))
    (hg_iter : ∀ k : ℕ, k ≤ 1 → Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2))
    (hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖) :
    ContinuousOn (fun q : (ℝ × E) × ℝ ↦ ODE.nonautFlow g a b q.1.1 q.1.2 q.2)
      ((Icc a b ×ˢ univ) ×ˢ Icc a b) ∧
    ContinuousOn (fun q : (ℝ × E) × ℝ ↦
        fderiv ℝ (fun z ↦ ODE.nonautFlow g a b q.1.1 z q.2) q.1.2)
      ((Icc a b ×ˢ univ) ×ˢ Icc a b) := by
  let K : ℝ := max M_J 0
  have hK_nn : 0 ≤ K := le_max_right M_J 0
  have hg_lip' : ∀ τ x y, ‖g τ x - g τ y‖ ≤ K * ‖x - y‖ := fun τ x y ↦
    (hg_lip τ x y).trans (mul_le_mul_of_nonneg_right (le_max_left M_J 0) (norm_nonneg _))
  have hg_cont := continuous_uncurry_of_iter0 (hg_iter 0 (by simp))
  have ha : a ∈ Icc a b := ⟨le_refl a, hab⟩
  have hpath := ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ha hg_cont.continuousOn
    (fun t _ ↦ hg_smooth t) (fun k hk ↦ (hg_iter k (by exact_mod_cast hk)).continuousOn)
    (fun τ _ ↦ hg_lip' τ)
  let Φa : E → C(Icc a b, E) := fun w ↦
    ⟨fun τ : Icc a b ↦ ODE.nonautFlow g a b a w τ,
      (ODE.continuousOn_nonautFlow ha hg_cont.continuousOn (fun r _ ↦ hg_lip' r) w).comp_continuous
        continuous_subtype_val fun τ ↦ τ.2⟩
  have hΦa_c1 : ContDiff ℝ 1 Φa := hpath
  have hΦa_eval : Continuous (fun p : E × Icc a b ↦ Φa p.1 p.2) :=
    (hΦa_c1.continuous.comp continuous_fst).eval continuous_snd
  let Y (x : E) (τ : Icc a b) : E →L[ℝ] E :=
    fderiv ℝ (fun u ↦ ODE.nonautFlow g a b a u τ) x
  have hY_eq (x : E) (τ : Icc a b) :
      Y x τ = (ContinuousMap.evalCLM (R := ℝ) τ).comp (fderiv ℝ Φa x) :=
    ((ContinuousMap.evalCLM (R := ℝ) τ : C(Icc a b, E) →L[ℝ] E).hasFDerivAt.comp x
      ((hΦa_c1.differentiable one_ne_zero x).hasFDerivAt)).fderiv
  have hΦa_fderiv : Continuous (fun p : E × Icc a b ↦ Y p.1 p.2) := by
    rw [Metric.continuous_iff]
    intro p₀ ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousAt_iff.mp
      ((hΦa_c1.continuous_fderiv one_ne_zero).continuousAt (x := p₀.1))
      (ε / 2) (half_pos hε)
    let C_τ : ℝ := K * Real.exp (2 * K * (b - a))
    have hC_τ : 0 ≤ C_τ := by positivity
    let δ := min δ₁ (ε / (2 * (C_τ + 1)))
    refine ⟨δ, lt_min hδ₁ (by positivity), fun p hp ↦ ?_⟩
    rw [Prod.dist_eq] at hp
    have hx_dist : dist p.1 p₀.1 < δ₁ :=
      ((le_max_left _ _).trans_lt hp).trans_le (min_le_left _ _)
    have hτ_dist : dist p.2 p₀.2 < ε / (2 * (C_τ + 1)) :=
      ((le_max_right _ _).trans_lt hp).trans_le (min_le_right _ _)
    have h1 : ‖Y p.1 p.2 - Y p₀.1 p.2‖ < ε / 2 := by
      rw [hY_eq p.1 p.2, hY_eq p₀.1 p.2, ← ContinuousLinearMap.comp_sub]
      have heval : ‖(ContinuousMap.evalCLM (R := ℝ) p.2 : C(Icc a b, E) →L[ℝ] E)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
          simpa using ContinuousMap.norm_coe_le_norm f p.2
      have hfd := hδ₁_bound hx_dist
      rw [dist_eq_norm] at hfd
      calc ‖(ContinuousMap.evalCLM (R := ℝ) p.2).comp (fderiv ℝ Φa p.1 - fderiv ℝ Φa p₀.1)‖
        _ ≤ ‖(ContinuousMap.evalCLM (R := ℝ) p.2 : C(Icc a b, E) →L[ℝ] E)‖ *
              ‖fderiv ℝ Φa p.1 - fderiv ℝ Φa p₀.1‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖fderiv ℝ Φa p.1 - fderiv ℝ Φa p₀.1‖ :=
            mul_le_mul_of_nonneg_right heval
              (norm_nonneg (fderiv ℝ Φa p.1 - fderiv ℝ Φa p₀.1))
        _ < ε / 2 := by rwa [one_mul]
    have h2 : ‖Y p₀.1 p.2 - Y p₀.1 p₀.2‖ ≤ C_τ * dist p.2 p₀.2 := by
      let z₀ : E := ODE.nonautFlow g a b a p₀.1 p₀.2
      let Z : E →L[ℝ] E := fderiv ℝ (fun z ↦ ODE.nonautFlow g a b p₀.2 z p.2) z₀
      have hcomp_flow : (fun u ↦ ODE.nonautFlow g a b a u p.2) =
          (fun z ↦ ODE.nonautFlow g a b p₀.2 z p.2) ∘
            (fun u ↦ ODE.nonautFlow g a b a u p₀.2) := by
        ext u
        exact (ODE.nonautFlow_comp ha p₀.2.2 p.2.2 hg_cont.continuousOn
          (fun r _ ↦ hg_lip' r) u).symm
      have hY_comp : Y p₀.1 p.2 = Z.comp (Y p₀.1 p₀.2) := by
        dsimp only [Y, Z, z₀]
        rw [hcomp_flow]
        exact ((nonautFlow_differentiable p₀.2.2 p.2.2 hg_smooth hg_iter hg_lip'
          z₀).hasFDerivAt.comp p₀.1 (nonautFlow_differentiable ha p₀.2.2 hg_smooth
          hg_iter hg_lip' p₀.1).hasFDerivAt).fderiv
      let L_h : ℝ := K * Real.exp (K * (b - a)) * dist p.2 p₀.2
      have hL_h : 0 ≤ L_h := by positivity
      have hsub_lip : LipschitzWith L_h.toNNReal
          (fun z ↦ ODE.nonautFlow g a b p₀.2 z p.2 - z) := by
        refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
        rw [Real.coe_toNNReal _ hL_h, dist_eq_norm, dist_eq_norm]
        have hi (z : E) : IntervalIntegrable (fun s ↦ g s (ODE.nonautFlow g a b p₀.2 z s))
            volume p₀.2 p.2 :=
          ((hg_cont.comp_continuousOn (continuousOn_id.prodMk
            (ODE.continuousOn_nonautFlow p₀.2.2 hg_cont.continuousOn
              (fun r _ ↦ hg_lip' r) z))).mono (uIcc_subset_Icc p₀.2.2 p.2.2)).intervalIntegrable
        have hdiff_eq : (ODE.nonautFlow g a b p₀.2 z₁ p.2 - z₁) -
            (ODE.nonautFlow g a b p₀.2 z₂ p.2 - z₂) =
            ∫ s in (p₀.2 : ℝ)..(p.2 : ℝ),
              (g s (ODE.nonautFlow g a b p₀.2 z₁ s) - g s (ODE.nonautFlow g a b p₀.2 z₂ s)) := by
          rw [ODE.nonautFlow_eq_integral p₀.2.2 hg_cont.continuousOn (fun r _ ↦ hg_lip' r) z₁ p.2.2,
            ODE.nonautFlow_eq_integral p₀.2.2 hg_cont.continuousOn (fun r _ ↦ hg_lip' r) z₂ p.2.2,
            add_sub_cancel_left, add_sub_cancel_left, intervalIntegral.integral_sub (hi z₁) (hi z₂)]
        rw [hdiff_eq]
        have hbd : ∀ s ∈ uIoc (p₀.2 : ℝ) (p.2 : ℝ),
            ‖g s (ODE.nonautFlow g a b p₀.2 z₁ s) - g s (ODE.nonautFlow g a b p₀.2 z₂ s)‖ ≤
              K * Real.exp (K * (b - a)) * ‖z₁ - z₂‖ := fun s hs ↦ by
          have hs_ab := uIcc_subset_Icc p₀.2.2 p.2.2 (uIoc_subset_uIcc hs)
          have hd := ODE.dist_nonautFlow_self_le p₀.2.2 hs_ab hg_cont.continuousOn
            (fun r _ ↦ hg_lip' r) z₁ z₂
          rw [dist_eq_norm, dist_eq_norm] at hd
          have habs : |s - p₀.2| ≤ b - a := by
            rw [abs_le]; constructor <;> linarith [hs_ab.1, hs_ab.2, p₀.2.2.1, p₀.2.2.2]
          calc ‖g s (ODE.nonautFlow g a b p₀.2 z₁ s) - g s (ODE.nonautFlow g a b p₀.2 z₂ s)‖
            _ ≤ K * ‖ODE.nonautFlow g a b p₀.2 z₁ s - ODE.nonautFlow g a b p₀.2 z₂ s‖ :=
                hg_lip' s _ _
            _ ≤ K * (‖z₁ - z₂‖ * Real.exp (K * |s - p₀.2|)) :=
                mul_le_mul_of_nonneg_left hd hK_nn
            _ ≤ K * (‖z₁ - z₂‖ * Real.exp (K * (b - a))) := by gcongr
            _ = K * Real.exp (K * (b - a)) * ‖z₁ - z₂‖ := by ring
        calc ‖∫ s in (p₀.2 : ℝ)..(p.2 : ℝ), _‖
          _ ≤ (K * Real.exp (K * (b - a)) * ‖z₁ - z₂‖) * |(p.2 : ℝ) - (p₀.2 : ℝ)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ = L_h * ‖z₁ - z₂‖ := by
              dsimp only [L_h]; rw [Subtype.dist_eq, Real.dist_eq]; ring
      have hZ_norm : ‖Z - ContinuousLinearMap.id ℝ E‖ ≤ L_h := by
        have hfd_sub : Z - ContinuousLinearMap.id ℝ E =
            fderiv ℝ (fun z ↦ ODE.nonautFlow g a b p₀.2 z p.2 - z) z₀ :=
          ((nonautFlow_differentiable p₀.2.2 p.2.2 hg_smooth hg_iter hg_lip'
            z₀).hasFDerivAt.sub (hasFDerivAt_id z₀)).fderiv.symm
        rw [hfd_sub]
        simpa only [Real.coe_toNNReal _ hL_h] using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hsub_lip
      have hY_norm : ‖Y p₀.1 p₀.2‖ ≤ Real.exp (K * (b - a)) := by
        refine (ODE.norm_fderiv_nonautFlow_le ha p₀.2.2 hg_cont.continuousOn
          (fun r _ ↦ hg_lip' r) p₀.1).trans (Real.exp_le_exp.mpr ?_)
        have habs : |(p₀.2 : ℝ) - a| ≤ b - a := by
          rw [abs_le]; constructor <;> linarith [p₀.2.2.1, p₀.2.2.2, hab]
        exact mul_le_mul_of_nonneg_left habs hK_nn
      calc ‖Y p₀.1 p.2 - Y p₀.1 p₀.2‖
        _ = ‖(Z - ContinuousLinearMap.id ℝ E).comp (Y p₀.1 p₀.2)‖ := by
            rw [hY_comp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
        _ ≤ ‖Z - ContinuousLinearMap.id ℝ E‖ * ‖Y p₀.1 p₀.2‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ L_h * Real.exp (K * (b - a)) := mul_le_mul hZ_norm hY_norm (norm_nonneg _) hL_h
        _ = C_τ * dist p.2 p₀.2 := by
            dsimp only [L_h, C_τ]
            rw [show 2 * K * (b - a) = K * (b - a) + K * (b - a) by ring, Real.exp_add]
            ring
    have h2_lt : ‖Y p₀.1 p.2 - Y p₀.1 p₀.2‖ < ε / 2 := by
      calc ‖Y p₀.1 p.2 - Y p₀.1 p₀.2‖ ≤ C_τ * dist p.2 p₀.2 := h2
        _ ≤ (C_τ + 1) * dist p.2 p₀.2 := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (C_τ + 1) * (ε / (2 * (C_τ + 1))) := mul_lt_mul_of_pos_left hτ_dist (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : C_τ + 1 ≠ 0)]
    rw [dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Y p₀.1 p.2) _).trans_lt (by linarith)
  let back : ℝ × E → E := fun p ↦ ODE.nonautFlow g a b p.1 p.2 a
  have hback_cont : ContinuousOn back (Icc a b ×ˢ univ) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    let L_y := Real.exp (K * (b - a))
    obtain ⟨C_t, hC_t⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun τ ↦ g τ p.2)
      (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    let L_t := L_y * max C_t 0
    have hL_y : 0 < L_y := Real.exp_pos _
    have hL_t : 0 ≤ L_t := by positivity
    let δ := min (ε / (2 * L_y)) (ε / (2 * (L_t + 1)))
    refine ⟨δ, lt_min (by positivity) (by positivity), fun q hq hdist ↦ ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hdist
    have hq1 : |q.1 - p.1| < δ := (le_max_left _ _).trans_lt hdist
    have hq2 : ‖q.2 - p.2‖ < δ := (le_max_right _ _).trans_lt hdist
    have hstep1 : ‖back q - back (q.1, p.2)‖ ≤ L_y * ‖q.2 - p.2‖ := by
      have hd := ODE.dist_nonautFlow_self_le hq.1 ha hg_cont.continuousOn
        (fun r _ ↦ hg_lip' r) q.2 p.2
      rw [dist_eq_norm, dist_eq_norm] at hd
      have habs : |a - q.1| ≤ b - a := by
        rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2, ha.1, ha.2]
      calc ‖back q - back (q.1, p.2)‖
        _ ≤ ‖q.2 - p.2‖ * Real.exp (K * |a - q.1|) := hd
        _ ≤ ‖q.2 - p.2‖ * L_y := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hK_nn)) (norm_nonneg _)
        _ = L_y * ‖q.2 - p.2‖ := mul_comm _ _
    have hstep2 : ‖back (q.1, p.2) - back p‖ ≤ L_t * |q.1 - p.1| := by
      have hsub : Icc (min p.1 q.1) (max p.1 q.1) ⊆ Icc a b := fun r hr ↦
        ⟨(le_min hp.1.1 hq.1.1).trans hr.1, hr.2.trans (max_le hp.1.2 hq.1.2)⟩
      refine (convex_Icc (min p.1 q.1) (max p.1 q.1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u ↦ ODE.nonautFlow g a b u p.2 a)
        (f' := fun u ↦ fderiv ℝ (fun z ↦ ODE.nonautFlow g a b u z a) p.2 (-g u p.2))
        (fun u hu ↦ (ODE.hasDerivWithinAt_nonautFlow_initTime (hsub hu) ha hg_cont.continuousOn
          (fun τ _ ↦ hg_lip' τ)
          (nonautFlow_differentiable (hsub hu) ha hg_smooth hg_iter hg_lip' p.2)).mono hsub)
        (fun u hu ↦ ?_) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      have hu_mem := hsub hu
      have habs : |a - u| ≤ b - a := by
        rw [abs_le]; constructor <;> linarith [hu_mem.1, hu_mem.2, ha.1, ha.2]
      have hfd : ‖fderiv ℝ (fun z ↦ ODE.nonautFlow g a b u z a) p.2‖ ≤ L_y :=
        (ODE.norm_fderiv_nonautFlow_le hu_mem ha hg_cont.continuousOn
          (fun τ _ ↦ hg_lip' τ) p.2).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hK_nn))
      have hgu : ‖-g u p.2‖ ≤ max C_t 0 := by
        rw [norm_neg]; exact (hC_t u hu_mem).trans (le_max_left C_t 0)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hfd hgu (norm_nonneg _) hL_y.le)
    rw [dist_eq_norm]
    have hb1 : L_y * ‖q.2 - p.2‖ < ε / 2 := by
      have h1 := hq2.trans_le (min_le_left _ _)
      calc L_y * ‖q.2 - p.2‖ < L_y * (ε / (2 * L_y)) := mul_lt_mul_of_pos_left h1 hL_y
        _ = ε / 2 := by field_simp [hL_y.ne']
    have hb2 : L_t * |q.1 - p.1| < ε / 2 := by
      have h1 := hq1.trans_le (min_le_right _ _)
      calc L_t * |q.1 - p.1| ≤ (L_t + 1) * |q.1 - p.1| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L_t + 1) * (ε / (2 * (L_t + 1))) := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : L_t + 1 ≠ 0)]
    exact ((norm_sub_le_norm_sub_add_norm_sub _ (back (q.1, p.2)) _).trans
      (add_le_add hstep1 hstep2)).trans_lt (by linarith)
  have hflow_joint : ContinuousOn (fun q : (ℝ × E) × ℝ ↦ ODE.nonautFlow g a b q.1.1 q.1.2 q.2)
      ((Icc a b ×ˢ univ) ×ˢ Icc a b) := by
    have hcomp : ContinuousOn
        (fun q : (ℝ × E) × ℝ ↦ Φa (back q.1) (projIcc a b hab q.2))
        ((Icc a b ×ˢ univ) ×ˢ Icc a b) :=
      hΦa_eval.comp_continuousOn
        ((hback_cont.comp (continuousOn_fst (s := (Icc a b ×ˢ univ) ×ˢ Icc a b))
          fun _ hq ↦ hq.1).prodMk
          ((continuous_projIcc (h := hab)).comp continuous_snd).continuousOn)
    refine hcomp.congr fun q hq ↦ ?_
    dsimp only [Φa, ContinuousMap.coe_mk]
    rw [projIcc_of_mem hab hq.2]
    exact (ODE.nonautFlow_comp hq.1.1 ha hq.2 hg_cont.continuousOn (fun r _ ↦ hg_lip' r)
      q.1.2).symm
  let A_op : ℝ × E → (E →L[ℝ] E) := fun p ↦
    fderiv ℝ (fun u ↦ ODE.nonautFlow g a b a u p.1) (back p)
  have hA_cont : ContinuousOn A_op (Icc a b ×ˢ univ) := by
    have hcomp : ContinuousOn (fun p : ℝ × E ↦ Y (back p) (projIcc a b hab p.1))
        (Icc a b ×ˢ univ) :=
      hΦa_fderiv.comp_continuousOn
        (hback_cont.prodMk ((continuous_projIcc (h := hab)).comp continuous_fst).continuousOn)
    refine hcomp.congr fun p hp ↦ ?_
    dsimp only [Y, A_op]; rw [projIcc_of_mem hab hp.1]
  let B_op : ℝ × E → (E →L[ℝ] E) := fun p ↦
    fderiv ℝ (fun u ↦ ODE.nonautFlow g a b p.1 u a) p.2
  have hunit : ∀ p ∈ Icc a b ×ˢ (univ : Set E), ∃ u : (E →L[ℝ] E)ˣ,
      (u : E →L[ℝ] E) = A_op p ∧ (↑u⁻¹ : E →L[ℝ] E) = B_op p := by
    intro p hp
    have hdiff_back := nonautFlow_differentiable hp.1 ha hg_smooth hg_iter hg_lip' p.2
    have hdiff_fwd := nonautFlow_differentiable ha hp.1 hg_smooth hg_iter hg_lip' (back p)
    have hcomp1 : (fun z ↦ ODE.nonautFlow g a b a z p.1) ∘
        (fun z ↦ ODE.nonautFlow g a b p.1 z a) = id := by
      ext u; exact ODE.nonautFlow_inv hp.1 ha hg_cont.continuousOn (fun r _ ↦ hg_lip' r) u
    have hcomp2 : (fun z ↦ ODE.nonautFlow g a b p.1 z a) ∘
        (fun z ↦ ODE.nonautFlow g a b a z p.1) = id := by
      ext u; exact ODE.nonautFlow_inv ha hp.1 hg_cont.continuousOn (fun r _ ↦ hg_lip' r) u
    have h1 : A_op p * B_op p = 1 := by
      have hc := (hdiff_fwd.hasFDerivAt.comp p.2 hdiff_back.hasFDerivAt).fderiv
      rw [hcomp1, fderiv_id] at hc; exact hc.symm
    have h2 : B_op p * A_op p = 1 := by
      have hback_eq : ODE.nonautFlow g a b a (back p) p.1 = p.2 :=
        ODE.nonautFlow_inv hp.1 ha hg_cont.continuousOn (fun r _ ↦ hg_lip' r) p.2
      have hdiff_back' : DifferentiableAt ℝ (fun z ↦ ODE.nonautFlow g a b p.1 z a)
          (ODE.nonautFlow g a b a (back p) p.1) := by
        rw [hback_eq]; exact hdiff_back
      have hc := (hdiff_back'.hasFDerivAt.comp (back p) hdiff_fwd.hasFDerivAt).fderiv
      rw [hcomp2, fderiv_id] at hc
      have hc' : fderiv ℝ (fun z ↦ ODE.nonautFlow g a b p.1 z a)
          (ODE.nonautFlow g a b a (back p) p.1) = B_op p := by
        rw [hback_eq]
      rw [hc'] at hc
      exact hc.symm
    exact ⟨⟨A_op p, B_op p, h1, h2⟩, rfl, rfl⟩
  have hB_cont : ContinuousOn B_op (Icc a b ×ˢ univ) := by
    refine ContinuousOn.congr (f := fun p ↦ Ring.inverse (A_op p)) ?_ fun p hp ↦ ?_
    · intro p hp
      obtain ⟨u, huA, _⟩ := hunit p hp
      have hinv : ContinuousAt Ring.inverse (A_op p) :=
        huA ▸ NormedRing.inverse_continuousAt u
      exact hinv.comp_continuousWithinAt (hA_cont p hp)
    · obtain ⟨u, huA, huB⟩ := hunit p hp
      dsimp only; rw [← huB, ← huA, Ring.inverse_unit]
  have hfderiv_joint : ContinuousOn (fun q : (ℝ × E) × ℝ ↦
      fderiv ℝ (fun z ↦ ODE.nonautFlow g a b q.1.1 z q.2) q.1.2)
      ((Icc a b ×ˢ univ) ×ˢ Icc a b) := by
    have hY_back : ContinuousOn
        (fun q : (ℝ × E) × ℝ ↦ Y (back q.1) (projIcc a b hab q.2))
        ((Icc a b ×ˢ univ) ×ˢ Icc a b) :=
      hΦa_fderiv.comp_continuousOn
        ((hback_cont.comp (continuousOn_fst (s := (Icc a b ×ˢ univ) ×ˢ Icc a b))
          fun _ hq ↦ hq.1).prodMk
          ((continuous_projIcc (h := hab)).comp continuous_snd).continuousOn)
    have hprod := hY_back.clm_comp (hB_cont.comp
      (continuousOn_fst (s := (Icc a b ×ˢ univ) ×ˢ Icc a b)) fun _ hq ↦ hq.1)
    refine hprod.congr fun q hq ↦ ?_
    dsimp only [Y, B_op]
    rw [projIcc_of_mem hab hq.2]
    have hcomp : (fun z ↦ ODE.nonautFlow g a b q.1.1 z q.2) =
        (fun u ↦ ODE.nonautFlow g a b a u q.2) ∘ (fun z ↦ ODE.nonautFlow g a b q.1.1 z a) := by
      ext z
      exact (ODE.nonautFlow_comp hq.1.1 ha hq.2 hg_cont.continuousOn
        (fun r _ ↦ hg_lip' r) z).symm
    rw [hcomp]
    exact ((nonautFlow_differentiable ha hq.2 hg_smooth hg_iter hg_lip'
      (back q.1)).hasFDerivAt.comp q.1.2
      (nonautFlow_differentiable hq.1.1 ha hg_smooth hg_iter hg_lip' q.1.2).hasFDerivAt).fderiv
  exact ⟨hflow_joint, hfderiv_joint⟩

private lemma converseLyap_hasFDerivAt {g : ℝ → E → E} {a b M_J T t : ℝ}
    (hT : 0 < T) (hta : a < t) (htb : t + T < b)
    (hg_smooth : ∀ s, ContDiff ℝ 1 (g s))
    (hg_iter : ∀ k : ℕ, k ≤ 1 → Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2))
    (hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖) (y : E) :
    HasFDerivAt (fun z ↦ converseLyap g T t z)
      (∫ τ in t..(t + T), 2 • (innerSL ℝ (ODE.nonautFlow g a b t y τ)).comp
        (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y)) y := by
  have hab : a ≤ b := by linarith
  have hg_cont := continuous_uncurry_of_iter0 (hg_iter 0 (by simp))
  obtain ⟨hflow_joint, hfderiv_joint⟩ := continuousOn_flow_and_fderiv hab hg_smooth hg_iter hg_lip
  have ht_mem : t ∈ Icc a b := ⟨hta.le, by linarith⟩
  have hsub_τ : [[t, t + T]] ⊆ Icc a b := by
    rw [uIcc_of_le (by linarith)]
    exact fun τ hτ ↦ ⟨hta.le.trans hτ.1, hτ.2.trans htb.le⟩
  let f : E → ℝ → ℝ := fun z τ ↦ ‖ODE.nonautFlow g a b t z τ‖ ^ 2
  have hmap_z : ContinuousOn (fun p : E × ℝ ↦ ((t, p.1), p.2)) (univ ×ˢ [[t, t + T]]) :=
    ((continuousOn_const (c := t) (s := univ ×ˢ [[t, t + T]])).prodMk
      (continuousOn_fst (s := univ ×ˢ [[t, t + T]]))).prodMk
      (continuousOn_snd (s := univ ×ˢ [[t, t + T]]))
  have hf_cont : ContinuousOn f.uncurry (univ ×ˢ [[t, t + T]]) := by
    have hc : ContinuousOn (fun p : E × ℝ ↦ ODE.nonautFlow g a b t p.1 p.2)
        (univ ×ˢ [[t, t + T]]) :=
      hflow_joint.comp hmap_z fun _ hp ↦ ⟨⟨ht_mem, mem_univ _⟩, hsub_τ hp.2⟩
    exact (hc.norm).pow 2
  have hf_hasFDeriv : ∀ τ ∈ [[t, t + T]], ∀ z,
      HasFDerivAt (fun w ↦ f w τ)
        (2 • (innerSL ℝ (ODE.nonautFlow g a b t z τ)).comp
          (fderiv ℝ (fun w ↦ ODE.nonautFlow g a b t w τ) z)) z := fun τ hτ z ↦
    (hasFDerivAt_norm_sq_hilbert _).comp z
      ((nonautFlow_differentiable ht_mem (hsub_τ hτ) hg_smooth hg_iter hg_lip z).hasFDerivAt)
  have hf_fderiv_cont : ContinuousOn
      (fun p : E × ℝ ↦ fderiv ℝ (fun w ↦ f w p.2) p.1) (univ ×ˢ [[t, t + T]]) := by
    have htarget : ContinuousOn (fun p : E × ℝ ↦
        2 • (innerSL ℝ (ODE.nonautFlow g a b t p.1 p.2)).comp
          (fderiv ℝ (fun w ↦ ODE.nonautFlow g a b t w p.2) p.1)) (univ ×ˢ [[t, t + T]]) := by
      have hc1 : ContinuousOn (fun p : E × ℝ ↦ innerSL ℝ (ODE.nonautFlow g a b t p.1 p.2))
          (univ ×ˢ [[t, t + T]]) :=
        (innerSL ℝ).continuous.comp_continuousOn <|
          hflow_joint.comp hmap_z fun _ hp ↦ ⟨⟨ht_mem, mem_univ _⟩, hsub_τ hp.2⟩
      have hc2 : ContinuousOn (fun p : E × ℝ ↦
          fderiv ℝ (fun w ↦ ODE.nonautFlow g a b t w p.2) p.1) (univ ×ˢ [[t, t + T]]) :=
        hfderiv_joint.comp hmap_z fun _ hp ↦ ⟨⟨ht_mem, mem_univ _⟩, hsub_τ hp.2⟩
      exact ContinuousOn.const_smul (hc1.clm_comp hc2) 2
    exact htarget.congr fun p hp ↦ (hf_hasFDeriv p.2 hp.2 p.1).fderiv
  have hderiv_int := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (x₀ := y) univ_mem hf_cont
    (fun τ hτ z _ ↦ (hf_hasFDeriv τ hτ z).differentiableAt.differentiableWithinAt)
    hf_fderiv_cont
  have hcongr_fn : (fun z ↦ ∫ τ in t..(t + T), f z τ) = fun z ↦ converseLyap g T t z := by
    ext z; exact (converseLyap_eq_local g hT hta.le htb.le hg_cont hg_lip z).symm
  rw [hcongr_fn] at hderiv_int
  exact hderiv_int.congr_fderiv
    (intervalIntegral.integral_congr fun τ hτ ↦ (hf_hasFDeriv τ hτ y).fderiv)

private lemma converseLyap_spatial_deriv {g : ℝ → E → E} {a b M_J K_0 α_0 T t : ℝ}
    (hMJ : 0 < M_J) (hK0 : 0 < K_0) (hα0 : 0 < α_0) (hT : 0 < T)
    (ht0 : 0 ≤ t) (hta : a < t) (htb : t + T < b)
    (hg_smooth : ∀ s, ContDiff ℝ 1 (g s))
    (hg_iter : ∀ k : ℕ, k ≤ 1 → Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2))
    (hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖)
    (hg_exp : ∀ t₀ ≥ 0, ∀ x₀, ∀ s ≥ t₀,
      ‖ODE.nonautFlowGlobal g t₀ x₀ s‖ ≤ K_0 * ‖x₀‖ * Real.exp (-α_0 * (s - t₀)))
    (y : E) :
    HasFDerivAt (fun z ↦ converseLyap g T t z)
      (∫ τ in t..(t + T), 2 • (innerSL ℝ (ODE.nonautFlow g a b t y τ)).comp
        (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y)) y ∧
    ‖fderiv ℝ (fun z ↦ converseLyap g T t z) y‖ ≤
      (2 * T * K_0 * Real.exp (M_J * T)) * ‖y‖ := by
  have hg_cont := continuous_uncurry_of_iter0 (hg_iter 0 (by simp))
  have ht_mem : t ∈ Icc a b := ⟨hta.le, by linarith⟩
  have hderiv_y := converseLyap_hasFDerivAt hT hta htb hg_smooth hg_iter hg_lip y
  refine ⟨hderiv_y, ?_⟩
  rw [hderiv_y.fderiv]
  have hbound : ∀ τ ∈ uIoc t (t + T),
      ‖2 • (innerSL ℝ (ODE.nonautFlow g a b t y τ)).comp
        (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y)‖ ≤
      2 * K_0 * Real.exp (M_J * T) * ‖y‖ := by
    intro τ hτ
    rw [uIoc_of_le (by linarith)] at hτ
    have hτ_icc : τ ∈ Icc t (t + T) := ⟨hτ.1.le, hτ.2⟩
    have hτ_ab : τ ∈ Icc a b := ⟨hta.le.trans hτ_icc.1, hτ_icc.2.trans htb.le⟩
    have hφ_le : ‖ODE.nonautFlow g a b t y τ‖ ≤ K_0 * ‖y‖ := by
      rw [← ODE.nonautFlowGlobal_eq_nonautFlow ht_mem hτ_ab hg_cont.continuousOn
        (fun r _ ↦ hg_lip r) y]
      refine (hg_exp t ht0 y τ hτ_icc.1).trans ?_
      have hexp1 : Real.exp (-α_0 * (τ - t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hτ_icc.1])
      calc K_0 * ‖y‖ * Real.exp (-α_0 * (τ - t))
        _ ≤ K_0 * ‖y‖ * 1 := by gcongr
        _ = K_0 * ‖y‖ := mul_one _
    have hfd_le : ‖fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y‖ ≤ Real.exp (M_J * T) := by
      refine (ODE.norm_fderiv_nonautFlow_le ht_mem hτ_ab hg_cont.continuousOn
        (fun r _ ↦ hg_lip r) y).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg (sub_nonneg.mpr hτ_icc.1)]
      nlinarith [hτ_icc.2]
    calc ‖2 • (innerSL ℝ (ODE.nonautFlow g a b t y τ)).comp
            (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y)‖
      _ ≤ 2 * ‖(innerSL ℝ (ODE.nonautFlow g a b t y τ)).comp
            (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y)‖ := by
          rw [two_nsmul]; exact (norm_add_le _ _).trans_eq (two_mul _).symm
      _ ≤ 2 * (‖innerSL ℝ (ODE.nonautFlow g a b t y τ)‖ *
            ‖fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
      _ ≤ 2 * ((K_0 * ‖y‖) * Real.exp (M_J * T)) := by
          gcongr; exact (norm_innerSL_le_self _).trans hφ_le
      _ = 2 * K_0 * Real.exp (M_J * T) * ‖y‖ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_pos (by linarith)] at hint
  calc ‖∫ τ in t..(t + T), 2 • (innerSL ℝ (ODE.nonautFlow g a b t y τ)).comp
          (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y)‖
    _ ≤ (2 * K_0 * Real.exp (M_J * T) * ‖y‖) * ((t + T) - t) := hint
    _ = 2 * T * K_0 * Real.exp (M_J * T) * ‖y‖ := by ring

private lemma converseLyap_time_deriv_and_dissipation {g : ℝ → E → E}
    {a b M_J K_0 α_0 T t : ℝ}
    (hMJ : 0 < M_J) (hK0 : 0 < K_0) (hα0 : 0 < α_0) (hT : 0 < T)
    (hT_decay : K_0 ^ 2 * Real.exp (-2 * α_0 * T) ≤ 1 / 2)
    (ht0 : 0 ≤ t) (hta : a < t) (htb : t + T < b)
    (hg_smooth : ∀ s, ContDiff ℝ 1 (g s))
    (hg_iter : ∀ k : ℕ, k ≤ 1 → Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2))
    (hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖)
    (hg_exp : ∀ t₀ ≥ 0, ∀ x₀, ∀ s ≥ t₀,
      ‖ODE.nonautFlowGlobal g t₀ x₀ s‖ ≤ K_0 * ‖x₀‖ * Real.exp (-α_0 * (s - t₀)))
    (y : E) :
    ∃ dtV : ℝ,
      HasDerivAt (fun u ↦ converseLyap g T u y) dtV t ∧
      dtV + fderiv ℝ (fun z ↦ converseLyap g T t z) y (g t y) ≤ -(1 / 2) * ‖y‖ ^ 2 := by
  have hab : a ≤ b := by linarith
  have hg_cont := continuous_uncurry_of_iter0 (hg_iter 0 (by simp))
  obtain ⟨hflow_joint, hfderiv_joint⟩ := continuousOn_flow_and_fderiv hab hg_smooth hg_iter hg_lip
  let Φ : ℝ → ℝ → ℝ := fun u τ ↦ ‖ODE.nonautFlow g a b u y τ‖ ^ 2
  let dPhi : ℝ → ℝ → ℝ := fun u τ ↦
    2 * ⟪ODE.nonautFlow g a b u y τ,
      fderiv ℝ (fun z ↦ ODE.nonautFlow g a b u z τ) y (-g u y)⟫
  let dtV : ℝ := -(‖y‖ ^ 2) + ‖ODE.nonautFlow g a b t y (t + T)‖ ^ 2 +
    ∫ τ in t..(t + T), dPhi t τ
  have hΦ_joint : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc a b ×ˢ Icc a b) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ ODE.nonautFlow g a b p.1 y p.2)
        (Icc a b ×ˢ Icc a b) :=
      hflow_joint.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
        fun _ hp ↦ ⟨⟨hp.1, mem_univ _⟩, hp.2⟩
    exact (hc.norm).pow 2
  have hdPhi_joint : ContinuousOn (fun p : ℝ × ℝ ↦ dPhi p.1 p.2) (Icc a b ×ˢ Icc a b) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ ODE.nonautFlow g a b p.1 y p.2)
        (Icc a b ×ˢ Icc a b) :=
      hflow_joint.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
        fun _ hp ↦ ⟨⟨hp.1, mem_univ _⟩, hp.2⟩
    have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦
        fderiv ℝ (fun z ↦ ODE.nonautFlow g a b p.1 z p.2) y) (Icc a b ×ˢ Icc a b) :=
      hfderiv_joint.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
        fun _ hp ↦ ⟨⟨hp.1, mem_univ _⟩, hp.2⟩
    have hc3 : ContinuousOn (fun p : ℝ × ℝ ↦ -g p.1 y) (Icc a b ×ˢ Icc a b) :=
      ((hg_cont.comp (continuous_fst.prodMk continuous_const)).neg).continuousOn
    exact continuousOn_const.mul (hc1.inner (hc2.clm_apply hc3))
  have hΦ_diff : ∀ u ∈ Ioo a (b - T), ∀ τ ∈ Icc a b,
      HasDerivAt (fun r ↦ Φ r τ) (dPhi u τ) u := by
    intro u hu τ hτ
    have hu_ab : u ∈ Icc a b := ⟨hu.1.le, by linarith [hu.2]⟩
    have hdiff_y := nonautFlow_differentiable hu_ab hτ hg_smooth hg_iter hg_lip y
    have hinit := (ODE.hasDerivWithinAt_nonautFlow_initTime hu_ab hτ hg_cont.continuousOn
      (fun r _ ↦ hg_lip r) hdiff_y).hasDerivAt (Icc_mem_nhds hu.1 (by linarith [hu.2]))
    have hsq := ((hasFDerivAt_norm_sq_hilbert (ODE.nonautFlow g a b u y τ)).comp_hasDerivAt u hinit)
    refine hsq.congr_deriv ?_
    simp [dPhi, two_smul, two_mul]
  obtain ⟨M_dom, hM_dom⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hdPhi_joint
  have hsub_τ : [[t, t + T]] ⊆ Icc a b := by
    rw [uIcc_of_le (by linarith)]
    exact fun τ hτ ↦ ⟨hta.le.trans hτ.1, hτ.2.trans htb.le⟩
  have hsub_u : Ioo a (b - T) ⊆ Icc a b := fun u hu ↦ ⟨hu.1.le, by linarith [hu.2]⟩
  have hdom_int : HasDerivAt (fun u ↦ ∫ τ in t..(t + T), Φ u τ)
      (∫ τ in t..(t + T), dPhi t τ) t := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (x₀ := t) (s := Ioo a (b - T)) (Ioo_mem_nhds hta (by linarith))
      (Filter.eventually_of_mem (Ioo_mem_nhds hta (by linarith)) fun u hu ↦
        (hΦ_joint.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hsub_u hu, hsub_τ (uIoc_subset_uIcc hτ)⟩).aestronglyMeasurable
          measurableSet_uIoc)
      ((hΦ_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨⟨hta.le, by linarith⟩, hsub_τ hτ⟩).intervalIntegrable)
      ((hdPhi_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨⟨hta.le, by linarith⟩,
          hsub_τ (uIoc_subset_uIcc hτ)⟩).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun τ hτ u hu ↦
        hM_dom (u, τ) ⟨hsub_u hu, hsub_τ (uIoc_subset_uIcc hτ)⟩)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun τ hτ u hu ↦
        hΦ_diff u hu τ (hsub_τ (uIoc_subset_uIcc hτ)))).2
  have hΦt_cont : Continuous (fun τ ↦ Φ (projIcc a b hab t) (projIcc a b hab τ)) :=
    (hΦ_joint.comp_continuous
      (continuous_const.prodMk (continuous_subtype_val.comp (continuous_projIcc (h := hab))))
      fun τ ↦ ⟨(projIcc a b hab t).2, (projIcc a b hab τ).2⟩)
  have ht_mem : t ∈ Icc a b := ⟨hta.le, by linarith⟩
  have htT_mem : t + T ∈ Icc a b := ⟨by linarith, htb.le⟩
  have hftc_low : HasDerivAt (fun u ↦ ∫ τ in u..(t + T), Φ t τ) (-(‖y‖ ^ 2)) t := by
    have h1 := ((hΦt_cont.integral_hasStrictDerivAt (t + T) t).hasDerivAt).neg
    have hcongr : (fun u ↦ ∫ τ in u..(t + T), Φ t τ) =ᶠ[𝓝 t]
        (-fun u ↦ ∫ τ in (t + T)..u, Φ (projIcc a b hab t) (projIcc a b hab τ)) := by
      filter_upwards [Icc_mem_nhds hta (by linarith : t < b)] with u hu
      dsimp only [Pi.neg_apply]
      rw [intervalIntegral.integral_symm u (t + T), neg_neg]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ_ab := uIcc_subset_Icc hu htT_mem hτ
      simp only [projIcc_of_mem hab ht_mem, projIcc_of_mem hab hτ_ab]
    have hval : -(Φ (projIcc a b hab t) (projIcc a b hab t)) = -(‖y‖ ^ 2) := by
      simp [Φ, projIcc_of_mem hab ht_mem, ODE.nonautFlow_init g ht_mem y]
    rw [hval] at h1
    exact h1.congr_of_eventuallyEq hcongr
  have hftc_up : HasDerivAt (fun u ↦ ∫ τ in t..(u + T), Φ t τ)
      (‖ODE.nonautFlow g a b t y (t + T)‖ ^ 2) t := by
    have h1 := (hΦt_cont.integral_hasStrictDerivAt t (t + T)).hasDerivAt.comp t
      ((hasDerivAt_id t).add_const T)
    have hcongr : (fun u ↦ ∫ τ in t..(u + T), Φ t τ) =ᶠ[𝓝 t]
        ((fun u ↦ ∫ τ in t..u, Φ (projIcc a b hab t) (projIcc a b hab τ)) ∘
          fun x ↦ id x + T) := by
      filter_upwards [Icc_mem_nhds (by linarith : a - T < t) (by linarith : t < b - T)] with u hu
      have huT : u + T ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      dsimp only [Function.comp_apply, id_eq]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ_ab := uIcc_subset_Icc ht_mem huT hτ
      simp only [projIcc_of_mem hab ht_mem, projIcc_of_mem hab hτ_ab]
    have hval : Φ (projIcc a b hab t) (projIcc a b hab (t + T)) * 1 =
        ‖ODE.nonautFlow g a b t y (t + T)‖ ^ 2 := by
      simp [Φ, projIcc_of_mem hab ht_mem, projIcc_of_mem hab htT_mem]
    rw [hval] at h1
    exact h1.congr_of_eventuallyEq hcongr
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_joint
  rw [Metric.uniformContinuousOn_iff] at hunif
  have hrem_up : HasDerivAt (fun u ↦ ∫ τ in (t + T)..(u + T), (Φ u τ - Φ t τ)) 0 t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hδ_bound⟩ := hunif c hc
    filter_upwards [Icc_mem_nhds hta (by linarith : t < b - T),
      Metric.ball_mem_nhds t hδ] with u hu hu_ball
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero, Real.norm_eq_abs]
    have hu_ab : u ∈ Icc a b := ⟨hu.1, by linarith [hu.2]⟩
    have huT_ab : u + T ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hle : ∀ τ ∈ uIoc (t + T) (u + T), ‖Φ u τ - Φ t τ‖ ≤ c := fun τ hτ ↦ by
      have hτ_ab := uIcc_subset_Icc htT_mem huT_ab (uIoc_subset_uIcc hτ)
      have hp_dist : dist (u, τ) (t, τ) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using hu_ball
      exact (hδ_bound (u, τ) ⟨hu_ab, hτ_ab⟩ (t, τ) ⟨ht_mem, hτ_ab⟩ hp_dist).le
    calc ‖∫ τ in (t + T)..(u + T), (Φ u τ - Φ t τ)‖
      _ ≤ c * |(u + T) - (t + T)| := intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = c * |u - t| := by ring_nf
  have hrem_low : HasDerivAt (fun u ↦ ∫ τ in t..u, (Φ u τ - Φ t τ)) 0 t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hδ_bound⟩ := hunif c hc
    filter_upwards [Icc_mem_nhds hta (by linarith : t < b - T),
      Metric.ball_mem_nhds t hδ] with u hu hu_ball
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero, Real.norm_eq_abs]
    have hu_ab : u ∈ Icc a b := ⟨hu.1, by linarith [hu.2]⟩
    have hle : ∀ τ ∈ uIoc t u, ‖Φ u τ - Φ t τ‖ ≤ c := fun τ hτ ↦ by
      have hτ_ab := uIcc_subset_Icc ht_mem hu_ab (uIoc_subset_uIcc hτ)
      have hp_dist : dist (u, τ) (t, τ) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using hu_ball
      exact (hδ_bound (u, τ) ⟨hu_ab, hτ_ab⟩ (t, τ) ⟨ht_mem, hτ_ab⟩ hp_dist).le
    exact intervalIntegral.norm_integral_le_of_norm_le_const hle
  have htot := (((hftc_low.add hftc_up).add hdom_int).add (hrem_up.sub hrem_low)).sub
    (hasDerivAt_const t (2 * ∫ τ in t..(t + T), Φ t τ))
  have hcongr_V : ∀ᶠ u in 𝓝 t,
      converseLyap g T u y =
      ((((∫ τ in u..(t + T), Φ t τ) + (∫ τ in t..(u + T), Φ t τ)) +
        (∫ τ in t..(t + T), Φ u τ)) +
        ((∫ τ in (t + T)..(u + T), (Φ u τ - Φ t τ)) - (∫ τ in t..u, (Φ u τ - Φ t τ)))) -
        2 * ∫ τ in t..(t + T), Φ t τ := by
    filter_upwards [Icc_mem_nhds hta (by linarith : t < b - T)] with u hu
    have hu_ab : u ∈ Icc a b := ⟨hu.1, by linarith [hu.2]⟩
    have huT_ab : u + T ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hi1 : IntervalIntegrable (Φ u) volume a b :=
      ((hΦ_joint.comp ((continuousOn_const (s := Icc a b)).prodMk
        (continuousOn_id (s := Icc a b)))
        fun τ hτ ↦ ⟨hu_ab, hτ⟩).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    have hi2 : IntervalIntegrable (Φ t) volume a b :=
      ((hΦ_joint.comp ((continuousOn_const (s := Icc a b)).prodMk
        (continuousOn_id (s := Icc a b)))
        fun τ hτ ↦ ⟨ht_mem, hτ⟩).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    rw [converseLyap_eq_local g hT hu.1 (by linarith [hu.2]) hg_cont hg_lip y]
    change ∫ τ in u..(u + T), Φ u τ = _
    have hsplit1 : ∫ τ in t..(u + T), Φ u τ =
        (∫ τ in t..(t + T), Φ u τ) + ∫ τ in (t + T)..(u + T), Φ u τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hi1.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc ht_mem htT_mem))
        (hi1.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc htT_mem huT_ab))).symm
    have hsplit2 : ∫ τ in t..(u + T), Φ u τ =
        (∫ τ in t..u, Φ u τ) + ∫ τ in u..(u + T), Φ u τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hi1.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc ht_mem hu_ab))
        (hi1.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc hu_ab huT_ab))).symm
    have hsplit3 : ∫ τ in u..(t + T), Φ t τ =
        (∫ τ in u..t, Φ t τ) + ∫ τ in t..(t + T), Φ t τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hi2.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc hu_ab ht_mem))
        (hi2.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc ht_mem htT_mem))).symm
    have hsplit4 : ∫ τ in t..(u + T), Φ t τ =
        (∫ τ in t..(t + T), Φ t τ) + ∫ τ in (t + T)..(u + T), Φ t τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hi2.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc ht_mem htT_mem))
        (hi2.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc htT_mem huT_ab))).symm
    rw [intervalIntegral.integral_sub
        (hi1.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc htT_mem huT_ab))
        (hi2.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc htT_mem huT_ab)),
      intervalIntegral.integral_sub
        (hi1.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc ht_mem hu_ab))
        (hi2.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc ht_mem hu_ab))]
    rw [intervalIntegral.integral_symm t u] at hsplit3
    linarith
  have hderiv_t : HasDerivAt (fun u ↦ converseLyap g T u y) dtV t := by
    refine (htot.congr_of_eventuallyEq hcongr_V).congr_deriv ?_
    dsimp only [dtV]; ring
  refine ⟨dtV, hderiv_t, ?_⟩
  obtain ⟨hfderiv_y, _⟩ := converseLyap_spatial_deriv hMJ hK0 hα0 hT ht0 hta htb
    hg_smooth hg_iter hg_lip hg_exp y
  rw [hfderiv_y.fderiv]
  have h_eval_int : (∫ τ in t..(t + T), 2 • (innerSL ℝ (ODE.nonautFlow g a b t y τ)).comp
      (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y)) (g t y) =
      ∫ τ in t..(t + T), 2 * ⟪ODE.nonautFlow g a b t y τ,
        fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y (g t y)⟫ := by
    have hint_clm : IntervalIntegrable (fun τ ↦ 2 • (innerSL ℝ (ODE.nonautFlow g a b t y τ)).comp
        (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y)) volume t (t + T) := by
      have hgmap : ContinuousOn (fun τ ↦ ((t, y), τ)) [[t, t + T]] :=
        (continuousOn_const (c := (t, y)) (s := [[t, t + T]])).prodMk
          (continuousOn_id (s := [[t, t + T]]))
      have hc1 : ContinuousOn (fun τ ↦ innerSL ℝ (ODE.nonautFlow g a b t y τ)) [[t, t + T]] :=
        (innerSL ℝ).continuous.comp_continuousOn <|
          hflow_joint.comp hgmap fun _ hτ ↦ ⟨⟨ht_mem, mem_univ _⟩, hsub_τ hτ⟩
      have hc2 : ContinuousOn (fun τ ↦
          fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y) [[t, t + T]] :=
        hfderiv_joint.comp hgmap fun _ hτ ↦ ⟨⟨ht_mem, mem_univ _⟩, hsub_τ hτ⟩
      exact (ContinuousOn.const_smul (hc1.clm_comp hc2) 2).intervalIntegrable
    rw [ContinuousLinearMap.intervalIntegral_apply hint_clm]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [two_smul, two_mul]
  rw [h_eval_int]
  have hcancel : (∫ τ in t..(t + T), dPhi t τ) +
      ∫ τ in t..(t + T), 2 * ⟪ODE.nonautFlow g a b t y τ,
        fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y (g t y)⟫ = 0 := by
    have hiA : IntervalIntegrable (dPhi t) volume t (t + T) :=
      (hdPhi_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨ht_mem, hsub_τ hτ⟩).intervalIntegrable
    have hiB : IntervalIntegrable (fun τ ↦ 2 * ⟪ODE.nonautFlow g a b t y τ,
        fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y (g t y)⟫) volume t (t + T) := by
      have heq : (fun τ ↦ 2 * ⟪ODE.nonautFlow g a b t y τ,
          fderiv ℝ (fun z ↦ ODE.nonautFlow g a b t z τ) y (g t y)⟫) = fun τ ↦ -dPhi t τ := by
        ext τ; dsimp only [dPhi]; rw [map_neg, inner_neg_right]; ring
      rw [heq]; exact hiA.neg
    rw [← intervalIntegral.integral_add hiA hiB]
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun τ _ ↦ ?_)
    dsimp only [dPhi]; rw [map_neg, inner_neg_right]; ring
  have htermT : ‖ODE.nonautFlow g a b t y (t + T)‖ ^ 2 ≤ (1 / 2) * ‖y‖ ^ 2 := by
    rw [← ODE.nonautFlowGlobal_eq_nonautFlow ht_mem htT_mem hg_cont.continuousOn
      (fun r _ ↦ hg_lip r) y]
    have h1 := hg_exp t ht0 y (t + T) (by linarith)
    rw [add_sub_cancel_left] at h1
    calc ‖ODE.nonautFlowGlobal g t y (t + T)‖ ^ 2
      _ ≤ (K_0 * ‖y‖ * Real.exp (-α_0 * T)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (K_0 ^ 2 * Real.exp (-2 * α_0 * T)) * ‖y‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
            show (2 : ℝ) * (-α_0 * T) = -2 * α_0 * T by ring]
          ring
      _ ≤ (1 / 2) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hT_decay (sq_nonneg _)
  dsimp only [dtV]
  linarith

/-- Right-hand trajectory derivative inequality for `converseLyap` along perturbed solutions
`ẋ = g(t, x) + κ(t, x)`. -/
theorem converseLyap_traj_deriv {g κ : ℝ → E → E}
    {M_J K_0 α_0 T t₀ t : ℝ}
    (hMJ : 0 < M_J) (hK0 : 0 < K_0) (hα0 : 0 < α_0) (hT : 0 < T)
    (hT_decay : K_0 ^ 2 * Real.exp (-2 * α_0 * T) ≤ 1 / 2)
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (hg_smooth : ∀ s, ContDiff ℝ 1 (g s))
    (hg_iter : ∀ k : ℕ, k ≤ 1 → Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2))
    (hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖)
    (hg_exp : ∀ t₀ ≥ 0, ∀ x₀, ∀ s ≥ t₀,
      ‖ODE.nonautFlowGlobal g t₀ x₀ s‖ ≤ K_0 * ‖x₀‖ * Real.exp (-α_0 * (s - t₀)))
    {x : ℝ → E}
    (hx_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt x (g s (x s) + κ s (x s)) (Ici t₀) s) :
    ∃ v' : ℝ,
      HasDerivWithinAt (fun s ↦ converseLyap g T s (x s)) v' (Ici t₀) t ∧
      v' ≤ -(1 / 2) * ‖x t‖ ^ 2 + (2 * T * K_0 * Real.exp (M_J * T)) * ‖x t‖ * ‖κ t (x t)‖ := by
  let a : ℝ := -1
  let b : ℝ := t + T + 2
  have hta : a < t := by linarith
  have htb : t + T < b := by linarith
  have hab : a ≤ b := by linarith
  obtain ⟨hflow_joint, hfderiv_joint⟩ := continuousOn_flow_and_fderiv hab hg_smooth hg_iter hg_lip
  obtain ⟨dtV, hdtV_deriv, hdiss⟩ := converseLyap_time_deriv_and_dissipation
    hMJ hK0 hα0 hT hT_decay (ht₀.trans ht) hta htb hg_smooth hg_iter hg_lip hg_exp (x t)
  obtain ⟨hfderiv_xt, hfd_norm⟩ := converseLyap_spatial_deriv
    hMJ hK0 hα0 hT (ht₀.trans ht) hta htb hg_smooth hg_iter hg_lip hg_exp (x t)
  let L_x : E →L[ℝ] ℝ := fderiv ℝ (fun z ↦ converseLyap g T t z) (x t)
  have hspatial : HasDerivWithinAt (fun s ↦ converseLyap g T t (x s))
      (L_x (g t (x t) + κ t (x t))) (Ici t₀) t := by
    have hL : L_x = _ := hfderiv_xt.fderiv
    rw [hL]
    exact hfderiv_xt.comp_hasDerivWithinAt t (hx_deriv t ht)
  have htime : HasDerivWithinAt (fun s ↦ converseLyap g T s (x t)) dtV (Ici t₀) t :=
    hdtV_deriv.hasDerivWithinAt
  have hcross : HasDerivWithinAt
      (fun s ↦ converseLyap g T s (x s) - converseLyap g T t (x s) -
        converseLyap g T s (x t) + converseLyap g T t (x t)) 0 (Ici t₀) t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hfd_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun z ↦ converseLyap g T p.1 z) p.2)
        (Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ univ) := by
      have hsub_u : ∀ u ∈ Ioo (t - 1 / 2) (t + 1 / 2), a < u ∧ u + T < b := fun u hu ↦
        ⟨by linarith [hu.1, ht₀.trans ht], by linarith [hu.2]⟩
      have hfd_eq : ∀ p ∈ Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ (univ : Set E),
          fderiv ℝ (fun z ↦ converseLyap g T p.1 z) p.2 =
            ∫ τ in (0 : ℝ)..T, 2 • (innerSL ℝ (ODE.nonautFlow g a b p.1 p.2 (p.1 + τ))).comp
              (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b p.1 z (p.1 + τ)) p.2) := by
        intro p hp
        have hf_p := converseLyap_hasFDerivAt hT
          (hsub_u p.1 hp.1).1 (hsub_u p.1 hp.1).2 hg_smooth hg_iter hg_lip p.2
        rw [hf_p.fderiv]
        have hshift := intervalIntegral.integral_comp_add_right
          (f := fun τ ↦ 2 • (innerSL ℝ (ODE.nonautFlow g a b p.1 p.2 τ)).comp
            (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b p.1 z τ) p.2)) (a := 0) (b := T) p.1
        simpa [zero_add, add_comm] using hshift.symm
      refine ContinuousOn.congr ?_ hfd_eq
      have hint_joint : ContinuousOn (Function.uncurry fun (p : ℝ × E) (τ : ℝ) ↦
          2 • (innerSL ℝ (ODE.nonautFlow g a b p.1 p.2 (p.1 + τ))).comp
            (fderiv ℝ (fun z ↦ ODE.nonautFlow g a b p.1 z (p.1 + τ)) p.2))
          ((Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ univ) ×ˢ [[(0 : ℝ), T]]) := by
        have hmap : ContinuousOn (fun q : (ℝ × E) × ℝ ↦ ((q.1.1, q.1.2), q.1.1 + q.2))
            ((Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ univ) ×ˢ [[(0 : ℝ), T]]) :=
          continuousOn_fst.prodMk (continuousOn_fst.fst.add continuousOn_snd)
        have hmaps : MapsTo (fun q : (ℝ × E) × ℝ ↦ ((q.1.1, q.1.2), q.1.1 + q.2))
            ((Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ univ) ×ˢ [[(0 : ℝ), T]])
            ((Icc a b ×ˢ univ) ×ˢ Icc a b) := by
          intro q hq
          rw [uIcc_of_le hT.le] at hq
          exact ⟨⟨⟨by linarith [hq.1.1.1, ht₀.trans ht], by linarith [hq.1.1.2]⟩, mem_univ _⟩,
            ⟨by linarith [hq.1.1.1, hq.2.1, ht₀.trans ht], by linarith [hq.1.1.2, hq.2.2]⟩⟩
        have hc1 := (innerSL ℝ).continuous.comp_continuousOn (hflow_joint.comp hmap hmaps)
        have hc2 := hfderiv_joint.comp hmap hmaps
        exact ContinuousOn.const_smul (hc1.clm_comp hc2) 2
      exact contDiffOn_zero.mp
        ((contDiffOn_zero.mpr hint_joint).parametric_intervalIntegral (isOpen_Ioo.prod isOpen_univ))
    let M_x := ‖g t (x t) + κ t (x t)‖ + 1
    have hM_x : 0 < M_x := by positivity
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousWithinAt_iff.mp
      (hfd_cont (t, x t) ⟨⟨by linarith, by linarith⟩, mem_univ _⟩) (c / (2 * M_x)) (by positivity)
    have hx_diff_o : ∀ᶠ s in 𝓝[Ici t₀] t,
        ‖x s - x t - (s - t) • (g t (x t) + κ t (x t))‖ ≤ 1 * |s - t| :=
      (hasDerivWithinAt_iff_isLittleO.mp (hx_deriv t ht)).def zero_lt_one
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t
        (lt_min (by norm_num) (by positivity) : 0 < min (1 / 2) (δ / (M_x + 1)))),
      hx_diff_o] with s _ hs_ball hs_lin
    have hzero : converseLyap g T t (x t) - converseLyap g T t (x t) -
        converseLyap g T t (x t) + converseLyap g T t (x t) = 0 := by ring
    rw [hzero, sub_zero, smul_zero, sub_zero]
    have hs_dist : |s - t| < min (1 / 2) (δ / (M_x + 1)) := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hs_ball
    have hs_half : s ∈ Ioo (t - 1 / 2) (t + 1 / 2) := by
      have h1 := hs_dist.trans_le (min_le_left _ _)
      rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
    have hx_norm : ‖x s - x t‖ ≤ M_x * |s - t| := by
      have htri : ‖x s - x t‖ ≤
          ‖x s - x t - (s - t) • (g t (x t) + κ t (x t))‖ +
          ‖(s - t) • (g t (x t) + κ t (x t))‖ := by
        simpa using norm_add_le (x s - x t - (s - t) • (g t (x t) + κ t (x t)))
          ((s - t) • (g t (x t) + κ t (x t)))
      rw [norm_smul, Real.norm_eq_abs] at htri
      dsimp only [M_x]; nlinarith [abs_nonneg (s - t)]
    have hx_lt_δ : ‖x s - x t‖ < δ := by
      have h1 : |s - t| < δ / (M_x + 1) := hs_dist.trans_le (min_le_right _ _)
      calc ‖x s - x t‖ ≤ M_x * |s - t| := hx_norm
        _ ≤ (M_x + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M_x + 1) * (δ / (M_x + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = δ := by field_simp [(by positivity : M_x + 1 ≠ 0)]
    let φ : E → ℝ := fun z ↦ converseLyap g T s z - converseLyap g T t z
    have hφ_diff : ∀ z, HasFDerivAt φ
        (fderiv ℝ (fun w ↦ converseLyap g T s w) z -
          fderiv ℝ (fun w ↦ converseLyap g T t w) z) z := fun z ↦ by
      have hs_fd := converseLyap_hasFDerivAt (a := a) (b := b) (t := s) hT
        (by linarith [hs_half.1, ht₀.trans ht]) (by linarith [hs_half.2])
        hg_smooth hg_iter hg_lip z
      have ht_fd := converseLyap_hasFDerivAt (a := a) (b := b) (t := t) hT hta htb
        hg_smooth hg_iter hg_lip z
      have hsub := hs_fd.sub ht_fd
      rw [← hs_fd.fderiv, ← ht_fd.fderiv] at hsub
      exact hsub
    have hφ_bound : ∀ z ∈ segment ℝ (x t) (x s),
        ‖fderiv ℝ (fun w ↦ converseLyap g T s w) z -
          fderiv ℝ (fun w ↦ converseLyap g T t w) z‖ ≤ c / M_x := by
      intro z hz
      have hz_dist : ‖z - x t‖ ≤ ‖x s - x t‖ := norm_sub_le_of_mem_segment hz
      have hp1 : dist (s, z) (t, x t) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
        refine max_lt ?_ (hz_dist.trans_lt hx_lt_δ)
        calc |s - t| < δ / (M_x + 1) := hs_dist.trans_le (min_le_right _ _)
          _ ≤ δ := div_le_self hδ.le (by linarith)
      have hp2 : dist (t, z) (t, x t) < δ := by
        rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
        exact hz_dist.trans_lt hx_lt_δ
      have hd1 := hδ_bound ⟨hs_half, mem_univ _⟩ hp1
      have hd2 := hδ_bound ⟨⟨by linarith, by linarith⟩, mem_univ _⟩ hp2
      rw [dist_comm] at hd2
      rw [dist_eq_norm] at hd1 hd2
      dsimp only at hd1 hd2
      exact (norm_sub_le_norm_sub_add_norm_sub _
        (fderiv ℝ (fun w ↦ converseLyap g T t w) (x t)) _).trans
        ((add_lt_add hd1 hd2).le.trans_eq (by field_simp [hM_x.ne']; ring))
    have hφ_fderiv_le : ∀ z ∈ segment ℝ (x t) (x s), ‖fderiv ℝ φ z‖ ≤ c / M_x := fun z hz ↦ by
      rw [(hφ_diff z).fderiv]
      exact hφ_bound z hz
    have hmvt := (convex_segment (𝕜 := ℝ) (x t) (x s)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hφ_diff z).differentiableAt) hφ_fderiv_le
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have heq_sub : ‖φ (x s) - φ (x t)‖ =
        ‖converseLyap g T s (x s) - converseLyap g T t (x s) -
          converseLyap g T s (x t) + converseLyap g T t (x t)‖ := by
      congr 1; dsimp only [φ]; ring
    rw [← heq_sub]
    calc ‖φ (x s) - φ (x t)‖
      _ ≤ (c / M_x) * ‖x s - x t‖ := hmvt
      _ ≤ (c / M_x) * (M_x * |s - t|) := mul_le_mul_of_nonneg_left hx_norm (by positivity)
      _ = c * |s - t| := by field_simp [hM_x.ne']
      _ = c * ‖s - t‖ := by rw [Real.norm_eq_abs]
  have hsum : HasDerivWithinAt (fun s ↦ converseLyap g T s (x s))
      ((L_x (g t (x t) + κ t (x t)) + dtV + 0) - 0) (Ici t₀) t :=
    (((hspatial.add htime).add hcross).sub
      (hasDerivWithinAt_const t (Ici t₀) (converseLyap g T t (x t)))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      (by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  refine ⟨L_x (g t (x t) + κ t (x t)) + dtV, hsum.congr_deriv (by ring), ?_⟩
  rw [map_add]
  have hpert_le : L_x (κ t (x t)) ≤ (2 * T * K_0 * Real.exp (M_J * T)) * ‖x t‖ * ‖κ t (x t)‖ := by
    calc L_x (κ t (x t)) ≤ ‖L_x (κ t (x t))‖ := Real.le_norm_self _
      _ ≤ ‖L_x‖ * ‖κ t (x t)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((2 * T * K_0 * Real.exp (M_J * T)) * ‖x t‖) * ‖κ t (x t)‖ :=
          mul_le_mul_of_nonneg_right hfd_norm (norm_nonneg _)
  linarith

/-- Continuity of `s ↦ converseLyap g T s (x s)` along any continuous curve `x` on `[t₀, ∞)`. -/
theorem converseLyap_continuousOn {g : ℝ → E → E} {M_J T t₀ : ℝ}
    (hT : 0 < T) (ht₀ : 0 ≤ t₀)
    (hg_smooth : ∀ s, ContDiff ℝ 1 (g s))
    (hg_iter : ∀ k : ℕ, k ≤ 1 → Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2))
    (hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Ici t₀)) :
    ContinuousOn (fun s ↦ converseLyap g T s (x s)) (Ici t₀) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro ⟨t, ht⟩
  let a : ℝ := -1
  let b : ℝ := t + T + 2
  have hab : a ≤ b := by linarith [ht₀.trans ht]
  have hg_cont := continuous_uncurry_of_iter0 (hg_iter 0 (by simp))
  obtain ⟨hflow_joint, _⟩ := continuousOn_flow_and_fderiv hab hg_smooth hg_iter hg_lip
  let Φ : ℝ × E → ℝ → ℝ := fun p τ ↦ ‖ODE.nonautFlow g a b p.1 p.2 (p.1 + τ)‖ ^ 2
  have hΦ_joint : ContinuousOn (Function.uncurry Φ)
      ((Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ univ) ×ˢ [[(0 : ℝ), T]]) := by
    have hmap : ContinuousOn (fun q : (ℝ × E) × ℝ ↦ ((q.1.1, q.1.2), q.1.1 + q.2))
        ((Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ univ) ×ˢ [[(0 : ℝ), T]]) :=
      continuousOn_fst.prodMk (continuousOn_fst.fst.add continuousOn_snd)
    have hmaps : MapsTo (fun q : (ℝ × E) × ℝ ↦ ((q.1.1, q.1.2), q.1.1 + q.2))
        ((Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ univ) ×ˢ [[(0 : ℝ), T]])
        ((Icc a b ×ˢ univ) ×ˢ Icc a b) := by
      intro q hq
      rw [uIcc_of_le hT.le] at hq
      exact ⟨⟨⟨by linarith [hq.1.1.1, ht₀.trans ht], by linarith [hq.1.1.2]⟩, mem_univ _⟩,
        ⟨by linarith [hq.1.1.1, hq.2.1, ht₀.trans ht], by linarith [hq.1.1.2, hq.2.2]⟩⟩
    exact ((hflow_joint.comp hmap hmaps).norm).pow 2
  have hparam : ContinuousOn (fun p : ℝ × E ↦ ∫ τ in (0 : ℝ)..T, Φ p τ)
      (Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ univ) :=
    contDiffOn_zero.mp
      ((contDiffOn_zero.mpr hΦ_joint).parametric_intervalIntegral (isOpen_Ioo.prod isOpen_univ))
  have hx_sub : Continuous (fun s : Ici t₀ ↦ x s) :=
    continuousOn_iff_continuous_domRestrict.mp hx_cont
  have hpair_cont : ContinuousAt (fun s : Ici t₀ ↦ ((s : ℝ), x s)) ⟨t, ht⟩ :=
    continuousAt_subtype_val.prodMk (hx_sub.continuousAt (x := ⟨t, ht⟩))
  have hmem_nhds : Ioo (t - 1 / 2) (t + 1 / 2) ×ˢ (univ : Set E) ∈ 𝓝 (t, x t) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hcomp_cont : ContinuousAt (fun s : Ici t₀ ↦ ∫ τ in (0 : ℝ)..T, Φ (s, x s) τ) ⟨t, ht⟩ :=
    ContinuousAt.comp (f := fun s : Ici t₀ ↦ ((s : ℝ), x s))
      (hparam.continuousAt hmem_nhds) hpair_cont
  refine hcomp_cont.congr ?_
  filter_upwards [hpair_cont hmem_nhds] with s hs
  dsimp only [Function.comp_apply, Set.domRestrict_apply, Φ]
  rw [converseLyap_eq_local (a := a) (b := b) g hT
    (by linarith [hs.1.1, ht₀.trans ht]) (by linarith [hs.1.2]) hg_cont hg_lip (x s)]
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun τ ↦ ‖ODE.nonautFlow g a b (s : ℝ) (x s) τ‖ ^ 2) (a := 0) (b := T) (s : ℝ)
  simpa [zero_add, add_comm] using hshift

end ConverseLyapunovConstruction

end Papers.arxiv_2111_08471
