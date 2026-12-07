module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipra Mahata, Samala Rathan, "Explicit
   Runge-Kutta Methods with Multiquadric and Inverse Multiquadric Radial Basis Functions",
   arXiv:2507.14474, https://arxiv.org/abs/2507.14474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14474.Defs
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bivariate ODE Derivatives and RBF-Stage Taylor Expansions

Taylor expansion lemmas for smooth solutions of non-autonomous scalar ODEs $u'(t) = f(t, u(t))$
and multiquadric / inverse-multiquadric radial scaling stage curves up to fourth order
(supporting Section 3 of `arXiv:2507.14474`).

## Main declarations

- `ode_derivs`, `ode_taylor_bound3`, `ode_taylor_bound4`: ODE derivative recursion and Taylor
  remainder bounds up to order 4 for $u(t_0 + h)$.
- `stage_taylor3`: Taylor expansion up to $\mathcal{O}(h^4)$ along a smooth curve
  $h \mapsto f(t_n + c h, y(h))$.
- `mqRadial_taylor_derivs`, `mqRadial_inv_taylor_derivs`: smoothness and derivatives of
  `mqRadialFactor` and its reciprocal at $h = 0$.
- `mq_stage_derivs`, `imq_stage_derivs`: smoothness and derivatives of MQ and IMQ stage curves.
- `taylor_bound2`, `step_error_of_res_le`, `res_bound3`: remainder-to-residual bounds.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Section 3):
  lines 315–668.
-/

public section

namespace Papers.arxiv_2507_14474

open scoped ContDiff

/-! ### Bivariate Chain Rule, ODE Derivatives, and Taylor Remainders -/

section MultivariateTaylor

private lemma hasDerivAt_comp_prod {G : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' s : ℝ}
    (hG : DifferentiableAt ℝ G (γ₁ s, γ₂ s)) (h₁ : HasDerivAt γ₁ γ₁' s)
    (h₂ : HasDerivAt γ₂ γ₂' s) : HasDerivAt (fun r ↦ G (γ₁ r, γ₂ r))
      (fderiv ℝ G (γ₁ s, γ₂ s) (1, 0) * γ₁' + fderiv ℝ G (γ₁ s, γ₂ s) (0, 1) * γ₂') s := by
  refine (hG.hasFDerivAt.comp_hasDerivAt s (h₁.prodMk h₂)).congr_deriv ?_
  have hs : (γ₁', γ₂') = γ₁' • ((1 : ℝ), (0 : ℝ)) + γ₂' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm γ₁', mul_comm γ₂']

private lemma hasDerivAt_lin (t₀ c s : ℝ) : HasDerivAt (fun r ↦ t₀ + c * r) c s :=
  ((hasDerivAt_const s t₀).add ((hasDerivAt_id s).const_mul c)).congr_deriv (by ring)

private lemma hasDerivAt_fderiv1_comp {G : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {t₀ c s y' : ℝ}
    (hG : ContDiffAt ℝ 2 G (t₀ + c * s, y s)) (hy : HasDerivAt y y' s) (v : ℝ × ℝ) :
    HasDerivAt (fun r ↦ fderiv ℝ G (t₀ + c * r, y r) v)
      (fderiv ℝ (fderiv ℝ G) (t₀ + c * s, y s) (1, 0) v * c +
        fderiv ℝ (fderiv ℝ G) (t₀ + c * s, y s) (0, 1) v * y') s := by
  have hd : HasFDerivAt (fun w ↦ fderiv ℝ G w v)
      ((fderiv ℝ (fderiv ℝ G) (t₀ + c * s, y s)).flip v) (t₀ + c * s, y s) := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      ((hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const v _)
  refine (hd.comp_hasDerivAt s ((hasDerivAt_lin t₀ c s).prodMk hy)).congr_deriv ?_
  have hs : (c, y') = c • ((1 : ℝ), (0 : ℝ)) + y' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  simp only [hs, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply]; ring

private lemma fderiv2_hasFDeriv {G : ℝ × ℝ → ℝ} {z a b : ℝ × ℝ} (hG : ContDiffAt ℝ 3 G z) :
    HasFDerivAt (fun w ↦ fderiv ℝ (fderiv ℝ G) w a b)
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z).flip a).flip b) z := by
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using
    ((((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const a z)).clm_apply
      (hasFDerivAt_const b z)

private lemma hasDerivAt_fderiv2_comp {G : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {t₀ c y' : ℝ}
    (hG : ContDiffAt ℝ 3 G (t₀, y 0)) (hy : HasDerivAt y y' 0) (a b : ℝ × ℝ) :
    HasDerivAt (fun r ↦ fderiv ℝ (fderiv ℝ G) (t₀ + c * r, y r) a b)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (t₀, y 0) (1, 0) a b * c +
        fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (t₀, y 0) (0, 1) a b * y') 0 := by
  have hG' : ContDiffAt ℝ 3 G (t₀ + c * 0, y 0) := by simpa only [mul_zero, add_zero] using hG
  refine ((fderiv2_hasFDeriv hG').comp_hasDerivAt 0
    ((hasDerivAt_lin t₀ c 0).prodMk hy)).congr_deriv ?_
  have hs : (c, y') = c • ((1 : ℝ), (0 : ℝ)) + y' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  simp only [hs, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply, mul_zero,
    add_zero]; ring

private lemma snd_symm {G : ℝ × ℝ → ℝ} {z v₁ v₂ : ℝ × ℝ} (hG : ContDiffAt ℝ 2 G z) :
    fderiv ℝ (fderiv ℝ G) z v₁ v₂ = fderiv ℝ (fderiv ℝ G) z v₂ v₁ :=
  (hG.isSymmSndFDerivAt (by simp)).eq v₁ v₂

private lemma thd_symm_fst {G : ℝ × ℝ → ℝ} {z v₁ v₂ v₃ : ℝ × ℝ} (hG : ContDiffAt ℝ 3 G z) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z v₁ v₂ v₃ = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z v₂ v₁ v₃ :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L v₃)
    (((hG.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq v₁ v₂)

private lemma thd_symm_snd {G : ℝ × ℝ → ℝ} {z v₁ v₂ v₃ : ℝ × ℝ} (hG : ContDiffAt ℝ 3 G z) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z v₁ v₂ v₃ = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z v₁ v₃ v₂ := by
  have hev : (fun w ↦ fderiv ℝ (fderiv ℝ G) w v₂ v₃) =ᶠ[nhds z]
      fun w ↦ fderiv ℝ (fderiv ℝ G) w v₃ v₂ :=
    ((hG.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono fun _ hw ↦ snd_symm hw
  have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L v₁)
    (fderiv2_hasFDeriv (a := v₂) (b := v₃) hG).fderiv
  have h3 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L v₁)
    (fderiv2_hasFDeriv (a := v₃) (b := v₂) hG).fderiv
  simp only [ContinuousLinearMap.flip_apply] at h2 h3
  rw [← h2, ← h3, hev.fderiv_eq]

private lemma contDiffAt_comp_lin {G : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {t₀ c : ℝ} {n : ℕ∞ω}
    (hG : ContDiffAt ℝ n G (t₀, y 0)) (hy : ContDiffAt ℝ n y 0) :
    ContDiffAt ℝ n (fun h ↦ G (t₀ + c * h, y h)) 0 :=
  ContDiffAt.comp (0 : ℝ) (by simpa only [mul_zero, add_zero] using hG)
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).prodMk hy)

private lemma contDiffAt_u_succ {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t₀ : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (t₀, u t₀)) (hu : ContDiffAt ℝ n u t₀)
    (hu_ode : ∀ᶠ s in nhds t₀, HasDerivAt u (f s (u s)) s) : ContDiffAt ℝ (n + 1) u t₀ := by
  obtain ⟨U, hU₀, hFu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V, hV₀, hVu⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV₀ (Filter.inter_mem
    ((continuousAt_id.prodMk hu.continuousAt).preimage_mem_nhds hU₀) hu_ode))
  have hcomp : ContDiffOn ℝ n (fun s ↦ f s (u s)) (Metric.ball t₀ r) :=
    hFu.comp (contDiffOn_id.prodMk (hVu.mono fun s hs ↦ (hr_sub hs).1)) fun s hs ↦ (hr_sub hs).2.1
  have hcd : ContDiffOn ℝ ((n : ℕ∞ω) + 1) u (Metric.ball t₀ r) :=
    (contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).mpr
      ⟨fun s hs ↦ (hr_sub hs).2.2.differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
       hcomp.congr fun s hs ↦ (hr_sub hs).2.2.deriv⟩
  exact (show ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) u (Metric.ball t₀ r) by
    simpa [Nat.cast_add, Nat.cast_one] using hcd).contDiffAt (Metric.ball_mem_nhds t₀ hr_pos)

private lemma curve_deriv1 {G : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {t₀ c : ℝ}
    (hG : ContDiffAt ℝ 1 G (t₀, y 0)) (hy : ContDiffAt ℝ 1 y 0) :
    iteratedDeriv 1 (fun h ↦ G (t₀ + c * h, y h)) 0 =
      fderiv ℝ G (t₀, y 0) (1, 0) * c + fderiv ℝ G (t₀, y 0) (0, 1) * iteratedDeriv 1 y 0 := by
  have hy0 : HasDerivAt y (iteratedDeriv 1 y 0) 0 := by
    rw [iteratedDeriv_one]; exact (hy.differentiableAt one_ne_zero).hasDerivAt
  simpa [iteratedDeriv_one] using (hasDerivAt_comp_prod
    (by simpa using hG.differentiableAt one_ne_zero) (hasDerivAt_lin t₀ c 0) hy0).deriv

private lemma curve_deriv1_eventually {G : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {t₀ c : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hG : ContDiffAt ℝ n G (t₀, y 0)) (hy : ContDiffAt ℝ n y 0) :
    deriv (fun h ↦ G (t₀ + c * h, y h)) =ᶠ[nhds 0]
      fun h ↦ fderiv ℝ G (t₀ + c * h, y h) (1, 0) * c +
        fderiv ℝ G (t₀ + c * h, y h) (0, 1) * deriv y h := by
  have hnω : (1 : ℕ∞ω) ≤ n := Nat.cast_le.mpr hn
  have hc : ContinuousAt (fun h ↦ (t₀ + c * h, y h)) 0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).prodMk hy.continuousAt
  have hevG : ∀ᶠ w in nhds (t₀, y 0), ContDiffAt ℝ 1 G w := (hG.of_le hnω).eventually (by simp)
  filter_upwards [hc.eventually (by simpa only [mul_zero, add_zero] using hevG),
    (hy.of_le hnω).eventually (by simp)] with h hGh hyh
  exact (hasDerivAt_comp_prod (hGh.differentiableAt (by simp)) (hasDerivAt_lin t₀ c h)
    (hyh.differentiableAt (by simp)).hasDerivAt).deriv

private lemma curve_deriv2_at {G : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {t₀ c s : ℝ}
    (hG : ContDiffAt ℝ 2 G (t₀ + c * s, y s)) (hy : ContDiffAt ℝ 2 y s) :
    HasDerivAt (fun r ↦ fderiv ℝ G (t₀ + c * r, y r) (1, 0) * c +
        fderiv ℝ G (t₀ + c * r, y r) (0, 1) * deriv y r)
      (fderiv ℝ (fderiv ℝ G) (t₀ + c * s, y s) (1, 0) (1, 0) * c ^ 2 +
        2 * fderiv ℝ (fderiv ℝ G) (t₀ + c * s, y s) (1, 0) (0, 1) * c * deriv y s +
        fderiv ℝ (fderiv ℝ G) (t₀ + c * s, y s) (0, 1) (0, 1) * (deriv y s) ^ 2 +
        fderiv ℝ G (t₀ + c * s, y s) (0, 1) * deriv (deriv y) s) s := by
  have hys : HasDerivAt y (deriv y s) s := (hy.differentiableAt (by simp)).hasDerivAt
  have hdys : HasDerivAt (deriv y) (deriv (deriv y) s) s :=
    ((hy.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  refine (((hasDerivAt_fderiv1_comp hG hys (1, 0)).mul_const c).add
    ((hasDerivAt_fderiv1_comp hG hys (0, 1)).mul hdys)).congr_deriv ?_
  rw [snd_symm hG (v₁ := (0, 1)) (v₂ := (1, 0))]; ring

private lemma curve_deriv2 {G : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {t₀ c : ℝ}
    (hG : ContDiffAt ℝ 2 G (t₀, y 0)) (hy : ContDiffAt ℝ 2 y 0) :
    iteratedDeriv 2 (fun h ↦ G (t₀ + c * h, y h)) 0 =
      let z := (t₀, y 0)
      fderiv ℝ (fderiv ℝ G) z (1, 0) (1, 0) * c ^ 2 +
      2 * fderiv ℝ (fderiv ℝ G) z (1, 0) (0, 1) * c * iteratedDeriv 1 y 0 +
      fderiv ℝ (fderiv ℝ G) z (0, 1) (0, 1) * iteratedDeriv 1 y 0 ^ 2 +
      fderiv ℝ G z (0, 1) * iteratedDeriv 2 y 0 := by
  rw [iteratedDeriv_succ', iteratedDeriv_one, (curve_deriv1_eventually (by decide) hG hy).deriv_eq,
    (curve_deriv2_at (s := 0) (by simpa using hG) hy).deriv]
  simp only [mul_zero, add_zero, iteratedDeriv_succ', iteratedDeriv_zero]

private lemma curve_deriv3 {G : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {t₀ c : ℝ}
    (hG : ContDiffAt ℝ 3 G (t₀, y 0)) (hy : ContDiffAt ℝ 3 y 0) :
    iteratedDeriv 3 (fun h ↦ G (t₀ + c * h, y h)) 0 =
      let z := (t₀, y 0); let D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z
      let D2 := fderiv ℝ (fderiv ℝ G) z; let D1 := fderiv ℝ G z
      let y1 := iteratedDeriv 1 y 0; let y2 := iteratedDeriv 2 y 0; let y3 := iteratedDeriv 3 y 0
      D3 (1, 0) (1, 0) (1, 0) * c ^ 3 + 3 * D3 (1, 0) (1, 0) (0, 1) * c ^ 2 * y1 +
      3 * D3 (1, 0) (0, 1) (0, 1) * c * y1 ^ 2 + D3 (0, 1) (0, 1) (0, 1) * y1 ^ 3 +
      3 * D2 (1, 0) (0, 1) * c * y2 + 3 * D2 (0, 1) (0, 1) * y1 * y2 + D1 (0, 1) * y3 := by
  have hc : ContinuousAt (fun h ↦ (t₀ + c * h, y h)) 0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).prodMk hy.continuousAt
  have hevG : ∀ᶠ w in nhds (t₀, y 0), ContDiffAt ℝ 3 G w := hG.eventually (by simp)
  have hev : deriv (deriv (fun h ↦ G (t₀ + c * h, y h))) =ᶠ[nhds 0] fun h ↦
      fderiv ℝ (fderiv ℝ G) (t₀ + c * h, y h) (1, 0) (1, 0) * c ^ 2 +
      2 * fderiv ℝ (fderiv ℝ G) (t₀ + c * h, y h) (1, 0) (0, 1) * c * deriv y h +
      fderiv ℝ (fderiv ℝ G) (t₀ + c * h, y h) (0, 1) (0, 1) * (deriv y h) ^ 2 +
      fderiv ℝ G (t₀ + c * h, y h) (0, 1) * deriv (deriv y) h := by
    filter_upwards [(curve_deriv1_eventually (by norm_num) hG hy).deriv,
      hc.eventually (by simpa only [mul_zero, add_zero] using hevG),
      hy.eventually (by simp)] with h hdh hGh hyh
    rw [hdh]; exact (curve_deriv2_at (hGh.of_le (by norm_num)) (hyh.of_le (by norm_num))).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq]
  have hy0 : HasDerivAt y (deriv y 0) 0 := (hy.differentiableAt (by simp)).hasDerivAt
  have hdy0 : HasDerivAt (deriv y) (deriv (deriv y) 0) 0 :=
    ((hy.derivWithin (m := 2) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hddy0 : HasDerivAt (deriv (deriv y)) (deriv (deriv (deriv y)) 0) 0 :=
    (((hy.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasDerivAt
  have d2 := hasDerivAt_fderiv2_comp (c := c) hG hy0
  have du := hasDerivAt_fderiv1_comp (t₀ := t₀) (c := c) (s := 0)
    (by simpa using hG.of_le (by norm_num)) hy0 (0, 1)
  have hsum : HasDerivAt (fun h ↦
      fderiv ℝ (fderiv ℝ G) (t₀ + c * h, y h) (1, 0) (1, 0) * c ^ 2 +
      2 * fderiv ℝ (fderiv ℝ G) (t₀ + c * h, y h) (1, 0) (0, 1) * c * deriv y h +
      fderiv ℝ (fderiv ℝ G) (t₀ + c * h, y h) (0, 1) (0, 1) * (deriv y h) ^ 2 +
      fderiv ℝ G (t₀ + c * h, y h) (0, 1) * deriv (deriv y) h) _ 0 :=
    (((((d2 (1, 0) (1, 0)).mul_const (c ^ 2)).add
      (((d2 (1, 0) (0, 1)).mul hdy0).const_mul (2 * c))).add
      ((d2 (0, 1) (0, 1)).mul (hdy0.pow 2))).add (du.mul hddy0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun h ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
  rw [hsum.deriv]; simp only [mul_zero, add_zero]
  rw [thd_symm_fst hG (v₁ := (0, 1)) (v₂ := (1, 0)) (v₃ := (1, 0)),
    thd_symm_snd hG (v₁ := (1, 0)) (v₂ := (0, 1)) (v₃ := (1, 0)),
    thd_symm_fst hG (v₁ := (0, 1)) (v₂ := (1, 0)) (v₃ := (0, 1))]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, Pi.pow_apply]; ring

/-- Higher-order ODE derivatives up to order 4 for $u(t_0 + h)$ along $u'(t) = f(t, u(t))$. -/
theorem ode_derivs {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (t₀, u t₀)) (hu : ContDiffAt ℝ 3 u t₀)
    (hu_ode : ∀ᶠ s in nhds t₀, HasDerivAt u (f s (u s)) s) :
    let F := Function.uncurry f; let z := (t₀, u t₀); let f₀ := f t₀ (u t₀)
    let u₂ := fderiv ℝ F z (1, 0) + f₀ * fderiv ℝ F z (0, 1)
    let u₃ := (fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0) +
      2 * f₀ * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) +
      f₀ ^ 2 * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)) + fderiv ℝ F z (0, 1) * u₂
    ContDiffAt ℝ 4 (fun h ↦ u (t₀ + h)) 0 ∧
    iteratedDeriv 0 (fun h ↦ u (t₀ + h)) 0 = u t₀ ∧
    iteratedDeriv 1 (fun h ↦ u (t₀ + h)) 0 = f₀ ∧
    iteratedDeriv 2 (fun h ↦ u (t₀ + h)) 0 = u₂ ∧
    iteratedDeriv 3 (fun h ↦ u (t₀ + h)) 0 = u₃ ∧
    iteratedDeriv 4 (fun h ↦ u (t₀ + h)) 0 =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0) +
        3 * f₀ * fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1) +
        3 * f₀ ^ 2 * fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1) +
        f₀ ^ 3 * fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1)) +
        3 * u₂ * (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) +
          f₀ * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)) +
        fderiv ℝ F z (0, 1) * u₃ := by
  have hu4 := contDiffAt_u_succ hf hu hu_ode
  have hsh : ContDiffAt ℝ 4 (fun h ↦ u (t₀ + h)) 0 :=
    (show ContDiffAt ℝ 4 u (t₀ + 0) by
      simpa only [add_zero, show ((3 : ℕ) : ℕ∞ω) + 1 = 4 by norm_num] using hu4).comp
      0 (contDiffAt_const.add contDiffAt_id)
  have h_ode0 : deriv (fun h ↦ u (t₀ + h)) =ᶠ[nhds 0]
      fun h ↦ Function.uncurry f (t₀ + h, u (t₀ + h)) := by
    filter_upwards [(continuousAt_const.add continuousAt_id).preimage_mem_nhds
      (by simpa [Filter.Eventually] using hu_ode)] with h hh
    simpa only [Function.uncurry_apply_pair, Pi.add_apply, id_eq] using
      (hh.comp_const_add t₀ h).deriv
  have hd0 : iteratedDeriv 0 (fun h ↦ u (t₀ + h)) 0 = u t₀ := by simp
  have hd1 : iteratedDeriv 1 (fun h ↦ u (t₀ + h)) 0 = f t₀ (u t₀) := by
    rw [iteratedDeriv_one, h_ode0.eq_of_nhds]; simp
  have hd_shift (k : ℕ) : iteratedDeriv (k + 1) (fun h ↦ u (t₀ + h)) 0 =
      iteratedDeriv k (fun h ↦ Function.uncurry f (t₀ + 1 * h, u (t₀ + h))) 0 := by
    rw [iteratedDeriv_succ']; simpa only [one_mul] using h_ode0.iteratedDeriv_eq k
  have hu3' : ContDiffAt ℝ 3 (fun h ↦ u (t₀ + h)) 0 := hsh.of_le (by norm_num)
  have hd2 := by simpa [hd1] using (hd_shift 1).trans (curve_deriv1
    (by simpa using hf.of_le (by norm_num)) (hu3'.of_le (by norm_num)) (t₀ := t₀) (c := 1))
  have hd3 := by simpa [hd1, hd2, mul_comm] using (hd_shift 2).trans (curve_deriv2
    (by simpa using hf.of_le (by norm_num)) (hu3'.of_le (by norm_num)) (t₀ := t₀) (c := 1))
  have hd4 := (hd_shift 3).trans (curve_deriv3 (by simpa using hf) hu3' (t₀ := t₀) (c := 1))
  simp only [add_zero, one_pow, mul_one, hd1, hd2, hd3] at hd4
  refine ⟨hsh, hd0, hd1, ?_, ?_, ?_⟩ <;> [rw [hd2]; rw [hd3]; rw [hd4]] <;> ring

private lemma taylor_rem_poly (p : ℕ) (φ : ℝ → ℝ) (hsm : ContDiffAt ℝ (p + 1 : ℕ) φ 0) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀,
      |φ h - ∑ k ∈ Finset.range (p + 1), (k.factorial : ℝ)⁻¹ * h ^ k * iteratedDeriv k φ 0| ≤
        C * h ^ (p + 1) := by
  obtain ⟨U, hU, hsmU⟩ := hsm.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  set h₀ := r / 2; have hh₀ : 0 < h₀ := half_pos hr
  have hsub : Set.Icc 0 h₀ ⊆ U := fun x hx ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (half_lt_self hr))
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := p)
    (by simpa [Nat.cast_add, Nat.cast_one] using hsmU.mono hsub)
  refine ⟨h₀, hh₀, max C 0, le_max_right _ _, fun h hh ↦ ?_⟩
  have hpoly : taylorWithinEval φ p (Set.Icc 0 h₀) 0 h =
      ∑ k ∈ Finset.range (p + 1), (k.factorial : ℝ)⁻¹ * h ^ k * iteratedDeriv k φ 0 := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [sub_zero, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh₀)
      (hsm.of_le (Nat.cast_le.mpr (Finset.mem_range.mp hk).le)) (Set.left_mem_Icc.mpr hh₀.le)]
  have hle := hC h hh; rw [hpoly, sub_zero, Real.norm_eq_abs] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.1 (p + 1)))

/-- Second-order Taylor remainder bound at `0` for `C^3` scalar functions. -/
theorem taylor_bound2 {φ : ℝ → ℝ} (hsm : ContDiffAt ℝ 3 φ 0) {d₀ d₁ d₂ : ℝ}
    (h0 : φ 0 = d₀) (h1 : iteratedDeriv 1 φ 0 = d₁) (h2 : iteratedDeriv 2 φ 0 = d₂) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀,
      |φ h - (d₀ + h * d₁ + 2⁻¹ * h ^ 2 * d₂)| ≤ C * h ^ 3 := by
  obtain ⟨h₀, hh₀, C, hC, hrem⟩ := taylor_rem_poly 2 φ (by simpa using hsm)
  refine ⟨h₀, hh₀, C, hC, fun h hh ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.range 3, (k.factorial : ℝ)⁻¹ * h ^ k * iteratedDeriv k φ 0 =
      d₀ + h * d₁ + 2⁻¹ * h ^ 2 * d₂ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      show Nat.factorial 2 = 2 by decide, iteratedDeriv_zero, h0, h1, h2]; norm_num
  rw [← hsum]; exact hrem h hh

/-- Third-order Taylor remainder bound at `0` for `C^4` scalar functions. -/
theorem taylor_bound3 {φ : ℝ → ℝ} (hsm : ContDiffAt ℝ 4 φ 0) {d₀ d₁ d₂ d₃ : ℝ}
    (h0 : φ 0 = d₀) (h1 : iteratedDeriv 1 φ 0 = d₁)
    (h2 : iteratedDeriv 2 φ 0 = d₂) (h3 : iteratedDeriv 3 φ 0 = d₃) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀,
      |φ h - (d₀ + h * d₁ + 2⁻¹ * h ^ 2 * d₂ + (6 : ℝ)⁻¹ * h ^ 3 * d₃)| ≤ C * h ^ 4 := by
  obtain ⟨h₀, hh₀, C, hC, hrem⟩ := taylor_rem_poly 3 φ (by simpa using hsm)
  refine ⟨h₀, hh₀, C, hC, fun h hh ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.range 4, (k.factorial : ℝ)⁻¹ * h ^ k * iteratedDeriv k φ 0 =
      d₀ + h * d₁ + 2⁻¹ * h ^ 2 * d₂ + (6 : ℝ)⁻¹ * h ^ 3 * d₃ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      show Nat.factorial 2 = 2 by decide, show Nat.factorial 3 = 6 by decide, iteratedDeriv_zero,
      h0, h1, h2, h3]; norm_num
  rw [← hsum]; exact hrem h hh

/-- Fourth-order Taylor remainder bound at `0` for `C^5` scalar functions. -/
theorem taylor_bound4 {φ : ℝ → ℝ} (hsm : ContDiffAt ℝ 5 φ 0) {d₀ d₁ d₂ d₃ d₄ : ℝ}
    (h0 : φ 0 = d₀) (h1 : iteratedDeriv 1 φ 0 = d₁)
    (h2 : iteratedDeriv 2 φ 0 = d₂) (h3 : iteratedDeriv 3 φ 0 = d₃)
    (h4 : iteratedDeriv 4 φ 0 = d₄) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀,
      |φ h - (d₀ + h * d₁ + 2⁻¹ * h ^ 2 * d₂ + (6 : ℝ)⁻¹ * h ^ 3 * d₃ +
        (24 : ℝ)⁻¹ * h ^ 4 * d₄)| ≤ C * h ^ 5 := by
  obtain ⟨h₀, hh₀, C, hC, hrem⟩ := taylor_rem_poly 4 φ (by simpa using hsm)
  refine ⟨h₀, hh₀, C, hC, fun h hh ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.range 5, (k.factorial : ℝ)⁻¹ * h ^ k * iteratedDeriv k φ 0 =
      d₀ + h * d₁ + 2⁻¹ * h ^ 2 * d₂ + (6 : ℝ)⁻¹ * h ^ 3 * d₃ + (24 : ℝ)⁻¹ * h ^ 4 * d₄ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      show Nat.factorial 2 = 2 by decide, show Nat.factorial 3 = 6 by decide,
      show Nat.factorial 4 = 24 by decide, iteratedDeriv_zero, h0, h1, h2, h3, h4]
    norm_num
  rw [← hsum]; exact hrem h hh

/-- Second-order Taylor expansion of the stage slope $h \mapsto f(t_n + c h, y(h))$. -/
theorem stage_taylor2 {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {tₙ uₙ c y₁ y₂ : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (tₙ, uₙ)) (hy : ContDiffAt ℝ 3 y 0)
    (hy0 : y 0 = uₙ) (hy1 : iteratedDeriv 1 y 0 = y₁) (hy2 : iteratedDeriv 2 y 0 = y₂) :
    let F := Function.uncurry f; let z := (tₙ, uₙ)
    let ft := fderiv ℝ F z (1, 0); let fu := fderiv ℝ F z (0, 1)
    let ftt := fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)
    let ftu := fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)
    let fuu := fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)
    let d₁ := c * ft + y₁ * fu
    let d₂ := c ^ 2 * ftt + 2 * c * y₁ * ftu + y₁ ^ 2 * fuu + y₂ * fu
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀,
      |f (tₙ + c * h) (y h) - (f tₙ uₙ + h * d₁ + 2⁻¹ * h ^ 2 * d₂)| ≤ C * h ^ 3 := by
  intro F z ft fu ftt ftu fuu d₁ d₂
  have hFy : ContDiffAt ℝ 3 F (tₙ, y 0) := by simpa only [hy0] using hf
  have hd₁ : iteratedDeriv 1 (fun h ↦ F (tₙ + c * h, y h)) 0 = d₁ := by
    rw [curve_deriv1 (hFy.of_le (by norm_num)) (hy.of_le (by norm_num)), hy0, hy1]
    dsimp [d₁, z, F, ft, fu]; ring
  have hd₂ : iteratedDeriv 2 (fun h ↦ F (tₙ + c * h, y h)) 0 = d₂ := by
    rw [curve_deriv2 (hFy.of_le (by norm_num)) (hy.of_le (by norm_num)), hy0, hy1, hy2]
    dsimp [d₂, z, F, ft, fu, ftt, ftu, fuu]; ring
  have hb := taylor_bound2 (contDiffAt_comp_lin hFy hy) rfl hd₁ hd₂
  simpa only [F, Function.uncurry_apply_pair, mul_zero, add_zero, hy0] using hb

/-- Third-order Taylor expansion of the stage slope $h \mapsto f(t_n + c h, y(h))$. -/
theorem stage_taylor3 {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {tₙ uₙ c y₁ y₂ y₃ : ℝ}
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, uₙ)) (hy : ContDiffAt ℝ 4 y 0)
    (hy0 : y 0 = uₙ) (hy1 : iteratedDeriv 1 y 0 = y₁)
    (hy2 : iteratedDeriv 2 y 0 = y₂) (hy3 : iteratedDeriv 3 y 0 = y₃) :
    let F := Function.uncurry f; let z := (tₙ, uₙ)
    let ft := fderiv ℝ F z (1, 0); let fu := fderiv ℝ F z (0, 1)
    let ftt := fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)
    let ftu := fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)
    let fuu := fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)
    let fttt := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0)
    let fttu := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1)
    let ftuu := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1)
    let fuuu := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1)
    let d₁ := c * ft + y₁ * fu
    let d₂ := c ^ 2 * ftt + 2 * c * y₁ * ftu + y₁ ^ 2 * fuu + y₂ * fu
    let d₃ := c ^ 3 * fttt + 3 * c ^ 2 * y₁ * fttu + 3 * c * y₁ ^ 2 * ftuu + y₁ ^ 3 * fuuu +
      3 * c * y₂ * ftu + 3 * y₁ * y₂ * fuu + y₃ * fu
    iteratedDeriv 1 (fun h ↦ F (tₙ + c * h, y h)) 0 = d₁ ∧
    iteratedDeriv 2 (fun h ↦ F (tₙ + c * h, y h)) 0 = d₂ ∧
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀,
      |f (tₙ + c * h) (y h) -
        (f tₙ uₙ + h * d₁ + 2⁻¹ * h ^ 2 * d₂ + (6 : ℝ)⁻¹ * h ^ 3 * d₃)| ≤ C * h ^ 4 := by
  intro F z ft fu ftt ftu fuu fttt fttu ftuu fuuu d₁ d₂ d₃
  have hFy : ContDiffAt ℝ 4 F (tₙ, y 0) := by simpa only [hy0] using hf
  have hd₁ : iteratedDeriv 1 (fun h ↦ F (tₙ + c * h, y h)) 0 = d₁ := by
    rw [curve_deriv1 (hFy.of_le (by norm_num)) (hy.of_le (by norm_num)), hy0, hy1]
    dsimp [d₁, z, F, ft, fu]; ring
  have hd₂ : iteratedDeriv 2 (fun h ↦ F (tₙ + c * h, y h)) 0 = d₂ := by
    rw [curve_deriv2 (hFy.of_le (by norm_num)) (hy.of_le (by norm_num)), hy0, hy1, hy2]
    dsimp [d₂, z, F, ft, fu, ftt, ftu, fuu]; ring
  have hd₃ : iteratedDeriv 3 (fun h ↦ F (tₙ + c * h, y h)) 0 = d₃ := by
    rw [curve_deriv3 (hFy.of_le (by norm_num)) (hy.of_le (by norm_num)), hy0, hy1, hy2, hy3]
    dsimp [d₃, z, F, ft, fu, ftt, ftu, fuu, fttt, fttu, ftuu, fuuu]; ring
  refine ⟨hd₁, hd₂, ?_⟩
  have hb := taylor_bound3 (contDiffAt_comp_lin hFy hy) rfl hd₁ hd₂ hd₃
  simpa only [F, Function.uncurry_apply_pair, mul_zero, add_zero, hy0] using hb

end MultivariateTaylor

/-! ### Radial Factor Derivatives and Stage-Curve Calculus -/

section RadialStageCalculus

private lemma ideriv1_mul {a b : ℝ → ℝ} (ha : ContDiffAt ℝ 1 a 0) (hb : ContDiffAt ℝ 1 b 0) :
    iteratedDeriv 1 (fun x ↦ a x * b x) 0 =
      a 0 * iteratedDeriv 1 b 0 + iteratedDeriv 1 a 0 * b 0 := by
  change iteratedDeriv 1 (a * b) 0 = _; rw [iteratedDeriv_mul ha hb, Finset.sum_range_succ]
  simp [iteratedDeriv_zero]

private lemma ideriv2_mul {a b : ℝ → ℝ} (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) :
    iteratedDeriv 2 (fun x ↦ a x * b x) 0 = a 0 * iteratedDeriv 2 b 0 +
      2 * iteratedDeriv 1 a 0 * iteratedDeriv 1 b 0 + iteratedDeriv 2 a 0 * b 0 := by
  change iteratedDeriv 2 (a * b) 0 = _
  rw [iteratedDeriv_mul ha hb, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [iteratedDeriv_zero]

private lemma ideriv3_mul {a b : ℝ → ℝ} (ha : ContDiffAt ℝ 3 a 0) (hb : ContDiffAt ℝ 3 b 0) :
    iteratedDeriv 3 (fun x ↦ a x * b x) 0 = a 0 * iteratedDeriv 3 b 0 +
      3 * iteratedDeriv 1 a 0 * iteratedDeriv 2 b 0 +
      3 * iteratedDeriv 2 a 0 * iteratedDeriv 1 b 0 + iteratedDeriv 3 a 0 * b 0 := by
  change iteratedDeriv 3 (a * b) 0 = _
  rw [iteratedDeriv_mul ha hb, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [iteratedDeriv_zero, show Nat.choose 3 1 = 3 by decide]

private lemma odd_deriv_even_fun {φ : ℝ → ℝ} (heven : ∀ h, φ (-h) = φ h) {k : ℕ}
    (hk : k % 2 = 1) : iteratedDeriv k φ 0 = 0 := by
  have hneg := iteratedDeriv_comp_neg k φ 0
  rw [show (fun h ↦ φ (-h)) = φ from funext heven, neg_zero, smul_eq_mul,
    Odd.neg_one_pow (Nat.odd_iff.mpr hk)] at hneg; linarith

private lemma mqRadial_pos_nhds (σ c : ℝ) : ∀ᶠ h in nhds (0 : ℝ), 0 < 1 + σ * c ^ 2 * h ^ 2 :=
  (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 0).eventually_lt
    (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))) (by norm_num)

/-- Smoothness and derivatives up to order 3 of `mqRadialFactor σ c` at `0`. -/
theorem mqRadial_taylor_derivs (σ c : ℝ) :
    ContDiffAt ℝ 4 (fun h ↦ mqRadialFactor σ c h) 0 ∧
    iteratedDeriv 1 (fun h ↦ mqRadialFactor σ c h) 0 = 0 ∧
    iteratedDeriv 2 (fun h ↦ mqRadialFactor σ c h) 0 = σ * c ^ 2 ∧
    iteratedDeriv 3 (fun h ↦ mqRadialFactor σ c h) 0 = 0 := by
  have hsm : ContDiffAt ℝ 4 (fun h ↦ mqRadialFactor σ c h) 0 := by
    simpa only [mqRadialFactor_def] using
      (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2)) :
        ContDiffAt ℝ 4 (fun h : ℝ ↦ 1 + σ * c ^ 2 * h ^ 2) 0).sqrt (by norm_num)
  have hev : ∀ h, mqRadialFactor σ c (-h) = mqRadialFactor σ c h := fun h ↦ by
    simp only [mqRadialFactor_def, neg_sq]
  have h1 := odd_deriv_even_fun hev (k := 1) rfl
  have h3 := odd_deriv_even_fun hev (k := 3) rfl
  have h2 : iteratedDeriv 2 (fun h ↦ mqRadialFactor σ c h) 0 = σ * c ^ 2 := by
    have hsq : ((fun h ↦ mqRadialFactor σ c h) * fun h ↦ mqRadialFactor σ c h) =ᶠ[nhds 0]
        fun h : ℝ ↦ 1 + σ * c ^ 2 * h ^ 2 := by
      filter_upwards [mqRadial_pos_nhds σ c] with h hh
      simp only [Pi.mul_apply, ← sq, mqRadialFactor_sq hh.le]
    have hl := hsq.iteratedDeriv_eq 2
    rw [show ((fun h ↦ mqRadialFactor σ c h) * fun h ↦ mqRadialFactor σ c h) =
        fun h ↦ mqRadialFactor σ c h * mqRadialFactor σ c h from rfl,
      ideriv2_mul (hsm.of_le (by norm_num)) (hsm.of_le (by norm_num)), h1,
      iteratedDeriv_const_add (by decide), iteratedDeriv_const_mul_field,
      iteratedDeriv_pow 2 2] at hl
    norm_num at hl; linarith
  exact ⟨hsm, h1, h2, h3⟩

/-- Smoothness and derivatives up to order 3 of `(mqRadialFactor σ c)⁻¹` at `0`. -/
theorem mqRadial_inv_taylor_derivs (σ c : ℝ) :
    ContDiffAt ℝ 4 (fun h ↦ (mqRadialFactor σ c h)⁻¹) 0 ∧
    iteratedDeriv 1 (fun h ↦ (mqRadialFactor σ c h)⁻¹) 0 = 0 ∧
    iteratedDeriv 2 (fun h ↦ (mqRadialFactor σ c h)⁻¹) 0 = -(σ * c ^ 2) ∧
    iteratedDeriv 3 (fun h ↦ (mqRadialFactor σ c h)⁻¹) 0 = 0 := by
  obtain ⟨hs, hs1, hs2, _⟩ := mqRadial_taylor_derivs σ c
  have hsm : ContDiffAt ℝ 4 (fun h ↦ (mqRadialFactor σ c h)⁻¹) 0 := hs.inv (by simp)
  have hev_fn : ∀ h, (mqRadialFactor σ c (-h))⁻¹ = (mqRadialFactor σ c h)⁻¹ := fun h ↦ by
    simp only [mqRadialFactor_def, neg_sq]
  have h1 := odd_deriv_even_fun (φ := fun h ↦ (mqRadialFactor σ c h)⁻¹) hev_fn (k := 1) rfl
  have h3 := odd_deriv_even_fun (φ := fun h ↦ (mqRadialFactor σ c h)⁻¹) hev_fn (k := 3) rfl
  have hev : ((fun h ↦ (mqRadialFactor σ c h)⁻¹) * fun h ↦ mqRadialFactor σ c h) =ᶠ[nhds 0]
      fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [mqRadial_pos_nhds σ c] with h hh
    simp only [Pi.mul_apply, inv_mul_cancel₀ (mqRadialFactor_pos hh).ne']
  have hl := hev.iteratedDeriv_eq 2
  rw [show ((fun h ↦ (mqRadialFactor σ c h)⁻¹) * fun h ↦ mqRadialFactor σ c h) =
      fun h ↦ (mqRadialFactor σ c h)⁻¹ * mqRadialFactor σ c h from rfl,
    ideriv2_mul (hsm.of_le (by norm_num)) (hs.of_le (by norm_num)),
    h1, hs1, hs2, iteratedDeriv_const] at hl
  simp only [mqRadialFactor_zero_step, inv_one, mul_zero, add_zero, mul_one,
    show (2 : ℕ) ≠ 0 by decide, ite_false] at hl
  exact ⟨hsm, h1, by linarith, h3⟩

/-- Smoothness and Taylor derivatives up to order 3 for an MQ-RBF stage argument
$h \mapsto (u_0 + h q(h)) \sqrt{1 + \sigma c^2 h^2}$. -/
theorem mq_stage_derivs (u₀ σ c : ℝ) {q : ℝ → ℝ} (hq : ContDiffAt ℝ 4 q 0) :
    ContDiffAt ℝ 4 (fun h ↦ (u₀ + h * q h) * mqRadialFactor σ c h) 0 ∧
    (fun h ↦ (u₀ + h * q h) * mqRadialFactor σ c h) 0 = u₀ ∧
    iteratedDeriv 1 (fun h ↦ (u₀ + h * q h) * mqRadialFactor σ c h) 0 = q 0 ∧
    iteratedDeriv 2 (fun h ↦ (u₀ + h * q h) * mqRadialFactor σ c h) 0 =
      2 * iteratedDeriv 1 q 0 + u₀ * (σ * c ^ 2) ∧
    iteratedDeriv 3 (fun h ↦ (u₀ + h * q h) * mqRadialFactor σ c h) 0 =
      3 * iteratedDeriv 2 q 0 + 3 * q 0 * (σ * c ^ 2) := by
  let g : ℝ → ℝ := fun h ↦ u₀ + h * q h
  have hg_sm : ContDiffAt ℝ 4 g 0 := contDiffAt_const.add (contDiffAt_id.mul hq)
  have hid1 : iteratedDeriv 1 (id : ℝ → ℝ) 0 = 1 := by simp [iteratedDeriv_one]
  have hid2 : iteratedDeriv 2 (id : ℝ → ℝ) 0 = 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]; simp
  have hid3 : iteratedDeriv 3 (id : ℝ → ℝ) 0 = 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]; simp
  have hg1 : iteratedDeriv 1 g 0 = q 0 := by
    rw [show g = fun h ↦ u₀ + id h * q h from rfl, iteratedDeriv_const_add (by decide),
      ideriv1_mul contDiffAt_id (hq.of_le (by norm_num)), hid1]; simp
  have hg2 : iteratedDeriv 2 g 0 = 2 * iteratedDeriv 1 q 0 := by
    rw [show g = fun h ↦ u₀ + id h * q h from rfl, iteratedDeriv_const_add (by decide),
      ideriv2_mul contDiffAt_id (hq.of_le (by norm_num)), hid1, hid2]; simp
  have hg3 : iteratedDeriv 3 g 0 = 3 * iteratedDeriv 2 q 0 := by
    rw [show g = fun h ↦ u₀ + id h * q h from rfl, iteratedDeriv_const_add (by decide),
      ideriv3_mul contDiffAt_id (hq.of_le (by norm_num)), hid1, hid2, hid3]; simp
  obtain ⟨hs, hs1, hs2, hs3⟩ := mqRadial_taylor_derivs σ c
  refine ⟨hg_sm.mul hs, by simp, ?_, ?_, ?_⟩
  · rw [show (fun h ↦ (u₀ + h * q h) * mqRadialFactor σ c h) = fun h ↦ g h * mqRadialFactor σ c h
      from rfl, ideriv1_mul (hg_sm.of_le (by norm_num)) (hs.of_le (by norm_num)), hs1, hg1]; simp
  · rw [show (fun h ↦ (u₀ + h * q h) * mqRadialFactor σ c h) = fun h ↦ g h * mqRadialFactor σ c h
      from rfl, ideriv2_mul (hg_sm.of_le (by norm_num)) (hs.of_le (by norm_num)), hs1, hs2, hg2]
    simp [g]; ring
  · rw [show (fun h ↦ (u₀ + h * q h) * mqRadialFactor σ c h) = fun h ↦ g h * mqRadialFactor σ c h
      from rfl, ideriv3_mul (hg_sm.of_le (by norm_num)) (hs.of_le (by norm_num)), hs1, hs2, hs3,
      hg1, hg3]; simp; ring

/-- Smoothness and Taylor derivatives up to order 3 for an IMQ-RBF stage argument
$h \mapsto \sqrt{1 + \sigma c^2 h^2}\, h q(h) + u_0 / \sqrt{1 + \sigma c^2 h^2}$. -/
theorem imq_stage_derivs (u₀ σ c : ℝ) {q : ℝ → ℝ} (hq : ContDiffAt ℝ 4 q 0) :
    let y : ℝ → ℝ := fun h ↦ mqRadialFactor σ c h * h * q h + u₀ / mqRadialFactor σ c h
    ContDiffAt ℝ 4 y 0 ∧
    y 0 = u₀ ∧
    iteratedDeriv 1 y 0 = q 0 ∧
    iteratedDeriv 2 y 0 = 2 * iteratedDeriv 1 q 0 - u₀ * (σ * c ^ 2) ∧
    iteratedDeriv 3 y 0 = 3 * iteratedDeriv 2 q 0 + 3 * q 0 * (σ * c ^ 2) := by
  let a : ℝ → ℝ := fun h ↦ (0 + h * q h) * mqRadialFactor σ c h
  let b : ℝ → ℝ := fun h ↦ u₀ * (mqRadialFactor σ c h)⁻¹
  have hy_eq : (fun h ↦ mqRadialFactor σ c h * h * q h + u₀ / mqRadialFactor σ c h) = a + b := by
    ext h; simp only [Pi.add_apply, a, b, div_eq_mul_inv]; ring
  obtain ⟨ha_sm, _, ha1, ha2, ha3⟩ := mq_stage_derivs 0 σ c hq
  obtain ⟨hinv_sm, hi1, hi2, hi3⟩ := mqRadial_inv_taylor_derivs σ c
  have hb_sm : ContDiffAt ℝ 4 b 0 := contDiffAt_const.mul hinv_sm
  rw [zero_mul, add_zero] at ha2
  refine ⟨by rw [hy_eq]; exact ha_sm.add hb_sm, by simp, ?_, ?_, ?_⟩
  · rw [hy_eq, iteratedDeriv_add (ha_sm.of_le (by norm_num)) (hb_sm.of_le (by norm_num)),
      show b = fun h ↦ u₀ * (mqRadialFactor σ c h)⁻¹ from rfl,
      iteratedDeriv_const_mul u₀ (hinv_sm.of_le (by norm_num)), ha1, hi1]; ring
  · rw [hy_eq, iteratedDeriv_add (ha_sm.of_le (by norm_num)) (hb_sm.of_le (by norm_num)),
      show b = fun h ↦ u₀ * (mqRadialFactor σ c h)⁻¹ from rfl,
      iteratedDeriv_const_mul u₀ (hinv_sm.of_le (by norm_num)), ha2, hi2]; ring
  · rw [hy_eq, iteratedDeriv_add (ha_sm.of_le (by norm_num)) (hb_sm.of_le (by norm_num)),
      show b = fun h ↦ u₀ * (mqRadialFactor σ c h)⁻¹ from rfl,
      iteratedDeriv_const_mul u₀ (hinv_sm.of_le (by norm_num)), ha3, hi3]; ring

/-- Step error bound `|step - u_next| ≤ C * h ^ (p + 1)` from residual bound `≤ C * h ^ p`. -/
theorem step_error_of_res_le {uₙ u_next step C h : ℝ} {p : ℕ} (hh : 0 < h)
    (hres : |(u_next - uₙ) / h - (step - uₙ) / h| ≤ C * h ^ p) :
    |step - u_next| ≤ C * h ^ (p + 1) := by
  have hmul : |(u_next - uₙ) / h - (step - uₙ) / h| * h = |step - u_next| := by
    rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, abs_sub_comm]; congr 1; field_simp [hh.ne']; ring
  rw [← hmul]; exact (mul_le_mul_of_nonneg_right hres hh.le).trans_eq (by ring)

/-- Combined residual bound `≤ (C₁ + |b₂| * C₂ + |b₃| * C₃) * h ^ p` from polynomial matching. -/
theorem res_bound3 {u₀ u₁ inc P₁ k₂ P₂ k₃ P₃ b₁ b₂ b₃ f₀ C₁ C₂ C₃ h : ℝ} {p : ℕ}
    (hh : 0 < h) (hinc : inc = b₁ * f₀ + b₂ * k₂ + b₃ * k₃)
    (hid : (P₁ - u₀) / h - (b₁ * f₀ + b₂ * P₂ + b₃ * P₃) = 0)
    (h1 : |u₁ - P₁| ≤ C₁ * h ^ (p + 1)) (h2 : |k₂ - P₂| ≤ C₂ * h ^ p)
    (h3 : |k₃ - P₃| ≤ C₃ * h ^ p) :
    |(u₁ - u₀) / h - inc| ≤ (C₁ + |b₂| * C₂ + |b₃| * C₃) * h ^ p := by
  have hd : (u₁ - u₀) / h - inc = (u₁ - P₁) / h - b₂ * (k₂ - P₂) - b₃ * (k₃ - P₃) := by
    rw [hinc, ← sub_eq_zero, ← hid]; ring
  have b1 : |(u₁ - P₁) / h| ≤ C₁ * h ^ p := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]; exact h1.trans_eq (by ring)
  have b2 : |b₂ * (k₂ - P₂)| ≤ |b₂| * C₂ * h ^ p := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg b₂)
  have b3' : |b₃ * (k₃ - P₃)| ≤ |b₃| * C₃ * h ^ p := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg b₃)
  rw [hd]
  calc |(u₁ - P₁) / h - b₂ * (k₂ - P₂) - b₃ * (k₃ - P₃)|
      ≤ (|(u₁ - P₁) / h| + |b₂ * (k₂ - P₂)|) + |b₃ * (k₃ - P₃)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (C₁ * h ^ p + |b₂| * C₂ * h ^ p) + |b₃| * C₃ * h ^ p := add_le_add (add_le_add b1 b2) b3'
    _ = (C₁ + |b₂| * C₂ + |b₃| * C₃) * h ^ p := by ring

end RadialStageCalculus

end Papers.arxiv_2507_14474
