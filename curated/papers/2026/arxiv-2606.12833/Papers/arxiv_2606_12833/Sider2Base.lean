module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2606_12833.OrderRaising
public import Papers.arxiv_2606_12833.SiderLogExpansion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# SIDER2 Base Estimate in Filtered Divided-Error Form

Formalizes Section 5 (`\label{sec:sider2_base_filtered}`, Proposition `\label{prop:q_sider2_base}`)
of Shingyu Leung, *A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation*
(`arXiv:2606.12833`), under standard Lean axioms:
- Leading-order asymptotics $E_{\mathrm{loc}}(\gamma, 2, s, \xi, h) = -\frac{h^3}{6} \Pi_2(\xi)
  \Omega_3(s) + O(|h|^4)$ (`isBigO_siderLocalError_two_leading`), derived from the Lagrange
  quadratic interpolation remainder of the affine part and collinear vanishing of the cubic BCH
  commutator correction on $X_{i+m}^{(1)} = (m - \xi) h \Omega_1(s)$.
- Filtered divided-error factorization $E_{\mathrm{loc}}(\gamma, 2, s, \xi, h) = h^3 \Pi_2(\xi)
  C_2(s, \xi, h)$ (`exists_isLocalDividedError_siderLocalError_two`), with $C_2$ degree-filtered
  and $C_2(s_0, 0, 0) = -\frac{1}{6} \Omega_3(s_0)$.
- Uniform $O(|h|)$ convergence $C_2(\theta h, \theta - i, h) = -\frac{1}{6} \Omega_3(\theta h) +
  O(|h|)$ and uniform $O(|h|^3)$ spherical geodesic distance estimate
  $d_{S^2}(\gamma(\theta h), P_i^{[2]}(\theta; h)) \le C |h|^3$ on bounded $\theta$-intervals
  (`sider2_base_estimate`, Proposition `\label{prop:q_sider2_base}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Asymptotics ContDiff Nat Quaternion

namespace Papers.arxiv_2606_12833

section LeadingAsymptotics

private lemma isBigO_diff_sub_linear_of_isBigO_cube
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hG : ContDiffAt ℝ 3 G 0)
    (hG_cube : G =O[𝓝 (0 : E)] fun x : E ↦ ‖x‖ ^ 3)
    {u w : ℝ → E}
    (hu : u =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h|)
    (hdiff : (fun h : ℝ ↦ w h - u h) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ 2) :
    (fun h : ℝ ↦ G (w h) - G (u h)) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ 4 := by
  have hG0 : G 0 = 0 :=
    tendsto_nhds_unique hG.continuousAt.tendsto
      (hG_cube.trans_tendsto ((continuous_norm.pow 3).tendsto' 0 0 (by simp)))
  have hG_o1 : G =o[𝓝 (0 : E)] fun x : E ↦ ‖x‖ := by
    refine hG_cube.trans_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : E) (Real.sqrt_pos.mpr hc)] with x hx
    have hx' : ‖x‖ < Real.sqrt c := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hxsq : ‖x‖ ^ 2 ≤ c := ((Real.lt_sqrt (norm_nonneg x)).mp hx').le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (norm_nonneg x), pow_succ]
    exact mul_le_mul_of_nonneg_right hxsq (norm_nonneg x)
  have hG_o2 : G =o[𝓝 (0 : E)] fun x : E ↦ ‖x‖ ^ 2 := by
    refine hG_cube.trans_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with x hx
    have hx' : ‖x‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ']
    exact mul_le_mul_of_nonneg_right hx'.le (sq_nonneg _)
  have hDG0 : fderiv ℝ G 0 = 0 := by
    have hlin := (hG.differentiableAt (by decide)).hasFDerivAt
    have ho : fderiv ℝ G 0 =o[𝓝 (0 : E)] fun x : E ↦ x := by
      have hsub := hG_o1.sub (by simpa [hG0] using hlin.isLittleO.norm_right)
      rw [Asymptotics.isLittleO_iff] at hsub ⊢
      intro c hc
      filter_upwards [hsub hc] with x hx
      simpa using hx
    ext v
    by_contra hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hv (by simp [hv0])
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp ho
        (div_pos (norm_pos_iff.mpr hv) (mul_pos (by norm_num : (0 : ℝ) < 2) hv_pos)))
    let t := δ / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    have hmem : t • v ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖v‖ = δ / 2 := by dsimp only [t]; field_simp [hv_pos.ne']
        _ < δ := half_lt_self hδ
    have hlt := hball hmem
    change ‖fderiv ℝ G 0 (t • v)‖ ≤ (‖fderiv ℝ G 0 v‖ / (2 * ‖v‖)) * ‖t • v‖ at hlt
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlt
    have hcancel : (‖fderiv ℝ G 0 v‖ / (2 * ‖v‖)) * (t * ‖v‖) =
        (1 / 2 : ℝ) * (t * ‖fderiv ℝ G 0 v‖) := by field_simp [hv_pos.ne']
    linarith [mul_pos ht_pos (norm_pos_iff.mpr hv)]
  obtain ⟨U, hU, hUg⟩ := hG.contDiffOn le_rfl (by decide)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let B := Metric.ball (0 : E) r
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBg : ContDiffOn ℝ 3 G B := hUg.mono hball
  have hDG_B : ContDiffOn ℝ 2 (fderiv ℝ G) B := hBg.fderiv_of_isOpen hBo le_rfl
  have hD2G_B : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ G)) B := hDG_B.fderiv_of_isOpen hBo le_rfl
  have hD2G0 : fderiv ℝ (fderiv ℝ G) 0 = 0 := by
    have hD2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ G)) 0 :=
      hD2G_B.continuousOn.continuousAt (hBo.mem_nhds (Metric.mem_ball_self hr))
    have htay2 : (fun x : E ↦ G x - ((2 : ℝ)⁻¹) • (fderiv ℝ (fderiv ℝ G) 0 x x)) =o[𝓝 (0 : E)]
        fun x : E ↦ ‖x‖ ^ 2 := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hD2_bound⟩ := Metric.continuousAt_iff.mp hD2_cont ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hr hδ₁)] with x hx
      have hxB : x ∈ B := Metric.ball_subset_ball (min_le_left _ _) hx
      have hxδ₁ : dist x 0 < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
      let hfun : ℝ → F := fun t ↦ G (t • x) - ((t ^ 2 / 2 : ℝ)) • (fderiv ℝ (fderiv ℝ G) 0 x x)
      let dhfun : ℝ → F := fun t ↦ fderiv ℝ G (t • x) x - t • (fderiv ℝ (fderiv ℝ G) 0 x x)
      have hh_seg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • x ∈ B := by
        intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
        have hx_r : ‖x‖ < r := by simpa [B] using hxB
        calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ = ‖x‖ := one_mul _
          _ < r := hx_r
      have hdh_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt dhfun (fderiv ℝ (fderiv ℝ G) (t • x) x x - fderiv ℝ (fderiv ℝ G) 0 x x) t := by
        intro t ht
        have hd2 := ((hDG_B.contDiffAt (hBo.mem_nhds (hh_seg t ht))).differentiableAt
          (by decide)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
          simpa [Function.id_def] using (hasDerivAt_id t).smul_const x
        have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (s • x) x)
            (fderiv ℝ (fderiv ℝ G) (t • x) x x) t :=
          (ContinuousLinearMap.apply ℝ F x).hasFDerivAt.comp_hasDerivAt t
            (hd2.comp_hasDerivAt t hline)
        have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ (fderiv ℝ G) 0 x x)
            (fderiv ℝ (fderiv ℝ G) 0 x x) t := by
          simpa using (hasDerivAt_id t).smul_const (fderiv ℝ (fderiv ℝ G) 0 x x)
        exact h1.sub h2
      have hdh_bound : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖dhfun t‖ ≤ ε * ‖x‖ ^ 2 := by
        intro t ht
        have ht01 : 0 ≤ t ∧ t ≤ 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
        have hseg_sub : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            ‖fderiv ℝ (fderiv ℝ G) (s • x) x x - fderiv ℝ (fderiv ℝ G) 0 x x‖ ≤ ε * ‖x‖ ^ 2 := by
          intro s hs; rw [Set.uIcc_of_le ht01.1] at hs
          have hsx : dist (s • x) 0 < δ₁ := by
            rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
            calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hs.2.trans ht01.2) (norm_nonneg _)
              _ = ‖x‖ := one_mul _
              _ < δ₁ := by simpa using hxδ₁
          have hlt := hD2_bound hsx; rw [dist_eq_norm] at hlt
          have hclm := ((fderiv ℝ (fderiv ℝ G) (s • x) - fderiv ℝ (fderiv ℝ G) 0) x).le_opNorm x
          have hclm2 := (fderiv ℝ (fderiv ℝ G) (s • x) - fderiv ℝ (fderiv ℝ G) 0).le_opNorm x
          simp only [sub_apply] at hclm
          calc ‖fderiv ℝ (fderiv ℝ G) (s • x) x x - fderiv ℝ (fderiv ℝ G) 0 x x‖
              ≤ ‖fderiv ℝ (fderiv ℝ G) (s • x) x - fderiv ℝ (fderiv ℝ G) 0 x‖ * ‖x‖ := hclm
            _ ≤ (‖fderiv ℝ (fderiv ℝ G) (s • x) - fderiv ℝ (fderiv ℝ G) 0‖ * ‖x‖) * ‖x‖ :=
                mul_le_mul_of_nonneg_right hclm2 (norm_nonneg _)
            _ ≤ (ε * ‖x‖) * ‖x‖ := by gcongr
            _ = ε * ‖x‖ ^ 2 := by ring
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ (hdh_deriv s (Set.uIcc_subset_uIcc_left ht hs)).hasDerivWithinAt)
          hseg_sub (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
        have hdh0 : dhfun 0 = 0 := by simp [dhfun, hDG0]
        rw [hdh0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht01.1] at hmvt
        calc ‖dhfun t‖ ≤ ε * ‖x‖ ^ 2 * t := hmvt
          _ ≤ ε * ‖x‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left ht01.2 (by positivity)
          _ = ε * ‖x‖ ^ 2 := mul_one _
      have hh_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt hfun (dhfun t) t := by
        intro t ht
        have hd1 := ((hBg.contDiffAt (hBo.mem_nhds (hh_seg t ht))).differentiableAt
          (by decide)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
          simpa [Function.id_def] using (hasDerivAt_id t).smul_const x
        have h1 : HasDerivAt (fun s : ℝ ↦ G (s • x)) (fderiv ℝ G (t • x) x) t :=
          hd1.comp_hasDerivAt t hline
        have h2 : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 / 2 : ℝ)) • (fderiv ℝ (fderiv ℝ G) 0 x x))
            (t • (fderiv ℝ (fderiv ℝ G) 0 x x)) t := by
          have hp := ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).smul_const
            (fderiv ℝ (fderiv ℝ G) 0 x x)
          convert hp using 1; congr 1; ring
        exact h1.sub h2
      have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hh_deriv t ht).hasDerivWithinAt) hdh_bound
        (convex_uIcc 0 1) Set.left_mem_uIcc Set.right_mem_uIcc
      have hh0 : hfun 0 = 0 := by simp [hfun, hG0]
      rw [hh0, sub_zero] at hmvt2
      have h1 : hfun 1 = G x - ((2 : ℝ)⁻¹) • (fderiv ℝ (fderiv ℝ G) 0 x x) := by simp [hfun]
      rw [h1, Real.norm_of_nonneg (by positivity)] at hmvt2
      exact hmvt2.trans_eq (by rw [Real.norm_of_nonneg (sq_nonneg _)]; ring)
    have hquad_o : (fun x : E ↦ ((2 : ℝ)⁻¹) • (fderiv ℝ (fderiv ℝ G) 0 x x)) =o[𝓝 (0 : E)]
        fun x : E ↦ ‖x‖ ^ 2 := by
      simpa using hG_o2.sub htay2
    ext v w
    have hdiag_zero : ∀ y : E, fderiv ℝ (fderiv ℝ G) 0 y y = 0 := by
      intro y; by_contra hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hy0 ↦ hy (by simp [hy0])
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (Asymptotics.isLittleO_iff.mp hquad_o
          (div_pos (norm_pos_iff.mpr hy)
            (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hy_pos))))
      let t := δ / (2 * ‖y‖)
      have ht_pos : 0 < t := div_pos hδ (by positivity)
      have hmem : t • y ∈ Metric.ball (0 : E) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖y‖ = δ / 2 := by dsimp only [t]; field_simp [hy_pos.ne']
          _ < δ := half_lt_self hδ
      have hlt := hball hmem
      change ‖((2 : ℝ)⁻¹) • fderiv ℝ (fderiv ℝ G) 0 (t • y) (t • y)‖ ≤
        (‖fderiv ℝ (fderiv ℝ G) 0 y y‖ / (4 * ‖y‖ ^ 2)) * ‖‖t • y‖ ^ 2‖ at hlt
      rw [map_smul (fderiv ℝ (fderiv ℝ G) 0) t y, smul_apply,
        map_smul ((fderiv ℝ (fderiv ℝ G) 0) y) t y,
        norm_smul, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ht_pos.le,
        Real.norm_of_nonneg (sq_nonneg _)] at hlt
      have hcancel : (‖fderiv ℝ (fderiv ℝ G) 0 y y‖ / (4 * ‖y‖ ^ 2)) * (t * ‖y‖) ^ 2 =
          (1 / 4 : ℝ) * (t ^ 2 * ‖fderiv ℝ (fderiv ℝ G) 0 y y‖) := by
        rw [div_mul_eq_mul_div, mul_pow]; field_simp [hy_pos.ne']
      have hlhs : (2 : ℝ)⁻¹ * (t * (t * ‖fderiv ℝ (fderiv ℝ G) 0 y y‖)) =
          (1 / 2 : ℝ) * (t ^ 2 * ‖fderiv ℝ (fderiv ℝ G) 0 y y‖) := by ring
      linarith [mul_pos (sq_pos_of_pos ht_pos) (norm_pos_iff.mpr hy)]
    have hsymm :=
      (hG.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; decide)).eq v w
    have hpol := hdiag_zero (v + w)
    simp only [map_add, add_apply, hdiag_zero, zero_add, add_zero, hsymm] at hpol
    have h2 : (2 : ℝ) • fderiv ℝ (fderiv ℝ G) 0 w v = 0 := by rw [two_smul]; exact hpol
    rw [hsymm]; exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hD3_cont : ContinuousAt (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) 0 :=
    (ContDiffOn.fderiv_of_isOpen (m := 0) hD2G_B hBo le_rfl).continuousOn.continuousAt
      (hBo.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨δ₁, hδ₁, hD3_bound⟩ := Metric.continuousAt_iff.mp hD3_cont 1 zero_lt_one
  let L₃ := ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) 0‖ + 1
  let δ := min r δ₁
  have hδ : 0 < δ := lt_min hr hδ₁
  have hD2_quad : ∀ x ∈ Metric.ball (0 : E) δ, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ L₃ * ‖x‖ := fun x hx ↦ by
    have hmvt := (convex_ball (0 : E) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hD2G_B.contDiffAt (hBo.mem_nhds
        (Metric.ball_subset_ball (min_le_left _ _) hz))).differentiableAt (by decide))
      (fun z hz ↦ by
        have hlt := hD3_bound (Metric.ball_subset_ball (min_le_right _ _) hz)
        rw [dist_eq_norm] at hlt
        change ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z‖ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) 0‖ + 1
        linarith [norm_sub_norm_le (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) 0)])
      (Metric.mem_ball_self hδ) hx
    simpa [hD2G0] using hmvt
  have hDG_quad : ∀ x ∈ Metric.ball (0 : E) δ, ‖fderiv ℝ G x‖ ≤ L₃ * ‖x‖ ^ 2 := fun x hx ↦ by
    have hx_lt : ‖x‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • x ∈ Metric.ball (0 : E) δ := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (((hDG_B.contDiffAt (hBo.mem_nhds
        (Metric.ball_subset_ball (min_le_left _ _) (hseg t ht)))).differentiableAt
        (by decide)).hasFDerivAt.comp_hasDerivAt t (by
          simpa [Function.id_def] using (hasDerivAt_id t).smul_const x)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht01 : 0 ≤ t ∧ t ≤ 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
        have h1 := (fderiv ℝ (fderiv ℝ G) (t • x)).le_opNorm x
        have h2 := hD2_quad (t • x) (hseg t ht)
        rw [norm_smul, Real.norm_of_nonneg ht01.1] at h2
        calc ‖fderiv ℝ (fderiv ℝ G) (t • x) x‖ ≤ ‖fderiv ℝ (fderiv ℝ G) (t • x)‖ * ‖x‖ := h1
          _ ≤ (L₃ * (t * ‖x‖)) * ‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ ≤ (L₃ * (1 * ‖x‖)) * ‖x‖ := by gcongr; exact ht01.2
          _ = L₃ * ‖x‖ ^ 2 := by ring)
      (convex_uIcc 0 1) Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [hDG0] using hmvt
  obtain ⟨cu, hcu⟩ := hu.bound
  obtain ⟨cd, hcd⟩ := hdiff.bound
  set Cu := max cu 0
  set Cd := max cd 0
  have hu_tend : Tendsto u (𝓝 (0 : ℝ)) (𝓝 0) :=
    hu.trans_tendsto (continuous_abs.tendsto' 0 0 (by simp))
  have hw_tend : Tendsto w (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ ↦ w h - u h) (𝓝 (0 : ℝ)) (𝓝 0) :=
      hdiff.trans_tendsto ((continuous_abs.pow 2).tendsto' 0 0 (by simp))
    simpa using h1.add hu_tend
  rw [Asymptotics.isBigO_iff]
  refine ⟨L₃ * (Cu + Cd) ^ 2 * Cd, ?_⟩
  filter_upwards [hcu, hcd, hu_tend (Metric.ball_mem_nhds 0 hδ),
    hw_tend (Metric.ball_mem_nhds 0 hδ),
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using zero_lt_one)]
    with h h1 h2 hub hwb hh1
  rw [Real.norm_of_nonneg (by positivity)] at h1 h2 ⊢
  have hu_le : ‖u h‖ ≤ Cu * |h| :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hd_le : ‖w h - u h‖ ≤ Cd * |h| ^ 2 :=
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hseg : ∀ z ∈ segment ℝ (u h) (w h), z ∈ Metric.ball (0 : E) δ := fun z hz ↦
    (convex_ball (0 : E) δ).segment_subset hub hwb hz
  have hdiff_seg : ∀ z ∈ Metric.ball (0 : E) δ, DifferentiableAt ℝ G z := fun z hz ↦
    (hBg.contDiffAt (hBo.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hz))).differentiableAt
      (by decide)
  have hnorm_seg : ∀ z ∈ segment ℝ (u h) (w h), ‖fderiv ℝ G z‖ ≤ L₃ * ((Cu + Cd) * |h|) ^ 2 := by
    intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hz_norm : ‖a • u h + b • w h‖ ≤ (Cu + Cd) * |h| := by
      have hw_eq : w h = u h + (w h - u h) := by abel
      have hcomb : a • u h + b • w h = u h + b • (w h - u h) := by
        conv_lhs => rw [hw_eq]
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
      rw [hcomb]
      have hpow2 : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h, hh1]
      calc ‖u h + b • (w h - u h)‖ ≤ ‖u h‖ + ‖b • (w h - u h)‖ := norm_add_le _ _
        _ = ‖u h‖ + b * ‖w h - u h‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
        _ ≤ Cu * |h| + 1 * (Cd * |h| ^ 2) := by gcongr; linarith
        _ ≤ Cu * |h| + Cd * |h| := by rw [one_mul]; nlinarith [show 0 ≤ Cd by positivity]
        _ = (Cu + Cd) * |h| := by ring
    calc ‖fderiv ℝ G (a • u h + b • w h)‖ ≤ L₃ * ‖a • u h + b • w h‖ ^ 2 :=
          hDG_quad _ (hseg _ ⟨a, b, ha, hb, hab, rfl⟩)
      _ ≤ L₃ * ((Cu + Cd) * |h|) ^ 2 := by gcongr
  have hmvt := (convex_segment (u h) (w h)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ hdiff_seg z (hseg z hz)) hnorm_seg
    (left_mem_segment ℝ (u h) (w h)) (right_mem_segment ℝ (u h) (w h))
  calc ‖G (w h) - G (u h)‖ ≤ L₃ * ((Cu + Cd) * |h|) ^ 2 * ‖w h - u h‖ := hmvt
    _ ≤ L₃ * ((Cu + Cd) * |h|) ^ 2 * (Cd * |h| ^ 2) := by gcongr
    _ = L₃ * (Cu + Cd) ^ 2 * Cd * |h| ^ 4 := by ring

/-- Pointwise $O(|h|^4)$ leading-error asymptotics of SIDER-2
(Proposition `\ref{prop:q_sider2_base}`):
$E_{\mathrm{loc}}(\gamma, 2, s, \xi, h) = -\frac{h^3}{6} \Pi_2(\xi) \Omega_3(s) + O(|h|^4)$. -/
theorem isBigO_siderLocalError_two_leading {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) (s ξ : ℝ) :
    (fun h : ℝ ↦ siderLocalError γ 2 s ξ h - (-(h ^ 3 / 6) * nodalVal 2 ξ) • logTaylorCoeff γ 3 s)
      =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ 4 := by
  let Ω₁ := logTaylorCoeff γ 1 s
  let Ω₂ := logTaylorCoeff γ 2 s
  let Ω₃ := logTaylorCoeff γ 3 s
  let X : ℕ → ℝ → ℍ := fun m h ↦ logData γ s (((m : ℝ) - ξ) * h)
  let Xlin : ℕ → ℝ → ℍ := fun m h ↦ (((m : ℝ) - ξ) * h) • Ω₁
  let Xcub : ℕ → ℝ → ℍ := fun m h ↦
    (((m : ℝ) - ξ) * h) • Ω₁ + ((1 / 2 : ℝ) * (((m : ℝ) - ξ) * h) ^ 2) • Ω₂ +
      ((1 / 6 : ℝ) * (((m : ℝ) - ξ) * h) ^ 3) • Ω₃
  have hX_cub : ∀ m : ℕ, (fun h : ℝ ↦ X m h - Xcub m h) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ 4 := by
    intro m
    have ht := isBigO_logData_sub_taylorSum hγ s ((m : ℝ) - ξ) 3
    have hsum_eq : ∀ h : ℝ,
        ∑ ℓ ∈ Finset.range 4, (((ℓ.factorial : ℝ)⁻¹ * ((m : ℝ) - ξ) ^ ℓ) * h ^ ℓ) •
          logTaylorCoeff γ ℓ s = Xcub m h := by
      intro h
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
        mul_one, one_mul, logTaylorCoeff_zero, smul_zero, zero_add]
      dsimp only [Xcub, Ω₁, Ω₂, Ω₃]
      have hf2 : ((2 : ℕ).factorial : ℝ)⁻¹ = 1 / 2 := by norm_num
      have hf3 : ((3 : ℕ).factorial : ℝ)⁻¹ = 1 / 6 := by norm_num
      rw [hf2, hf3]; congr 1 <;> [congr 1; skip] <;> congr 1 <;> ring
    simpa only [X, hsum_eq] using ht
  have hX_lin : ∀ m : ℕ, (fun h : ℝ ↦ X m h - Xlin m h) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ 2 := by
    intro m
    have ht := isBigO_logData_sub_taylorSum hγ s ((m : ℝ) - ξ) 1
    have hsum_eq : ∀ h : ℝ,
        ∑ ℓ ∈ Finset.range 2, (((ℓ.factorial : ℝ)⁻¹ * ((m : ℝ) - ξ) ^ ℓ) * h ^ ℓ) •
          logTaylorCoeff γ ℓ s = Xlin m h := by
      intro h; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [Xlin, Ω₁]
    simpa only [X, hsum_eq] using ht
  let G : ℍ × ℍ × ℍ → ℍ := fun p ↦ sider2Bch ξ p.1 p.2.1 p.2.2 - affSider2 p.1 p.2.1 p.2.2 ξ
  have hG_cd : ContDiffAt ℝ ∞ G (0, 0, 0) := by
    have h1 := (contDiffAt_sider2Bch ξ).comp ((0 : ℍ), (0 : ℍ), (0 : ℍ))
      (contDiffAt_const.prodMk contDiffAt_id)
    have haff_cd : ContDiff ℝ ∞ (fun p : ℍ × ℍ × ℍ ↦ affSider2 p.1 p.2.1 p.2.2 ξ) := by
      simp_rw [affSider2_eq_lagrange]
      exact ((contDiff_fst.const_smul _).add
        ((contDiff_fst.comp contDiff_snd).const_smul _)).add
        ((contDiff_snd.comp contDiff_snd).const_smul _)
    exact h1.sub haff_cd.contDiffAt
  have hG_cube : G =O[𝓝 ((0, 0, 0) : ℍ × ℍ × ℍ)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖ ^ 3 := by
    obtain ⟨C₀, _, δ₀, hδ₀, hrem⟩ := exists_bchSlerpRem_bound (M := max |ξ / 2| 2) (by positivity)
    have hM1 : |ξ / 2| ≤ max |ξ / 2| 2 := le_max_left _ _
    have hM2 : |(2 : ℝ)| ≤ max |ξ / 2| 2 := by rw [abs_of_pos (by norm_num)]; exact le_max_right _ _
    have hstep_cube : ∀ {lam : ℝ} (_ : |lam| ≤ max |ξ / 2| 2) {U V : ℍ × ℍ × ℍ → ℍ},
        (U =O[𝓝 (0, 0, 0)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖) →
        (V =O[𝓝 (0, 0, 0)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖) →
        (fun p ↦ bchSlerpRem lam (U p) (V p)) =O[𝓝 (0, 0, 0)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖ ^ 3 := by
      intro lam hlam U V hU hV
      obtain ⟨cU, hcU⟩ := hU.bound; obtain ⟨cV, hcV⟩ := hV.bound
      set CU := max cU 0; set CV := max cV 0
      have hUt := hU.trans_tendsto (continuous_norm.tendsto' 0 0 (by simp))
      have hVt := hV.trans_tendsto (continuous_norm.tendsto' 0 0 (by simp))
      rw [Asymptotics.isBigO_iff]; refine ⟨C₀ * (CU + CV) ^ 3, ?_⟩
      filter_upwards [hcU, hcV, hUt.norm.eventually_lt tendsto_const_nhds (by simpa using hδ₀),
        hVt.norm.eventually_lt tendsto_const_nhds (by simpa using hδ₀)] with p hUp hVp hUn hVn
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hUp hVp
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : ‖U p‖ ≤ CU * ‖p‖ :=
        hUp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have h2 : ‖V p‖ ≤ CV * ‖p‖ :=
        hVp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hcube : (‖U p‖ + ‖V p‖) ^ 3 ≤ (CU + CV) ^ 3 * ‖p‖ ^ 3 := by
        have hsum : ‖U p‖ + ‖V p‖ ≤ (CU + CV) * ‖p‖ := by linarith
        calc (‖U p‖ + ‖V p‖) ^ 3 ≤ ((CU + CV) * ‖p‖) ^ 3 :=
              pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum 3
          _ = (CU + CV) ^ 3 * ‖p‖ ^ 3 := by ring
      calc ‖bchSlerpRem lam (U p) (V p)‖ ≤ C₀ * (‖U p‖ + ‖V p‖) ^ 3 :=
            hrem lam hlam (U p) (V p) hUn hVn
        _ ≤ C₀ * ((CU + CV) ^ 3 * ‖p‖ ^ 3) := by gcongr
        _ = C₀ * (CU + CV) ^ 3 * ‖p‖ ^ 3 := by ring
    have hstep_lin : ∀ {lam : ℝ} (_ : |lam| ≤ max |ξ / 2| 2) {U V : ℍ × ℍ × ℍ → ℍ},
        (U =O[𝓝 (0, 0, 0)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖) →
        (V =O[𝓝 (0, 0, 0)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖) →
        (fun p ↦ bchSlerp lam (U p) (V p)) =O[𝓝 (0, 0, 0)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖ := by
      intro lam hlam U V hU hV
      have hc3 := hstep_cube hlam hU hV
      have hc1 : (fun p ↦ bchSlerpRem lam (U p) (V p)) =O[𝓝 (0, 0, 0)]
          fun p : ℍ × ℍ × ℍ ↦ ‖p‖ := by
        refine hc3.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
        filter_upwards [Metric.ball_mem_nhds ((0, 0, 0) : ℍ × ℍ × ℍ) one_pos] with p hp
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (norm_nonneg _), one_mul]
        have hp1 : ‖p‖ < 1 := by
          simpa [Metric.mem_ball, Prod.dist_eq, Prod.norm_def, dist_zero_right] using hp
        have hsq : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
        calc ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ := by ring
          _ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg p)
          _ = ‖p‖ := one_mul _
      simpa [bchSlerpRem_def] using
        hc1.add ((hU.const_smul_left (1 - lam)).add (hV.const_smul_left lam))
    have hp0_lin : (fun p : ℍ × ℍ × ℍ ↦ p.1) =O[𝓝 (0, 0, 0)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖ :=
      Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), one_mul]; exact le_max_left _ _⟩
    have hp1_lin : (fun p : ℍ × ℍ × ℍ ↦ p.2.1) =O[𝓝 (0, 0, 0)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖ :=
      Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), one_mul]
        exact (le_max_left _ _).trans (le_max_right _ _)⟩
    have hp2_lin : (fun p : ℍ × ℍ × ℍ ↦ p.2.2) =O[𝓝 (0, 0, 0)] fun p : ℍ × ℍ × ℍ ↦ ‖p‖ :=
      Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), one_mul]
        exact (le_max_right _ _).trans (le_max_right _ _)⟩
    have hA_cube := hstep_cube hM2 hp2_lin hp1_lin
    have hB_cube := hstep_cube hM2 hp0_lin hp1_lin
    have hA_lin := hstep_lin hM2 hp2_lin hp1_lin
    have hB_lin := hstep_lin hM2 hp0_lin hp1_lin
    have hL_rem := hstep_cube hM1 hp0_lin hA_lin
    have hR_rem := hstep_cube hM1 hB_lin hp2_lin
    have hO_rem := hstep_cube hM1 (hstep_lin hM1 hp0_lin hA_lin) (hstep_lin hM1 hB_lin hp2_lin)
    have hG_decomp : ∀ p : ℍ × ℍ × ℍ, G p =
        bchSlerpRem (ξ / 2)
          (bchSlerp (ξ / 2) p.1 (bchSlerp 2 p.2.2 p.2.1))
          (bchSlerp (ξ / 2) (bchSlerp 2 p.1 p.2.1) p.2.2) +
        (1 - ξ / 2) • bchSlerpRem (ξ / 2) p.1 (bchSlerp 2 p.2.2 p.2.1) +
        (ξ / 2) • bchSlerpRem (ξ / 2) (bchSlerp 2 p.1 p.2.1) p.2.2 +
        ((1 - ξ / 2) * (ξ / 2)) • bchSlerpRem 2 p.2.2 p.2.1 +
        ((ξ / 2) * (1 - ξ / 2)) • bchSlerpRem 2 p.1 p.2.1 := by
      intro p; dsimp only [G]; rw [sider2Bch_def, affSider2_eq_lagrange]
      simp only [bchSlerpRem_def]; module
    rw [show G = fun p ↦
        bchSlerpRem (ξ / 2)
          (bchSlerp (ξ / 2) p.1 (bchSlerp 2 p.2.2 p.2.1))
          (bchSlerp (ξ / 2) (bchSlerp 2 p.1 p.2.1) p.2.2) +
        (1 - ξ / 2) • bchSlerpRem (ξ / 2) p.1 (bchSlerp 2 p.2.2 p.2.1) +
        (ξ / 2) • bchSlerpRem (ξ / 2) (bchSlerp 2 p.1 p.2.1) p.2.2 +
        ((1 - ξ / 2) * (ξ / 2)) • bchSlerpRem 2 p.2.2 p.2.1 +
        ((ξ / 2) * (1 - ξ / 2)) • bchSlerpRem 2 p.1 p.2.1 by funext p; exact hG_decomp p]
    exact (((hO_rem.add (hL_rem.const_smul_left (1 - ξ / 2))).add
      (hR_rem.const_smul_left (ξ / 2))).add
      (hA_cube.const_smul_left ((1 - ξ / 2) * (ξ / 2)))).add
      (hB_cube.const_smul_left ((ξ / 2) * (1 - ξ / 2)))
  have hu_lin : (fun h : ℝ ↦ (Xlin 0 h, Xlin 1 h, Xlin 2 h)) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max (|(0 : ℝ) - ξ| * ‖Ω₁‖) (max (|(1 : ℝ) - ξ| * ‖Ω₁‖) (|(2 : ℝ) - ξ| * ‖Ω₁‖)),
      Filter.Eventually.of_forall fun h ↦ ?_⟩
    rw [Real.norm_of_nonneg (abs_nonneg _), Prod.norm_def, Prod.norm_def]
    simp only [Xlin, norm_smul, Real.norm_eq_abs, abs_mul, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    have h0 : |(0 : ℝ) - ξ| * |h| * ‖Ω₁‖ = (|(0 : ℝ) - ξ| * ‖Ω₁‖) * |h| := by ring
    have h1 : |(1 : ℝ) - ξ| * |h| * ‖Ω₁‖ = (|(1 : ℝ) - ξ| * ‖Ω₁‖) * |h| := by ring
    have h2 : |(2 : ℝ) - ξ| * |h| * ‖Ω₁‖ = (|(2 : ℝ) - ξ| * ‖Ω₁‖) * |h| := by ring
    rw [h0, h1, h2, ← max_mul_of_nonneg _ _ (abs_nonneg _), ← max_mul_of_nonneg _ _ (abs_nonneg _)]
  have hdiff_quad : (fun h : ℝ ↦ (X 0 h, X 1 h, X 2 h) - (Xlin 0 h, Xlin 1 h, Xlin 2 h))
      =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ 2 := by
    obtain ⟨c0, hc0⟩ := (hX_lin 0).bound; obtain ⟨c1, hc1⟩ := (hX_lin 1).bound
    obtain ⟨c2, hc2⟩ := (hX_lin 2).bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨max (max c0 0) (max (max c1 0) (max c2 0)), ?_⟩
    filter_upwards [hc0, hc1, hc2] with h h0 h1 h2
    rw [Real.norm_of_nonneg (by positivity)] at h0 h1 h2 ⊢
    simp only [Prod.mk_sub_mk, Prod.norm_def]
    exact max_le (h0.trans (mul_le_mul_of_nonneg_right ((le_max_left c0 0).trans (le_max_left _ _))
      (by positivity))) (max_le
        (h1.trans (mul_le_mul_of_nonneg_right
          (((le_max_left c1 0).trans (le_max_left _ _)).trans (le_max_right _ _)) (by positivity)))
        (h2.trans (mul_le_mul_of_nonneg_right
          (((le_max_left c2 0).trans (le_max_right _ _)).trans (le_max_right _ _))
            (by positivity))))
  have hG_pert := isBigO_diff_sub_linear_of_isBigO_cube
    (hG_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hG_cube hu_lin hdiff_quad
  have hG_lin_zero : (fun h : ℝ ↦ G (Xlin 0 h, Xlin 1 h, Xlin 2 h)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [sider2Bch_smul_eq_affSider2 ξ Ω₁] with h hh
    simp only [G, Xlin, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hh, sub_self, Pi.zero_apply]
  have hG_X_bigO : (fun h : ℝ ↦ G (X 0 h, X 1 h, X 2 h)) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ 4 := by
    refine hG_pert.congr' ?_ EventuallyEq.rfl
    filter_upwards [hG_lin_zero] with h hh; simp [hh]
  have haff_err : (fun h : ℝ ↦ affSider2 (X 0 h) (X 1 h) (X 2 h) ξ -
      affSider2 (Xcub 0 h) (Xcub 1 h) (Xcub 2 h) ξ) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ 4 := by
    have hsub : ∀ h : ℝ, affSider2 (X 0 h) (X 1 h) (X 2 h) ξ -
        affSider2 (Xcub 0 h) (Xcub 1 h) (Xcub 2 h) ξ =
        ((ξ - 1) * (ξ - 2) / 2) • (X 0 h - Xcub 0 h) +
        (-ξ * (ξ - 2)) • (X 1 h - Xcub 1 h) +
        (ξ * (ξ - 1) / 2) • (X 2 h - Xcub 2 h) := by
      intro h; simp only [affSider2_eq_lagrange, smul_sub]; abel
    simp_rw [hsub]
    exact (((hX_cub 0).const_smul_left ((ξ - 1) * (ξ - 2) / 2)).add
      ((hX_cub 1).const_smul_left (-ξ * (ξ - 2)))).add
      ((hX_cub 2).const_smul_left (ξ * (ξ - 1) / 2))
  have hev_bch : (fun h : ℝ ↦ siderLocalError γ 2 s ξ h) =ᶠ[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ sider2Bch ξ (X 0 h) (X 1 h) (X 2 h) := by
    have hcont : Continuous (fun h : ℝ ↦ (s, ξ, h)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (eventually_siderLocalError_two_eq_sider2Bch hγ s ξ)] with h hh
    simpa [X] using hh
  refine (hG_X_bigO.add haff_err).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_bch] with h hh
  have hcub_val : affSider2 (Xcub 0 h) (Xcub 1 h) (Xcub 2 h) ξ =
      (-(h ^ 3 / 6) * nodalVal 2 ξ) • Ω₃ := by
    simpa [Xcub] using affSider2_taylor3 Ω₁ Ω₂ Ω₃ ξ h
  rw [hh, ← hcub_val]; dsimp only [G]; abel

end LeadingAsymptotics

section FilteredDividedErrorBase

private lemma exists_contDiffAt_bchSlerp_half_u
    {U W : ℝ × ℝ × ℝ → ℍ} {s₀ : ℝ}
    (hU : ContDiffAt ℝ ∞ U (s₀, 0, 0)) (hW : ContDiffAt ℝ ∞ W (s₀, 0, 0))
    (hU0 : U (s₀, 0, 0) = 0) (hW0 : W (s₀, 0, 0) = 0)
    (hUW_zero : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), U (p.1, p.2, 0) = W (p.1, p.2, 0)) :
    ∃ S : ℝ × ℝ × ℝ → ℍ, ContDiffAt ℝ ∞ S (s₀, 0, 0) ∧
      (∀ ξ₀ : ℝ, ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
        S (q.1, q.2.1 * q.2.2, q.2.2) =
          bchSlerp (q.2.1 / 2) (U (q.1, q.2.1 * q.2.2, q.2.2)) (W (q.1, q.2.1 * q.2.2, q.2.2))) ∧
      ((∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0),
          deriv (fun h : ℝ ↦ U (p.1, p.2, h)) 0 = deriv (fun h : ℝ ↦ W (p.1, p.2, h)) 0) →
        ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), S (p.1, p.2, 0) = U (p.1, p.2, 0)) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  let B : ℝ × ℝ × ℝ → ℍ := fun x ↦ bch (-U x) (W x)
  have hB_cd : ContDiffAt ℝ ∞ B (s₀, 0, 0) := by
    have hmem : NormedSpace.exp (-U (s₀, 0, 0)) * NormedSpace.exp (W (s₀, 0, 0)) ∈
        Metric.eball (1 : ℍ) 1 := by
      rw [hU0, hW0, neg_zero, NormedSpace.exp_zero, mul_one]
      exact Metric.mem_eball_self zero_lt_one
    exact (((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem hmem).contDiffAt).comp
      (s₀, 0, 0) (((NormedSpace.exp_analytic (-U (s₀, 0, 0))).contDiffAt.comp (s₀, 0, 0)
        hU.neg).mul ((NormedSpace.exp_analytic (W (s₀, 0, 0))).contDiffAt.comp (s₀, 0, 0) hW))
  have hB_zero : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), B (p.1, p.2, 0) = 0 := by
    filter_upwards [hUW_zero] with p hp; simp [B, hp]
  obtain ⟨Z, hZ_cd, hB_fac⟩ := exists_contDiffAt_h_smul hB_cd hB_zero
  let S : ℝ × ℝ × ℝ → ℍ := fun x ↦ bch (U x) ((x.2.1 / 2) • Z x)
  have hS_cd : ContDiffAt ℝ ∞ S (s₀, 0, 0) := by
    have hmem : NormedSpace.exp (U (s₀, 0, 0)) * NormedSpace.exp (((0 : ℝ) / 2) • Z (s₀, 0, 0)) ∈
        Metric.eball (1 : ℍ) 1 := by
      rw [hU0]; simp [Metric.mem_eball_self zero_lt_one]
    exact (((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem hmem).contDiffAt).comp
      (s₀, 0, 0) (((NormedSpace.exp_analytic (U (s₀, 0, 0))).contDiffAt.comp (s₀, 0, 0) hU).mul
        ((NormedSpace.exp_analytic (((0 : ℝ) / 2) • Z (s₀, 0, 0))).contDiffAt.comp (s₀, 0, 0)
          ((contDiff_fst.comp contDiff_snd |>.div_const 2).contDiffAt.smul hZ_cd)))
  refine ⟨S, hS_cd, ?_, ?_⟩
  · intro ξ₀
    let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1, q.2.1 * q.2.2, q.2.2)
    have hf_cont : Continuous f :=
      continuous_fst.prodMk
        (((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
    have hf0 : f (s₀, ξ₀, 0) = (s₀, 0, 0) := by simp [f]
    have hB_fac' : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (f (s₀, ξ₀, 0)), B x = x.2.2 • Z x := by rwa [hf0]
    filter_upwards [hf_cont.continuousAt.preimage_mem_nhds hB_fac'] with q hq
    dsimp only [S, f, B] at hq ⊢; rw [bchSlerp_def]
    rw [hq, ← mul_smul, show q.2.1 * q.2.2 / 2 = (q.2.1 / 2) * q.2.2 by ring]
  · intro hUW_deriv
    let Φ : ℍ × ℍ → ℍ := fun q ↦ bch q.1 q.2
    have hΦ_cd : ContDiffAt ℝ ∞ Φ (0, 0) := by
      have hmem : NormedSpace.exp (0 : ℍ) * NormedSpace.exp (0 : ℍ) ∈ Metric.eball (1 : ℍ) 1 := by
        simp [Metric.mem_eball_self zero_lt_one]
      exact (((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem hmem).contDiffAt).comp
        ((0 : ℍ), (0 : ℍ))
        (((NormedSpace.exp_analytic (0 : ℍ)).contDiffAt.comp ((0 : ℍ), (0 : ℍ))
          contDiff_fst.contDiffAt).mul
          ((NormedSpace.exp_analytic (0 : ℍ)).contDiffAt.comp ((0 : ℍ), (0 : ℍ))
            contDiff_snd.contDiffAt))
    have h1_le : ((1 : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    obtain ⟨V_Φ, hV_Φ_nhds, hΦ_on⟩ := (hΦ_cd.of_le h1_le).contDiffOn le_rfl (by simp)
    obtain ⟨O_Φ, hO_Φ_sub, hO_Φ_open, hO_Φ_0⟩ := mem_nhds_iff.mp hV_Φ_nhds
    obtain ⟨V_U, hV_U_nhds, hU_on⟩ := (hU.of_le h1_le).contDiffOn le_rfl (by simp)
    obtain ⟨O_U, hO_U_sub, hO_U_open, hO_U_0⟩ := mem_nhds_iff.mp hV_U_nhds
    obtain ⟨V_W, hV_W_nhds, hW_on⟩ := (hW.of_le h1_le).contDiffOn le_rfl (by simp)
    obtain ⟨O_W, hO_W_sub, hO_W_open, hO_W_0⟩ := mem_nhds_iff.mp hV_W_nhds
    obtain ⟨V_Z, hV_Z_nhds, hZ_on⟩ := (hZ_cd.of_le h1_le).contDiffOn le_rfl (by simp)
    obtain ⟨O_Z, hO_Z_sub, hO_Z_open, hO_Z_0⟩ := mem_nhds_iff.mp hV_Z_nhds
    have h_emb : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2, (0 : ℝ))) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have h_emb_at : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, p.2, (0 : ℝ))) (s₀, 0) :=
      h_emb.continuousAt
    have hU_emb_at : ContinuousAt (fun p : ℝ × ℝ ↦ U (p.1, p.2, 0)) (s₀, 0) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ ↦ (p.1, p.2, (0 : ℝ))) hU.continuousAt h_emb_at
    have hW_emb_at : ContinuousAt (fun p : ℝ × ℝ ↦ W (p.1, p.2, 0)) (s₀, 0) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ ↦ (p.1, p.2, (0 : ℝ))) hW.continuousAt h_emb_at
    have hU_small : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), ‖U (p.1, p.2, 0)‖ < Real.log 2 :=
      hU_emb_at.norm.eventually_lt continuousAt_const
        (by simpa [hU0] using Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have hpair_mem : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), (-U (p.1, p.2, 0), W (p.1, p.2, 0)) ∈ O_Φ := by
      have hpair_cont :
          ContinuousAt (fun p : ℝ × ℝ ↦ (-U (p.1, p.2, 0), W (p.1, p.2, 0))) (s₀, 0) :=
        hU_emb_at.neg.prodMk hW_emb_at
      exact hpair_cont.preimage_mem_nhds
        (by simpa [hU0, hW0] using hO_Φ_open.mem_nhds hO_Φ_0)
    obtain ⟨O_B, hO_B_sub, hO_B_open, hO_B_0⟩ := mem_nhds_iff.mp hB_fac
    filter_upwards [hUW_zero, hUW_deriv, hU_small, hpair_mem,
      h_emb_at.preimage_mem_nhds (hO_B_open.mem_nhds hO_B_0),
      h_emb_at.preimage_mem_nhds (hO_U_open.mem_nhds hO_U_0),
      h_emb_at.preimage_mem_nhds (hO_W_open.mem_nhds hO_W_0),
      h_emb_at.preimage_mem_nhds (hO_Z_open.mem_nhds hO_Z_0)]
      with p hp_eq hp_der hp_log hp_Φ hp_OB hp_OU hp_OW hp_OZ
    have hline_cont : Continuous (fun h : ℝ ↦ (p.1, p.2, h)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hline_diff : DifferentiableAt ℝ (fun h : ℝ ↦ (p.1, p.2, h)) 0 :=
      (differentiableAt_const p.1).prodMk ((differentiableAt_const p.2).prodMk differentiableAt_id)
    have hp_fac : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), B (p.1, p.2, h) = h • Z (p.1, p.2, h) := by
      have hpre := hline_cont.continuousAt.preimage_mem_nhds (hO_B_open.mem_nhds hp_OB)
      filter_upwards [hpre] with h hh
      exact hO_B_sub hh
    have hUh_diff : DifferentiableAt ℝ (fun h : ℝ ↦ U (p.1, p.2, h)) 0 :=
      (((hU_on.mono hO_U_sub).contDiffAt (hO_U_open.mem_nhds hp_OU)).differentiableAt
        (by simp)).comp (0 : ℝ) hline_diff
    have hWh_diff : DifferentiableAt ℝ (fun h : ℝ ↦ W (p.1, p.2, h)) 0 :=
      (((hW_on.mono hO_W_sub).contDiffAt (hO_W_open.mem_nhds hp_OW)).differentiableAt
        (by simp)).comp (0 : ℝ) hline_diff
    have hZh_diff : DifferentiableAt ℝ (fun h : ℝ ↦ Z (p.1, p.2, h)) 0 :=
      (((hZ_on.mono hO_Z_sub).contDiffAt (hO_Z_open.mem_nhds hp_OZ)).differentiableAt
        (by simp)).comp (0 : ℝ) hline_diff
    let u := U (p.1, p.2, 0)
    let v := deriv (fun h : ℝ ↦ U (p.1, p.2, h)) 0
    have hΦ_diff : DifferentiableAt ℝ Φ (-u, u) := by
      have hp_Φ' : (-u, u) ∈ O_Φ := by simpa [u, hp_eq] using hp_Φ
      exact ((hΦ_on.mono hO_Φ_sub).contDiffAt (hO_Φ_open.mem_nhds hp_Φ')).differentiableAt (by simp)
    have hker : fderiv ℝ Φ (-u, u) (-v, v) = 0 := by
      have hdiag : HasDerivAt (fun t : ℝ ↦ (-u + t • (-v), u + t • v)) (-v, v) 0 :=
        HasDerivAt.prodMk
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add (-u))
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u)
      have hfd0 : HasFDerivAt Φ (fderiv ℝ Φ (-u, u)) (-u + (0 : ℝ) • (-v), u + (0 : ℝ) • v) := by
        simpa using hΦ_diff.hasFDerivAt
      have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hdiag
      have hzero : (Φ ∘ fun t : ℝ ↦ (-u + t • (-v), u + t • v)) = fun _ ↦ 0 := by
        funext t
        have heq_neg : -u + t • (-v) = -(u + t • v) := by rw [smul_neg, neg_add]
        dsimp only [Function.comp_def, Φ]; rw [heq_neg, bch_neg_self]
      rw [hzero] at hcomp
      exact hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : ℍ))
    have hB_der0 : deriv (fun h : ℝ ↦ B (p.1, p.2, h)) 0 = 0 := by
      have hpair_der : HasDerivAt (fun h : ℝ ↦ (-U (p.1, p.2, h), W (p.1, p.2, h))) (-v, v) 0 := by
        have hW_hd : HasDerivAt (fun h : ℝ ↦ W (p.1, p.2, h)) v 0 := by
          simpa [v, hp_der] using hWh_diff.hasDerivAt
        exact hUh_diff.hasDerivAt.neg.prodMk hW_hd
      have hΦ_diff' : DifferentiableAt ℝ Φ (-U (p.1, p.2, 0), W (p.1, p.2, 0)) := by
        simpa [u, hp_eq] using hΦ_diff
      have hcomp := hΦ_diff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpair_der
      have hfd_eq : fderiv ℝ Φ (-U (p.1, p.2, 0), W (p.1, p.2, 0)) (-v, v) = 0 := by
        simpa [u, hp_eq] using hker
      rw [hfd_eq] at hcomp
      exact hcomp.deriv
    have hZ0 : Z (p.1, p.2, 0) = 0 := by
      have hsmul_der : HasDerivAt (fun h : ℝ ↦ h • Z (p.1, p.2, h)) (Z (p.1, p.2, 0)) 0 := by
        convert (hasDerivAt_id (0 : ℝ)).smul hZh_diff.hasDerivAt using 1
        · rfl
        · simp
      have hB_der_Z : deriv (fun h : ℝ ↦ B (p.1, p.2, h)) 0 = Z (p.1, p.2, 0) := by
        rw [Filter.EventuallyEq.deriv_eq hp_fac]; exact hsmul_der.deriv
      rw [hB_der0] at hB_der_Z
      exact hB_der_Z.symm
    dsimp only [S]
    rw [hZ0, smul_zero]
    exact bch_zero_right hp_log

private lemma hasDerivAt_bchSlerp_two_of_eq
    {U V : ℝ → ℍ} {u U' V' : ℍ} (hu : ‖u‖ < Real.log 2)
    (hU0 : U 0 = u) (hV0 : V 0 = u)
    (hU : HasDerivAt U U' 0) (hV : HasDerivAt V V' 0) :
    HasDerivAt (fun h : ℝ ↦ bchSlerp 2 (U h) (V h)) ((1 - 2 : ℝ) • U' + (2 : ℝ) • V') 0 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  let R : ℍ × ℍ → ℍ := fun q ↦ bchSlerpRem 2 q.1 q.2
  have hR_cd : ContDiffAt ℝ ∞ R (u, u) := by
    have hmem1 : NormedSpace.exp (-u) * NormedSpace.exp u ∈ Metric.eball (1 : ℍ) 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl u).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]; exact Metric.mem_eball_self zero_lt_one
    have hB_cd : ContDiffAt ℝ ∞ (fun q : ℍ × ℍ ↦ bch (-q.1) q.2) (u, u) :=
      (((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem hmem1).contDiffAt).comp
        (u, u) (((NormedSpace.exp_analytic (-u)).contDiffAt.comp (u, u)
          contDiff_fst.contDiffAt.neg).mul
          ((NormedSpace.exp_analytic u).contDiffAt.comp (u, u) contDiff_snd.contDiffAt))
    have hmem2 : NormedSpace.exp u * NormedSpace.exp ((2 : ℝ) • bch (-u) u) ∈
        Metric.eball (1 : ℍ) 1 := by
      rw [bch_neg_self, smul_zero, NormedSpace.exp_zero, mul_one]
      have hle : ‖NormedSpace.exp u - 1‖ ≤ Real.exp ‖u‖ - 1 := by
        have h1 : NormedSpace.exp u - 1 = ∑' n : ℕ, (((n + 1)! : ℝ)⁻¹) • u ^ (n + 1) := by
          rw [congrFun (NormedSpace.exp_eq_tsum ℝ) u,
            (NormedSpace.expSeries_summable' (𝕂 := ℝ) u).tsum_eq_zero_add]; simp
        have h2 : Real.exp ‖u‖ - 1 = ∑' n : ℕ, (((n + 1)! : ℝ)⁻¹) * ‖u‖ ^ (n + 1) := by
          rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖u‖).tsum_eq,
            (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖u‖).summable.tsum_eq_zero_add]
          simp [smul_eq_mul]
        rw [h1, h2]
        have hs1 := (summable_nat_add_iff 1).mpr (NormedSpace.expSeries_summable' (𝕂 := ℝ) u)
        have hs2 :=
          (summable_nat_add_iff 1).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖u‖).summable
        refine (norm_tsum_le_tsum_norm hs1.norm).trans (hs1.norm.tsum_le_tsum (fun n ↦ ?_) hs2)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_pow]
      have hexp_lt : Real.exp ‖u‖ < 2 :=
        (Real.exp_lt_exp.mpr hu).trans_eq (Real.exp_log (by norm_num))
      rw [Metric.mem_eball, edist_dist, dist_eq_norm, ENNReal.ofReal_lt_one]; linarith
    have hS_cd : ContDiffAt ℝ ∞ (fun q : ℍ × ℍ ↦ bchSlerp 2 q.1 q.2) (u, u) :=
      (((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem hmem2).contDiffAt).comp
        (u, u) (((NormedSpace.exp_analytic u).contDiffAt.comp (u, u) contDiff_fst.contDiffAt).mul
          ((NormedSpace.exp_analytic ((2 : ℝ) • bch (-u) u)).contDiffAt.comp (u, u)
            (hB_cd.const_smul (2 : ℝ))))
    exact hS_cd.sub ((contDiff_fst.contDiffAt.const_smul (1 - 2 : ℝ)).add
      (contDiff_snd.contDiffAt.const_smul (2 : ℝ)))
  have hR_diff : DifferentiableAt ℝ R (u, u) := hR_cd.differentiableAt (by simp)
  have hR_diag1 : fderiv ℝ R (u, u) (U', U') = 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ (u + t • U', u + t • U')) (U', U') 0 :=
      HasDerivAt.prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const U').const_add u)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const U').const_add u)
    have hfd0 : HasFDerivAt R (fderiv ℝ R (u, u)) (u + (0 : ℝ) • U', u + (0 : ℝ) • U') := by
      simpa using hR_diff.hasFDerivAt
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hline
    have hev0 : (fun _ : ℝ ↦ (0 : ℍ)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ R (u + t • U', u + t • U') := by
      have hlt : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖u + t • U'‖ < Real.log 2 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.norm.eventually_lt
          continuousAt_const (by simpa using hu)
      filter_upwards [hlt] with t ht
      dsimp only [R]; rw [bchSlerpRem_def, bchSlerp_def]
      rw [bch_neg_self, smul_zero, bch_zero_right ht, sub_smul, one_smul]
      abel
    exact (hcomp.congr_of_eventuallyEq hev0).unique (hasDerivAt_const (0 : ℝ) (0 : ℍ))
  have hR_diag2 : fderiv ℝ R (u, u) (0, V' - U') = 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ (u, u + t • (V' - U'))) (0, V' - U') 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) u)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V' - U')).const_add u)
    have hfd0 : HasFDerivAt R (fderiv ℝ R (u, u)) (u, u + (0 : ℝ) • (V' - U')) := by
      simpa using hR_diff.hasFDerivAt
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hline
    have hdiag_f := hasFDerivAt_bchSlerpRem_diag_zero (lam := 2) (X := u) hu
    have hline2 : HasDerivAt (fun t : ℝ ↦ t • (V' - U')) (V' - U') 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (V' - U')
    have hdiag_f' : HasFDerivAt (fun Y : ℍ ↦ bchSlerpRem 2 u (u + Y))
        (0 : ℍ →L[ℝ] ℍ) ((0 : ℝ) • (V' - U')) := by
      simpa using hdiag_f
    have hc := hdiag_f'.comp_hasDerivAt (0 : ℝ) hline2
    simp only [zero_apply] at hc
    exact hcomp.unique hc
  have hR_ker : fderiv ℝ R (u, u) (U', V') = 0 := by
    have hsplit : (U', V') = (U', U') + (0, V' - U') := by ext <;> simp
    rw [hsplit, map_add, hR_diag1, hR_diag2, add_zero]
  have hpair : HasDerivAt (fun h : ℝ ↦ (U h, V h)) (U', V') 0 := hU.prodMk hV
  have hR_diff' : DifferentiableAt ℝ R (U 0, V 0) := by simpa [hU0, hV0] using hR_diff
  have hR_comp : HasDerivAt (fun h : ℝ ↦ R (U h, V h)) 0 0 := by
    have hc := hR_diff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpair
    have hfd_eq : fderiv ℝ R (U 0, V 0) (U', V') = 0 := by simpa [hU0, hV0] using hR_ker
    rwa [hfd_eq] at hc
  have hlin : HasDerivAt (fun h : ℝ ↦ (1 - 2 : ℝ) • U h + (2 : ℝ) • V h)
      ((1 - 2 : ℝ) • U' + (2 : ℝ) • V') 0 :=
    (hU.const_smul (1 - 2 : ℝ)).add (hV.const_smul (2 : ℝ))
  have hsum := hlin.add hR_comp
  rw [add_zero] at hsum
  convert hsum using 1
  funext h; simp only [Pi.add_apply, R]; rw [bchSlerpRem_def]; abel

private lemma exists_qPoly_iteratedDeriv_comp_mul (r : ℕ)
    {f : ℝ × ℝ → ℍ} (hf : ContDiffAt ℝ r f (0, 0)) :
    ∃ q : QPoly, qPolyDegLe q r ∧
      ∀ ξ : ℝ, iteratedDeriv r (fun h : ℝ ↦ f (ξ * h, h)) 0 = evalQPoly ξ q := by
  induction r generalizing f with
  | zero =>
    exact ⟨constQPoly (f (0, 0)), qPolyDegLe_constQPoly _, fun ξ ↦ by simp [evalQPoly_constQPoly]⟩
  | succ r ih =>
    let ψ₁ : ℝ × ℝ → ℍ := fun z ↦ fderiv ℝ f z (1, 0)
    let ψ₂ : ℝ × ℝ → ℍ := fun z ↦ fderiv ℝ f z (0, 1)
    obtain ⟨U, hU, hUf⟩ := hf.contDiffOn le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hV0⟩ := mem_nhds_iff.mp hU
    have hψ₁ : ContDiffAt ℝ r ψ₁ (0, 0) :=
      (((hUf.mono hVU).fderiv_of_isOpen hVo le_rfl).clm_apply contDiffOn_const).contDiffAt
        (hVo.mem_nhds hV0)
    have hψ₂ : ContDiffAt ℝ r ψ₂ (0, 0) :=
      (((hUf.mono hVU).fderiv_of_isOpen hVo le_rfl).clm_apply contDiffOn_const).contDiffAt
        (hVo.mem_nhds hV0)
    obtain ⟨q₁, hq₁_deg, hq₁_eq⟩ := ih hψ₁
    obtain ⟨q₂, hq₂_deg, hq₂_eq⟩ := ih hψ₂
    refine ⟨(Polynomial.X : Polynomial ℝ) • q₁ + q₂, ?_, fun ξ ↦ ?_⟩
    · exact qPolyDegLe_add
        (by simpa [Nat.add_comm 1 r] using
          qPolyDegLe_smul (p := (Polynomial.X : Polynomial ℝ)) Polynomial.natDegree_X_le hq₁_deg)
        (qPolyDegLe_mono hq₂_deg (Nat.le_succ r))
    have hder_eq : deriv (fun h : ℝ ↦ f (ξ * h, h)) =ᶠ[𝓝 (0 : ℝ)]
        fun h : ℝ ↦ ξ • ψ₁ (ξ * h, h) + ψ₂ (ξ * h, h) := by
      have hline_cont : Continuous (fun h : ℝ ↦ (ξ * h, h)) :=
        (continuous_const.mul continuous_id).prodMk continuous_id
      filter_upwards [hline_cont.continuousAt.preimage_mem_nhds
        (by simpa using hVo.mem_nhds hV0 : V ∈ 𝓝 ((ξ * (0 : ℝ), (0 : ℝ))))] with h hh
      have hfd := (((hUf.mono hVU).contDiffAt (hVo.mem_nhds hh)).differentiableAt
        (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ (ξ * t, t)) (ξ, 1) h := by
        simpa using ((hasDerivAt_id h).const_mul ξ).prodMk (hasDerivAt_id h)
      have hc : HasDerivAt (fun t : ℝ ↦ f (ξ * t, t)) (fderiv ℝ f (ξ * h, h) (ξ, 1)) h := by
        simpa [Function.comp_def] using
          (hfd.comp (f := fun t : ℝ ↦ (ξ * t, t)) h hline.hasFDerivAt).hasDerivAt
      have hsplit : fderiv ℝ f (ξ * h, h) (ξ, 1) =
          ξ • ψ₁ (ξ * h, h) + ψ₂ (ξ * h, h) := by
        have hvec : (ξ, (1 : ℝ)) = ξ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hvec, map_add, map_smul]
      rw [hc.deriv, hsplit]
    have hline_cd : ContDiff ℝ r (fun t : ℝ ↦ (ξ * t, t)) :=
      (contDiff_const.mul contDiff_id).prodMk contDiff_id
    have hψ₁_line : ContDiffAt ℝ r (fun t : ℝ ↦ ψ₁ (ξ * t, t)) 0 :=
      ContDiffAt.comp (g := ψ₁) (f := fun t : ℝ ↦ (ξ * t, t)) (0 : ℝ)
        (by simpa using hψ₁) hline_cd.contDiffAt
    have hψ₂_line : ContDiffAt ℝ r (fun t : ℝ ↦ ψ₂ (ξ * t, t)) 0 :=
      ContDiffAt.comp (g := ψ₂) (f := fun t : ℝ ↦ (ξ * t, t)) (0 : ℝ)
        (by simpa using hψ₂) hline_cd.contDiffAt
    rw [iteratedDeriv_succ', hder_eq.iteratedDeriv_eq r,
      iteratedDeriv_fun_add (hψ₁_line.const_smul ξ) hψ₂_line,
      iteratedDeriv_fun_const_smul_field, hq₁_eq ξ, hq₂_eq ξ, map_add, evalQPoly_smul,
      Polynomial.eval_X]

private lemma iteratedDeriv_comp_mul_eq_zero
    {g : ℝ × ℝ × ℝ → ℍ} {s : ℝ} {r : ℕ}
    (hg : ContDiffAt ℝ r g (s, 0, 0)) (ξ₀ : ℝ) :
    iteratedDeriv (r + 1)
      (fun ξ : ℝ ↦ iteratedDeriv r (fun h : ℝ ↦ g (s, ξ * h, h)) 0) ξ₀ = 0 := by
  have hφ : ContDiffAt ℝ r (fun z : ℝ × ℝ ↦ g (s, z.1, z.2)) (0, 0) :=
    hg.comp ((0 : ℝ), (0 : ℝ))
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffAt
  obtain ⟨q, hq_deg, hq_eq⟩ := exists_qPoly_iteratedDeriv_comp_mul r hφ
  have heq : (fun ξ : ℝ ↦ iteratedDeriv r (fun h : ℝ ↦ g (s, ξ * h, h)) 0) =
      fun ξ : ℝ ↦ evalQPoly ξ q := funext hq_eq
  rw [heq]
  have hpoly_zero : ∀ (p : Polynomial ℝ) (v : ℍ), p.natDegree ≤ r →
      iteratedDeriv (r + 1) (fun u : ℝ ↦ p.eval u • v) ξ₀ = 0 := fun p v hp ↦ by
    have hpow_zero : ∀ (w : ℍ) (n i : ℕ), i < n →
        ∀ u : ℝ, iteratedDeriv n (fun t : ℝ ↦ t ^ i • w) u = 0 := by
      intro w n
      induction n with
      | zero => intro i hi; exact (Nat.not_lt_zero _ hi).elim
      | succ n ihn =>
        intro i hi u
        rcases i with _ | i
        · simp [iteratedDeriv_const]
        · have hd : deriv (fun t : ℝ ↦ t ^ (i + 1) • w) =
              fun t : ℝ ↦ ((i + 1 : ℕ) : ℝ) • (t ^ i • w) := by
            funext t
            exact (((hasDerivAt_pow (i + 1) t).smul_const w).deriv).trans (by simp [mul_smul])
          rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_const_smul_field,
            ihn i (Nat.succ_lt_succ_iff.mp hi) u, smul_zero]
    rw [show (fun u : ℝ ↦ p.eval u • v) =
        fun u : ℝ ↦ ∑ i ∈ Finset.range (r + 1), u ^ i • (p.coeff i • v) by
      funext u; rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) u, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, mul_smul],
      iteratedDeriv_fun_sum fun i _ ↦
        (((contDiff_id.pow i).smul_const _).contDiffAt).of_le le_top]
    exact Finset.sum_eq_zero fun i hi ↦
      hpow_zero (p.coeff i • v) (r + 1) i (Finset.mem_range.mp hi) ξ₀
  rcases hq_deg with ⟨hre, hi, hj, hk⟩
  have hsplit : (fun u : ℝ ↦ evalQPoly u q) = fun u : ℝ ↦
      q.re.eval u • (1 : ℍ) + q.imI.eval u • (⟨0, 1, 0, 0⟩ : ℍ) +
      q.imJ.eval u • (⟨0, 0, 1, 0⟩ : ℍ) + q.imK.eval u • (⟨0, 0, 0, 1⟩ : ℍ) := by
    funext u; ext <;> simp [evalQPoly_re, evalQPoly_imI, evalQPoly_imJ, evalQPoly_imK]
  rw [hsplit]
  have hcd : ∀ (p : Polynomial ℝ) (v : ℍ), ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun u : ℝ ↦ p.eval u • v) ξ₀ := fun p v ↦ by
    have heq : (fun u : ℝ ↦ p.eval u • v) =
        fun u : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), u ^ i • (p.coeff i • v) := by
      funext u; rw [Polynomial.eval_eq_sum_range u, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, mul_smul]
    rw [heq]
    exact (ContDiff.sum fun i _ ↦ (contDiff_id.pow i).smul_const _).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_add (((hcd q.re 1).add (hcd q.imI _)).add (hcd q.imJ _)) (hcd q.imK _),
    iteratedDeriv_fun_add ((hcd q.re 1).add (hcd q.imI _)) (hcd q.imJ _),
    iteratedDeriv_fun_add (hcd q.re 1) (hcd q.imI _), hpoly_zero q.re 1 hre,
    hpoly_zero q.imI _ hi, hpoly_zero q.imJ _ hj, hpoly_zero q.imK _ hk]
  simp

@[irreducible]
private noncomputable def bchSlerpTriple (p : ℝ × ℍ × ℍ) : ℍ :=
  bchSlerp p.1 p.2.1 p.2.2

private theorem contDiffAt_bchSlerpTriple (lam₀ : ℝ) :
    ContDiffAt ℝ ∞ bchSlerpTriple (lam₀, 0, 0) := by
  unfold bchSlerpTriple
  exact contDiffAt_bchSlerp_triple lam₀

/-- **Filtered SIDER2 divided-error representation and leading coefficient**
(Section 5, Proposition `\label{prop:q_sider2_base}`):
For a smooth spherical curve $\gamma : \mathbb{R} \to S^2$ and any base point $s_0 \in \mathbb{R}$,
there exists a smooth quotient map $C_2 : \mathbb{R} \times \mathbb{R} \times \mathbb{R} \to
\mathbb{H}$ such that:
1. `IsLocalDividedError 2 (fun p ↦ siderLocalError γ 2 p.1 p.2.1 p.2.2) C₂ s₀ ξ₀` holds for
   **every** $\xi_0 \in \mathbb{R}$ simultaneously;
2. The leading coefficient at $(s_0, 0, 0)$ is $C_2(s_0, 0, 0) = -\frac{1}{6} \Omega_3(s_0)$. -/
theorem exists_isLocalDividedError_siderLocalError_two {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) (s₀ : ℝ) :
    ∃ C₂ : ℝ × ℝ × ℝ → ℍ,
      (∀ ξ₀ : ℝ, IsLocalDividedError 2
        (fun p : ℝ × ℝ × ℝ ↦ siderLocalError γ 2 p.1 p.2.1 p.2.2) C₂ s₀ ξ₀) ∧
      (∀ᶠ s : ℝ in 𝓝 s₀, C₂ (s, 0, 0) = -(1 / 6 : ℝ) • logTaylorCoeff γ 3 s) ∧
      (∃ g₂ : ℝ × ℝ × ℝ → ℍ, ContDiffAt ℝ ∞ g₂ (s₀, 0, 0) ∧
        ∀ q : ℝ × ℝ × ℝ, C₂ q = g₂ (q.1, q.2.1 * q.2.2, q.2.2)) := by
  let Y : ℕ → ℝ × ℝ × ℝ → ℍ := fun m x ↦ logData γ x.1 ((m : ℝ) * x.2.2 - x.2.1)
  have hY_cd : ∀ m : ℕ, ContDiffAt ℝ ∞ (Y m) (s₀, 0, 0) := fun m ↦ by
    have harg_eq : (fun x : ℝ × ℝ × ℝ ↦ (x.1, (m : ℝ) * x.2.2 - x.2.1)) (s₀, (0 : ℝ), (0 : ℝ)) =
        (s₀, 0) := by simp
    have hlog_s : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ logData γ p.1 p.2)
        ((fun x : ℝ × ℝ × ℝ ↦ (x.1, (m : ℝ) * x.2.2 - x.2.1)) (s₀, (0 : ℝ), (0 : ℝ))) := by
      rw [harg_eq]; exact contDiffAt_logData hγ s₀
    exact ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ logData γ p.1 p.2)
      (f := fun x : ℝ × ℝ × ℝ ↦ (x.1, (m : ℝ) * x.2.2 - x.2.1)) (s₀, (0 : ℝ), (0 : ℝ)) hlog_s
      (contDiff_fst.prodMk ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sub
        (contDiff_fst.comp contDiff_snd))).contDiffAt
  have hY0 : ∀ m : ℕ, Y m (s₀, 0, 0) = 0 := fun m ↦ by simp [Y]
  let A : ℝ × ℝ × ℝ → ℍ := fun x ↦ bchSlerpTriple (2, Y 2 x, Y 1 x)
  let B : ℝ × ℝ × ℝ → ℍ := fun x ↦ bchSlerpTriple (2, Y 0 x, Y 1 x)
  have hA_eq : (fun x : ℝ × ℝ × ℝ ↦ ((2 : ℝ), Y 2 x, Y 1 x)) (s₀, 0, 0) = (2, 0, 0) := by
    simp [hY0]
  have hB_eq : (fun x : ℝ × ℝ × ℝ ↦ ((2 : ℝ), Y 0 x, Y 1 x)) (s₀, 0, 0) = (2, 0, 0) := by
    simp [hY0]
  have htrA : ContDiffAt ℝ ∞ bchSlerpTriple
      ((fun x : ℝ × ℝ × ℝ ↦ ((2 : ℝ), Y 2 x, Y 1 x)) (s₀, 0, 0)) := by
    rw [hA_eq]; exact contDiffAt_bchSlerpTriple 2
  have htrB : ContDiffAt ℝ ∞ bchSlerpTriple
      ((fun x : ℝ × ℝ × ℝ ↦ ((2 : ℝ), Y 0 x, Y 1 x)) (s₀, 0, 0)) := by
    rw [hB_eq]; exact contDiffAt_bchSlerpTriple 2
  have hA_cd : ContDiffAt ℝ ∞ A (s₀, 0, 0) :=
    htrA.comp (s₀, 0, 0) (contDiffAt_const.prodMk ((hY_cd 2).prodMk (hY_cd 1)))
  have hB_cd : ContDiffAt ℝ ∞ B (s₀, 0, 0) :=
    htrB.comp (s₀, 0, 0) (contDiffAt_const.prodMk ((hY_cd 0).prodMk (hY_cd 1)))
  have hA0 : A (s₀, 0, 0) = 0 := by
    dsimp only [A]; unfold bchSlerpTriple; simp [hY0, bchSlerp_def, bch_def]
  have hB0 : B (s₀, 0, 0) = 0 := by
    dsimp only [B]; unfold bchSlerpTriple; simp [hY0, bchSlerp_def, bch_def]
  have hflip_at : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, -p.2)) (s₀, 0) :=
    (continuous_fst.prodMk continuous_snd.neg).continuousAt
  have hlog_comp_at : ContinuousAt (fun p : ℝ × ℝ ↦ logData γ p.1 (-p.2)) (s₀, 0) := by
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ ↦ (p.1, -p.2))
      (by simpa using (contDiffAt_logData hγ s₀).continuousAt :
        ContinuousAt (fun p : ℝ × ℝ ↦ logData γ p.1 p.2) (s₀, -(0 : ℝ))) hflip_at
  have hlog_small : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), ‖logData γ p.1 (-p.2)‖ < Real.log 2 :=
    hlog_comp_at.norm.eventually_lt continuousAt_const
      (by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hYA_zero : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), Y 0 (p.1, p.2, 0) = A (p.1, p.2, 0) := by
    filter_upwards [hlog_small] with p hp
    dsimp only [A, Y]; unfold bchSlerpTriple
    simp only [mul_zero, zero_sub, bchSlerp_def, bch_neg_self, smul_zero]
    exact (bch_zero_right hp).symm
  have hBY_zero : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), B (p.1, p.2, 0) = Y 2 (p.1, p.2, 0) := by
    filter_upwards [hlog_small] with p hp
    dsimp only [B, Y]; unfold bchSlerpTriple
    simp only [mul_zero, zero_sub, bchSlerp_def, bch_neg_self, smul_zero]
    exact bch_zero_right hp
  obtain ⟨V_ld, hV_ld_nhds, hld_on⟩ :=
    ((contDiffAt_logData hγ s₀).of_le (by exact_mod_cast le_top : ((1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn
      le_rfl (by simp)
  obtain ⟨O_ld, hO_ld_sub, hO_ld_open, hO_ld_0⟩ := mem_nhds_iff.mp hV_ld_nhds
  have hO_ld_mem : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), (p.1, -p.2) ∈ O_ld :=
    hflip_at.preimage_mem_nhds (by simpa using hO_ld_open.mem_nhds hO_ld_0)
  have hY_der : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), ∀ j : ℕ,
      HasDerivAt (fun h : ℝ ↦ Y j (p.1, p.2, h))
        ((j : ℝ) • fderiv ℝ (fun z : ℝ × ℝ ↦ logData γ z.1 z.2) (p.1, -p.2) (0, 1)) 0 := by
    filter_upwards [hO_ld_mem] with p hp j
    have hld_diff : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ logData γ z.1 z.2) (p.1, -p.2) :=
      ((hld_on.mono hO_ld_sub).contDiffAt (hO_ld_open.mem_nhds hp)).differentiableAt (by simp)
    have harg : HasDerivAt (fun h : ℝ ↦ (p.1, (j : ℝ) * h - p.2)) (0, (j : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) p.1)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (j : ℝ)).sub_const p.2)
    have hfd0 : HasFDerivAt (fun z : ℝ × ℝ ↦ logData γ z.1 z.2)
        (fderiv ℝ (fun z : ℝ × ℝ ↦ logData γ z.1 z.2) (p.1, -p.2)) (p.1, (j : ℝ) * 0 - p.2) := by
      simpa using hld_diff.hasFDerivAt
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) harg
    have hvec : ((0 : ℝ), (j : ℝ)) = (j : ℝ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_smul] at hcomp
    exact hcomp
  have hYA_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0),
      deriv (fun h : ℝ ↦ Y 0 (p.1, p.2, h)) 0 = deriv (fun h : ℝ ↦ A (p.1, p.2, h)) 0 := by
    filter_upwards [hlog_small, hY_der] with p hp hYd
    have h0 : deriv (fun h : ℝ ↦ Y 0 (p.1, p.2, h)) 0 = 0 := by simpa using (hYd 0).deriv
    have hA_hd := hasDerivAt_bchSlerp_two_of_eq hp (by simp [Y]) (by simp [Y]) (hYd 2) (hYd 1)
    have hA_der : deriv (fun h : ℝ ↦ A (p.1, p.2, h)) 0 = 0 := by
      have heq : (fun h : ℝ ↦ A (p.1, p.2, h)) =
          fun h ↦ bchSlerp 2 (Y 2 (p.1, p.2, h)) (Y 1 (p.1, p.2, h)) := by
        funext h; dsimp only [A]; unfold bchSlerpTriple; rfl
      rw [heq, hA_hd.deriv]; simp only [Nat.cast_ofNat, Nat.cast_one]; module
    rw [h0, hA_der]
  have hBY_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0),
      deriv (fun h : ℝ ↦ B (p.1, p.2, h)) 0 = deriv (fun h : ℝ ↦ Y 2 (p.1, p.2, h)) 0 := by
    filter_upwards [hlog_small, hY_der] with p hp hYd
    have h2 : deriv (fun h : ℝ ↦ Y 2 (p.1, p.2, h)) 0 =
        (2 : ℝ) • fderiv ℝ (fun z : ℝ × ℝ ↦ logData γ z.1 z.2) (p.1, -p.2) (0, 1) :=
      (hYd 2).deriv
    have hB_hd := hasDerivAt_bchSlerp_two_of_eq hp (by simp [Y]) (by simp [Y]) (hYd 0) (hYd 1)
    have hB_der : deriv (fun h : ℝ ↦ B (p.1, p.2, h)) 0 =
        (2 : ℝ) • fderiv ℝ (fun z : ℝ × ℝ ↦ logData γ z.1 z.2) (p.1, -p.2) (0, 1) := by
      have heq : (fun h : ℝ ↦ B (p.1, p.2, h)) =
          fun h ↦ bchSlerp 2 (Y 0 (p.1, p.2, h)) (Y 1 (p.1, p.2, h)) := by
        funext h; dsimp only [B]; unfold bchSlerpTriple; rfl
      rw [heq, hB_hd.deriv]; simp only [Nat.cast_zero, Nat.cast_one]; module
    rw [hB_der, h2]
  obtain ⟨L, hL_cd, hL_eval, hL_zero_imp⟩ :=
    exists_contDiffAt_bchSlerp_half_u (hY_cd 0) hA_cd (hY0 0) hA0 hYA_zero
  obtain ⟨R, hR_cd, hR_eval, hR_zero_imp⟩ :=
    exists_contDiffAt_bchSlerp_half_u hB_cd (hY_cd 2) hB0 (hY0 2) hBY_zero
  have hL_zero := hL_zero_imp hYA_deriv
  have hR_zero := hR_zero_imp hBY_deriv
  have hLR_zero : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), L (p.1, p.2, 0) = R (p.1, p.2, 0) := by
    filter_upwards [hL_zero, hR_zero, hBY_zero] with p hL hR hBY
    rw [hL, hR, hBY]; simp [Y]
  obtain ⟨F₂, hF₂_cd, hF₂_eval, _⟩ :=
    exists_contDiffAt_bchSlerp_half_u hL_cd hR_cd
      (by rw [hL_zero.self_of_nhds]; simp [Y])
      (by rw [hR_zero.self_of_nhds, hBY_zero.self_of_nhds]; simp [Y]) hLR_zero
  have hall_ξ : ∀ ξ₀ : ℝ, ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
      F₂ (x.1, x.2.1 * x.2.2, x.2.2) = siderLocalError γ 2 x.1 x.2.1 x.2.2 := by
    intro ξ₀
    filter_upwards [hF₂_eval ξ₀, hL_eval ξ₀, hR_eval ξ₀,
      eventually_siderLocalError_two_eq_sider2Bch hγ s₀ ξ₀] with x hxF hxL hxR hxs
    rw [hxF, hxL, hxR, hxs, sider2Bch_def]
    have hY_eq : ∀ j : ℕ, Y j (x.1, x.2.1 * x.2.2, x.2.2) =
        logData γ x.1 (((j : ℝ) - x.2.1) * x.2.2) := fun j ↦ by
      dsimp only [Y]; congr 1; ring
    dsimp only [A, B]; unfold bchSlerpTriple
    simp only [hY_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hF₂_nodal : ∀ m : ℕ, m ≤ 2 →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), F₂ (p.1, (m : ℝ) * p.2, p.2) = 0 := by
    intro m hm
    let ψ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, (m : ℝ), p.2)
    have hψ_cont : Continuous ψ :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have hall_m : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (ψ (s₀, 0)),
        F₂ (x.1, x.2.1 * x.2.2, x.2.2) = siderLocalError γ 2 x.1 x.2.1 x.2.2 :=
      hall_ξ (m : ℝ)
    filter_upwards [hψ_cont.continuousAt.preimage_mem_nhds hall_m,
      eventually_siderLocalError_two_nodal_zero hγ s₀ m hm] with p hp1 hp2
    rw [hp1, hp2]
  obtain ⟨g₂, hg₂_cd, hF₂_fac⟩ := exists_contDiffAt_nodal_smul 2 hF₂_cd hF₂_nodal
  let psi : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1, q.2.1 * q.2.2, q.2.2)
  have hpsi_cd : ContDiff ℝ ∞ psi :=
    contDiff_fst.prodMk
      (((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))
  let C₂ : ℝ × ℝ × ℝ → ℍ := fun q ↦ g₂ (psi q)
  refine ⟨C₂, fun ξ₀ ↦ ?_, ?_, ⟨g₂, hg₂_cd, fun _ ↦ rfl⟩⟩
  · have hpsi0 : psi (s₀, ξ₀, 0) = (s₀, 0, 0) := by simp [psi]
    have hC₂_cd : ContDiffAt ℝ ∞ C₂ (s₀, ξ₀, 0) :=
      (by rwa [hpsi0] : ContDiffAt ℝ ∞ g₂ (psi (s₀, ξ₀, 0))).comp (s₀, ξ₀, 0) hpsi_cd.contDiffAt
    refine ⟨hC₂_cd, ?_, ?_⟩
    · have hF₂_fac' : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (psi (s₀, ξ₀, 0)),
          F₂ x = (∏ m ∈ Finset.range 3, (x.2.1 - (m : ℝ) * x.2.2)) • g₂ x := by
        rwa [hpsi0]
      filter_upwards [hall_ξ ξ₀, hpsi_cd.continuous.continuousAt.preimage_mem_nhds hF₂_fac']
        with q hq_eq hq_fac
      have hprod : (∏ m ∈ Finset.range 3, (q.2.1 * q.2.2 - (m : ℝ) * q.2.2)) =
          q.2.2 ^ 3 * nodalVal 2 q.2.1 := by
        simp only [nodalVal_def, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
        ring
      dsimp only [psi] at hq_fac
      rw [← hq_eq, hq_fac, hprod]
    · intro r
      have hg₂_ev : ∀ᶠ s : ℝ in 𝓝 s₀, ContDiffAt ℝ r g₂ (s, 0, 0) := by
        obtain ⟨U, hU, hUg⟩ :=
          (hg₂_cd.of_le (by exact_mod_cast le_top : ((r : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn
            le_rfl (by simp)
        obtain ⟨V, hVU, hVo, hV0⟩ := mem_nhds_iff.mp hU
        have hline : Continuous (fun s : ℝ ↦ (s, (0 : ℝ), (0 : ℝ))) :=
          continuous_id.prodMk (continuous_const.prodMk continuous_const)
        filter_upwards [hline.continuousAt.preimage_mem_nhds
          (by simpa using hVo.mem_nhds hV0 : V ∈ 𝓝 ((s₀, (0 : ℝ), (0 : ℝ))))] with s hs
        exact ((hUg.mono hVU).contDiffAt (hVo.mem_nhds hs))
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hg₂_ev] with q hq
      exact iteratedDeriv_comp_mul_eq_zero hq q.2
  · obtain ⟨U, hU, hUg⟩ :=
      (hg₂_cd.of_le (by exact_mod_cast le_top : ((0 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hV0⟩ := mem_nhds_iff.mp hU
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hF₂_fac (hVo.mem_nhds hV0))
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hall_ξ 3)
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hnod3 : ∏ m ∈ Finset.range (2 + 1), ((3 : ℝ) - (m : ℝ)) ≠ 0 := by
      simp [Finset.prod_range_succ]; norm_num
    filter_upwards [Metric.ball_mem_nhds s₀ hr] with s hs
    have hs_r : dist s s₀ < r := Metric.mem_ball.mp hs
    have hs_pos : 0 < r - dist s s₀ := sub_pos.mpr hs_r
    have hs_mem_V : (s, (0 : ℝ), (0 : ℝ)) ∈ V := by
      refine (hball₁ ?_).2
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self]
      exact max_lt (lt_of_lt_of_le hs_r (min_le_left r₁ r₂)) hr₁
    have hgs_cd : ContDiffAt ℝ 0 g₂ (s, 0, 0) := (hUg.mono hVU).contDiffAt (hVo.mem_nhds hs_mem_V)
    have hs_le1 : r - dist s s₀ ≤ r₁ := by
      linarith [dist_nonneg (x := s) (y := s₀), min_le_left r₁ r₂]
    have hs_le2 : r - dist s s₀ ≤ r₂ := by
      linarith [dist_nonneg (x := s) (y := s₀), min_le_right r₁ r₂]
    have hfac_s : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (s, 0, 0),
        F₂ x = (∏ m ∈ Finset.range (2 + 1), (x.2.1 - (m : ℝ) * x.2.2)) • g₂ x := by
      filter_upwards [Metric.ball_mem_nhds (s, (0 : ℝ), (0 : ℝ)) hs_pos] with x hx
      refine (hball₁ ?_).1
      have h1 := max_lt_iff.mp (Metric.mem_ball.mp hx)
      have h12 := max_lt_iff.mp h1.2
      simp only [Metric.mem_ball, Prod.dist_eq]
      have hd1 : dist x.1 s₀ < r₁ :=
        (dist_triangle x.1 s s₀).trans_lt (by linarith [h1.1, min_le_left r₁ r₂])
      exact max_lt hd1 (max_lt (lt_of_lt_of_le h12.1 hs_le1) (lt_of_lt_of_le h12.2 hs_le1))
    have hev3 : (fun h : ℝ ↦ F₂ (s, (3 : ℝ) * h, h)) =ᶠ[𝓝 (0 : ℝ)]
        fun h : ℝ ↦ siderLocalError γ 2 s 3 h := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hs_pos] with h hh
      have hmem : (s, (3 : ℝ), h) ∈ Metric.ball (s₀, (3 : ℝ), (0 : ℝ)) r₂ := by
        simp only [Metric.mem_ball, Prod.dist_eq, dist_self] at hh ⊢
        exact max_lt (lt_of_lt_of_le hs_r (min_le_right r₁ r₂))
          (max_lt (by simpa using hr₂) (lt_of_lt_of_le hh hs_le2))
      exact hball₂ hmem
    have hasymp3 : (fun h : ℝ ↦
        F₂ (s, (3 : ℝ) * h, h) -
          (h ^ (2 + 1) * ∏ m ∈ Finset.range (2 + 1), ((3 : ℝ) - (m : ℝ))) •
            (-(1 / 6 : ℝ) • logTaylorCoeff γ 3 s))
        =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (2 + 2) := by
      refine (isBigO_siderLocalError_two_leading hγ s 3).congr' ?_ EventuallyEq.rfl
      filter_upwards [hev3] with h hh
      rw [hh]; congr 1
      have hnod_eq : (∏ m ∈ Finset.range (2 + 1), ((3 : ℝ) - (m : ℝ))) = nodalVal 2 3 := rfl
      rw [hnod_eq, smul_smul]; congr 1; ring
    have hC₂s : C₂ (s, 0, 0) = g₂ (s, 0, 0) := by simp [C₂, psi]
    rw [hC₂s]
    exact eq_at_zero_of_nodal_smul_isBigO hgs_cd.continuousAt hfac_s hnod3 hasymp3

private lemma exists_slerp_near_unit {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (q₀ u v : ℍ) (lam : ℝ), ‖q₀‖ = 1 → ‖u‖ = 1 → ‖v‖ = 1 →
      |lam| ≤ M → ‖u - q₀‖ < δ → ‖v - q₀‖ < δ → ‖slerp u v lam - q₀‖ < ε := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  obtain ⟨δ₁, hδ₁, hbch⟩ := exists_delta_unitLog_slerp_eq_bchSlerp hM
  obtain ⟨C₀, _, δ_rem, hδ_rem, hrem⟩ := exists_bchSlerpRem_bound hM
  have hexp_an : AnalyticAt ℝ (NormedSpace.exp : ℍ → ℍ) 0 := NormedSpace.exp_analytic (0 : ℍ)
  obtain ⟨η, hη, hexp_ball⟩ := Metric.continuousAt_iff.mp hexp_an.continuousAt ε hε
  let K := 2 * (1 + M) + 8 * C₀ + 1
  have hK : 0 < K := by positivity
  let η₁ := min (min (min δ₁ δ_rem) (η / K)) 1
  have hη₁ : 0 < η₁ := lt_min (lt_min (lt_min hδ₁ hδ_rem) (div_pos hη hK)) zero_lt_one
  have hlog_cont : ContinuousAt (NormedSpace.log : ℍ → ℍ) 1 :=
    ((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem
      (Metric.mem_eball_self zero_lt_one)).continuousAt
  obtain ⟨δ₂, hδ₂, hlog_ball⟩ := Metric.continuousAt_iff.mp hlog_cont η₁ hη₁
  refine ⟨min (1 / 2) δ₂, lt_min (by norm_num) hδ₂,
    fun q₀ u v lam hq₀ hu1 hv1 hlam hu_d hv_d ↦ ?_⟩
  have hq0 : q₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hq₀; norm_num at hq₀
  have hdist_rel : ∀ w : ℍ, ‖q₀⁻¹ * w - 1‖ = ‖w - q₀‖ := fun w ↦ by
    rw [show w - q₀ = q₀ * (q₀⁻¹ * w - 1) by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul], norm_mul, hq₀, one_mul]
  have hunit_log : ∀ w : ℍ, ‖w‖ = 1 → ‖w - q₀‖ < min (1 / 2) δ₂ →
      q₀⁻¹ * w ≠ -1 ∧ ‖unitLog (q₀⁻¹ * w)‖ < η₁ := by
    intro w hw1 hwd
    let w' := q₀⁻¹ * w
    have hw'1 : ‖w'‖ = 1 := by simp [w', norm_mul, norm_inv, hq₀, hw1]
    have hw'd : ‖w' - 1‖ < min (1 / 2) δ₂ := (hdist_rel w).trans_lt hwd
    refine ⟨fun h ↦ ?_, ?_⟩
    · dsimp only [w'] at hw'd
      rw [h, show (-1 : ℍ) - 1 = (-2 : ℝ) • (1 : ℍ) by rw [neg_smul, two_smul]; abel,
        norm_smul, norm_one, mul_one, Real.norm_eq_abs] at hw'd
      norm_num at hw'd
    · rw [unitLog_eq_log_of_norm_sub_one_lt_one hw'1
        (lt_of_lt_of_le hw'd ((min_le_left _ _).trans (by norm_num)))]
      simpa [dist_eq_norm, NormedSpace.log_one] using
        hlog_ball (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw'd (min_le_right _ _))
  let u' := q₀⁻¹ * u
  let v' := q₀⁻¹ * v
  obtain ⟨hu'_ne, hXu⟩ := hunit_log u hu1 hu_d
  obtain ⟨hv'_ne, hXv⟩ := hunit_log v hv1 hv_d
  have hu'1 : ‖u'‖ = 1 := by simp [u', norm_mul, norm_inv, hq₀, hu1]
  have hv'1 : ‖v'‖ = 1 := by simp [v', norm_mul, norm_inv, hq₀, hv1]
  have hb := hbch lam hlam (1 : ℍ) (unitLog u') (unitLog v') (by simp)
    (re_unitLog u') (re_unitLog v')
    (lt_of_lt_of_le hXu ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    (lt_of_lt_of_le hXv ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  rw [inv_one, one_mul, one_mul, one_mul,
    exp_unitLog_of_norm_eq_one hu'1 hu'_ne, exp_unitLog_of_norm_eq_one hv'1 hv'_ne] at hb
  have hZ_norm : ‖bchSlerp lam (unitLog u') (unitLog v')‖ < η := by
    have hrem_b := hrem lam hlam (unitLog u') (unitLog v')
      (lt_of_lt_of_le hXu ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      (lt_of_lt_of_le hXv ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    have h1m : |1 - lam| ≤ 1 + M := (abs_sub 1 lam).trans (by rw [abs_one]; linarith)
    have hs1 : ‖unitLog u'‖ + ‖unitLog v'‖ ≤ 2 * η₁ := by linarith
    have hXu' : ‖unitLog u'‖ ≤ 1 := (lt_of_lt_of_le hXu (min_le_right _ _)).le
    have hXv' : ‖unitLog v'‖ ≤ 1 := (lt_of_lt_of_le hXv (min_le_right _ _)).le
    have hs_le2 : ‖unitLog u'‖ + ‖unitLog v'‖ ≤ 2 := by linarith
    have hcube : (‖unitLog u'‖ + ‖unitLog v'‖) ^ 3 ≤ 4 * (‖unitLog u'‖ + ‖unitLog v'‖) := by
      set x := ‖unitLog u'‖ + ‖unitLog v'‖; have hn : 0 ≤ x := by positivity
      have hx2 : x ^ 2 ≤ 2 * x := by nlinarith
      nlinarith
    have hlin_b : ‖(1 - lam) • unitLog u' + lam • unitLog v'‖ ≤
        (1 + M) * (‖unitLog u'‖ + ‖unitLog v'‖) := by
      grw [norm_add_le, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h1m, hlam]
      linarith [norm_nonneg (unitLog u'), norm_nonneg (unitLog v')]
    calc ‖bchSlerp lam (unitLog u') (unitLog v')‖
        = ‖bchSlerpRem lam (unitLog u') (unitLog v') +
            ((1 - lam) • unitLog u' + lam • unitLog v')‖ := by rw [bchSlerpRem_def]; abel_nf
      _ ≤ (1 + M + 4 * C₀) * (2 * η₁) := by
          grw [norm_add_le, hrem_b, hcube, hlin_b]
          nlinarith [show 0 ≤ 1 + M + 4 * C₀ by positivity]
      _ < K * (η / K) := by
          have : η₁ ≤ η / K := (min_le_left _ _).trans (min_le_right _ _)
          dsimp only [K]; nlinarith [hη₁]
      _ = η := mul_div_cancel₀ _ hK.ne'
  have h1 : ‖slerp u' v' lam - 1‖ < ε := by
    rw [← hb.2.2.1]; simpa [dist_eq_norm, NormedSpace.exp_zero] using
      hexp_ball (by simpa [dist_zero_right] using hZ_norm)
  have hconj : slerp u v lam - q₀ = q₀ * (slerp u' v' lam - 1) := by
    have hu_eq : u = q₀ * u' := by dsimp [u']; rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
    have hv_eq : v = q₀ * v' := by dsimp [v']; rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
    rw [hu_eq, hv_eq, slerp_left_mul hq₀, mul_sub, mul_one]
  rwa [hconj, norm_mul, hq₀, one_mul]

private lemma exists_siderCurve_ne_neg_sphereToQuat {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) (k : ℕ) (i : ℤ) (a b : ℝ) :
    ∃ h₁ > 0, ∀ h : ℝ, |h| < h₁ → ∀ θ ∈ Set.Icc a b,
      siderCurve γ k i θ h ≠ -sphereToQuat (γ (θ * h)) := by
  have hθ_abs_le : ∀ θ ∈ Set.Icc a b, |θ| ≤ max |a| |b| := fun θ hθ ↦
    abs_le.mpr ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hθ.1,
      le_trans hθ.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  have hbase : ∀ (m : ℤ) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      ‖curveQuat γ ((m : ℝ) * h) - curveQuat γ 0‖ < ε := by
    intro m ε hε
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp (hγ.continuous.continuousAt (x := 0)) ε hε
    let M := |(m : ℝ)| + 1
    have hM : 0 < M := by positivity
    refine ⟨η / M, div_pos hη hM, fun h hh ↦ ?_⟩
    have hd : dist ((m : ℝ) * h) 0 < η := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
      calc |(m : ℝ)| * |h| ≤ M * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < M * (η / M) := mul_lt_mul_of_pos_left hh hM
        _ = η := mul_div_cancel₀ _ hM.ne'
    simpa [dist_eq_norm] using hball hd
  have hsider_near0 : ∀ (r : ℕ) (j₀ : ℤ) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∀ h : ℝ, |h| < δ → ∀ θ ∈ Set.Icc a b,
        ‖sider r (fun m : ℤ ↦ curveQuat γ ((m : ℝ) * h)) j₀ θ - curveQuat γ 0‖ < ε := by
    intro r
    induction r with
    | zero =>
      intro j₀ ε hε
      obtain ⟨δ, hδ, hd⟩ := hbase j₀ ε hε
      exact ⟨δ, hδ, fun h hh _ _ ↦ by simpa [sider_zero] using hd h hh⟩
    | succ r ihr =>
      intro j₀ ε hε
      let M_w : ℝ := max |a| |b| + |(j₀ : ℝ)| + 4
      have hM_w : 0 ≤ M_w := by positivity
      have hw_bound : ∀ θ ∈ Set.Icc a b, |θ - (j₀ : ℝ)| ≤ M_w := fun θ hθ ↦
        (abs_sub _ _).trans (by dsimp only [M_w]; linarith [hθ_abs_le θ hθ])
      rcases eq_or_ne r 0 with rfl | hr0
      · obtain ⟨η, hη, hsl⟩ := exists_slerp_near_unit hM_w hε
        obtain ⟨δ₁, hδ₁, h0⟩ := hbase j₀ η hη
        obtain ⟨δ₂, hδ₂, h1⟩ := hbase (j₀ + 1) η hη
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh θ hθ ↦ ?_⟩
        rw [sider_one]
        exact hsl (curveQuat γ 0) _ _ (θ - (j₀ : ℝ)) (norm_curveQuat γ 0)
          (norm_curveQuat γ _) (norm_curveQuat γ _) (hw_bound θ hθ)
          (h0 h (lt_of_lt_of_le hh (min_le_left _ _))) (h1 h (lt_of_lt_of_le hh (min_le_right _ _)))
      · rcases eq_or_ne r 1 with rfl | hr1
        · obtain ⟨η₃, hη₃, hsl₃⟩ := exists_slerp_near_unit hM_w hε
          obtain ⟨η₂, hη₂, hsl₂⟩ := exists_slerp_near_unit hM_w hη₃
          obtain ⟨η₁, hη₁, hsl₁⟩ := exists_slerp_near_unit hM_w hη₂
          let η := min η₁ η₂
          obtain ⟨δ₀, hδ₀, h0⟩ := hbase j₀ η (lt_min hη₁ hη₂)
          obtain ⟨δ₁, hδ₁, h1⟩ := hbase (j₀ + 1) η (lt_min hη₁ hη₂)
          obtain ⟨δ₂, hδ₂, h2⟩ := hbase (j₀ + 2) η (lt_min hη₁ hη₂)
          have h2_le : |(2 : ℝ)| ≤ M_w := by
            rw [abs_of_pos (by norm_num)]; dsimp only [M_w]
            linarith [abs_nonneg (max |a| |b|), abs_nonneg (j₀ : ℝ),
              le_trans (abs_nonneg a) (le_max_left |a| |b|)]
          refine ⟨min (min δ₀ δ₁) δ₂, lt_min (lt_min hδ₀ hδ₁) hδ₂, fun h hh θ hθ ↦ ?_⟩
          have hhalf_le : |(θ - (j₀ : ℝ)) / 2| ≤ M_w := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [hw_bound θ hθ, abs_nonneg (θ - (j₀ : ℝ))]
          let Q : ℤ → ℍ := fun m ↦ curveQuat γ ((m : ℝ) * h)
          have hq0 := h0 h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _)))
          have hq1 := h1 h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _)))
          have hq2 := h2 h (lt_of_lt_of_le hh (min_le_right _ _))
          have hA := hsl₁ (curveQuat γ 0) (Q (j₀ + 2)) (Q (j₀ + 1)) 2 (norm_curveQuat γ 0)
            (norm_curveQuat γ _) (norm_curveQuat γ _) h2_le
            (lt_of_lt_of_le hq2 (min_le_left _ _)) (lt_of_lt_of_le hq1 (min_le_left _ _))
          have hB := hsl₁ (curveQuat γ 0) (Q j₀) (Q (j₀ + 1)) 2 (norm_curveQuat γ 0)
            (norm_curveQuat γ _) (norm_curveQuat γ _) h2_le
            (lt_of_lt_of_le hq0 (min_le_left _ _)) (lt_of_lt_of_le hq1 (min_le_left _ _))
          have hL := hsl₂ (curveQuat γ 0) (Q j₀) (slerp (Q (j₀ + 2)) (Q (j₀ + 1)) 2)
            ((θ - (j₀ : ℝ)) / 2) (norm_curveQuat γ 0) (norm_curveQuat γ _)
            (by rw [norm_slerp, norm_curveQuat]) hhalf_le (lt_of_lt_of_le hq0 (min_le_right _ _)) hA
          have hR := hsl₂ (curveQuat γ 0) (slerp (Q j₀) (Q (j₀ + 1)) 2) (Q (j₀ + 2))
            ((θ - (j₀ : ℝ)) / 2) (norm_curveQuat γ 0) (by rw [norm_slerp, norm_curveQuat])
            (norm_curveQuat γ _) hhalf_le hB (lt_of_lt_of_le hq2 (min_le_right _ _))
          change ‖sider 2 Q j₀ θ - curveQuat γ 0‖ < ε
          rw [sider_two, sider2_def]
          exact hsl₃ (curveQuat γ 0) _ _ ((θ - (j₀ : ℝ)) / 2) (norm_curveQuat γ 0)
            (by rw [norm_slerp, norm_curveQuat]) (by rw [norm_slerp, norm_slerp, norm_curveQuat])
            hhalf_le hL hR
        · have hr2 : 2 ≤ r := by omega
          obtain ⟨η, hη, hsl⟩ := exists_slerp_near_unit hM_w hε
          obtain ⟨δ₁, hδ₁, hL⟩ := ihr j₀ η hη
          obtain ⟨δ₂, hδ₂, hR⟩ := ihr (j₀ + 1) η hη
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh θ hθ ↦ ?_⟩
          have hw_r : |(θ - (j₀ : ℝ)) / (r + 1 : ℝ)| ≤ M_w := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r + 1 : ℝ))]
            exact (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) r])).trans
              (hw_bound θ hθ)
          rw [sider_succ_of_ge_two hr2]
          exact hsl (curveQuat γ 0) _ _ ((θ - (j₀ : ℝ)) / (r + 1 : ℝ)) (norm_curveQuat γ 0)
            ((norm_sider _ _ _ θ).trans (norm_curveQuat γ _))
            ((norm_sider _ _ _ θ).trans (norm_curveQuat γ _)) hw_r
            (hL h (lt_of_lt_of_le hh (min_le_left _ _)) θ hθ)
            (hR h (lt_of_lt_of_le hh (min_le_right _ _)) θ hθ)
  obtain ⟨δ₁, hδ₁, hs1⟩ := hsider_near0 k i (1 / 2) (by norm_num)
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp
    (hγ.continuous.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let M_θ : ℝ := max |a| |b| + 1
  have hM_θ : 0 < M_θ := by positivity
  refine ⟨min δ₁ (η / M_θ), lt_min hδ₁ (div_pos hη hM_θ), fun h hh θ hθ hanti ↦ ?_⟩
  have hd_θh : dist (θ * h) 0 < η := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
    calc |θ| * |h| ≤ M_θ * |h| :=
          mul_le_mul_of_nonneg_right (by linarith [hθ_abs_le θ hθ]) (abs_nonneg _)
      _ < M_θ * (η / M_θ) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hh (min_le_right _ _)) hM_θ
      _ = η := mul_div_cancel₀ _ hM_θ.ne'
  have hq_near : ‖sphereToQuat (γ (θ * h)) - curveQuat γ 0‖ < 1 / 2 := by
    simpa [curveQuat_def, dist_eq_norm] using hball hd_θh
  have hs_near : ‖siderCurve γ k i θ h - curveQuat γ 0‖ < 1 / 2 := by
    simpa [siderCurve_def, curveQuat_def] using hs1 h (lt_of_lt_of_le hh (min_le_left _ _)) θ hθ
  have hdiff_lt : ‖siderCurve γ k i θ h - sphereToQuat (γ (θ * h))‖ < 1 := by
    have hsplit : siderCurve γ k i θ h - sphereToQuat (γ (θ * h)) =
        (siderCurve γ k i θ h - curveQuat γ 0) +
          (curveQuat γ 0 - sphereToQuat (γ (θ * h))) := by abel
    grw [hsplit, norm_add_le, norm_sub_rev (curveQuat γ 0)]; linarith
  rw [hanti, show -sphereToQuat (γ (θ * h)) - sphereToQuat (γ (θ * h)) =
      (-2 : ℝ) • sphereToQuat (γ (θ * h)) by rw [neg_smul, two_smul]; abel,
    norm_smul, norm_sphereToQuat, Real.norm_eq_abs] at hdiff_lt
  norm_num at hdiff_lt

/-- Uniform spherical geodesic distance bound $d_{S^2}(\gamma(\theta h), P_i^{[k]}(\theta; h)) \le
C |h|^{k+1}$ on a bounded interval $\theta \in [a, b]$ from a local divided-error representation
of level $k$ across $\xi \in [a - i, b - i]$. -/
theorem sphericalDist_siderCurve_le_of_isLocalDividedError
    {γ : ℝ → UnitSphereTwo} (hγ : ContDiff ℝ ∞ (curveQuat γ))
    {k : ℕ} {C_k : ℝ × ℝ × ℝ → ℍ} {i : ℤ} {a b : ℝ}
    (h_div : ∀ ξ ∈ Set.Icc (a - (i : ℝ)) (b - (i : ℝ)),
      IsLocalDividedError k (fun p : ℝ × ℝ × ℝ ↦ siderLocalError γ k p.1 p.2.1 p.2.2) C_k 0 ξ) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ h : ℝ, |h| < h₀ → ∀ θ ∈ Set.Icc a b,
        Metric.sphericalDist (γ (θ * h))
          (quatToSphere (siderCurve γ k i θ h)
            (siderCurve_mem_imaginaryUnitSphere γ k i θ h)) ≤ C * |h| ^ (k + 1) := by
  by_cases hab : a ≤ b
  · obtain ⟨h_near, hh_near, hne_ant_all⟩ := exists_siderCurve_ne_neg_sphereToQuat hγ k i a b
    have hpt : ∀ ξ ∈ Set.Icc (a - (i : ℝ)) (b - (i : ℝ)), ∃ r > 0,
        ∀ p ∈ Metric.ball (0 : ℝ) r ×ˢ Metric.ball ξ r ×ˢ Metric.ball (0 : ℝ) r,
          siderLocalError γ k p.1 p.2.1 p.2.2 =
            (p.2.2 ^ (k + 1) * nodalVal k p.2.1) • C_k p ∧ ‖C_k p‖ ≤ ‖C_k (0, ξ, 0)‖ + 1 := by
      intro ξ hξ
      obtain ⟨hC_cd, hE_eq, _⟩ := h_div ξ hξ
      have hC_lt : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, ξ, 0), ‖C_k p‖ < ‖C_k (0, ξ, 0)‖ + 1 :=
        hC_cd.continuousAt.norm.eventually_lt continuousAt_const (by linarith)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hE_eq hC_lt)
      refine ⟨r, hr, fun p hp ↦ ?_⟩
      have hp' : p ∈ Metric.ball (0, ξ, 0) r := by
        simp only [Metric.mem_ball, Prod.dist_eq] at hp ⊢
        exact max_lt hp.1 (max_lt hp.2.1 hp.2.2)
      exact ⟨(hball hp').1, (hball hp').2.le⟩
    choose r hr_pos hr_prop using hpt
    obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
      (fun p : Set.Icc (a - (i : ℝ)) (b - (i : ℝ)) ↦ Metric.ball (p : ℝ) (r p.1 p.2 / 2))
      (fun _ ↦ Metric.isOpen_ball) (fun ξ hξ ↦
        Set.mem_iUnion.mpr ⟨⟨ξ, hξ⟩, Metric.mem_ball_self (half_pos (hr_pos ξ hξ))⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨le_rfl, sub_le_sub_right hab _⟩)
      exact ⟨p, hp⟩
    let r_min := t.inf' ht_ne fun p ↦ r p.1 p.2 / 2
    have hr_min : 0 < r_min := (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ half_pos (hr_pos p.1 p.2)
    let M_C := t.sup' ht_ne fun p ↦ ‖C_k (0, p.1, 0)‖ + 1
    have hM_C : 0 ≤ M_C := le_trans (by positivity) (Finset.le_sup'
      (f := fun p : Set.Icc (a - (i : ℝ)) (b - (i : ℝ)) ↦ ‖C_k (0, p.1, 0)‖ + 1) ht_ne.choose_spec)
    let M_nod := (max |a - (i : ℝ)| |b - (i : ℝ)| + ((k + 1 : ℕ) : ℝ)) ^ (k + 1) + 1
    have hM_nod : 0 < M_nod := by positivity
    let C := M_nod * M_C; let M_θ := max |a| |b| + 1; have hM_θ : 0 < M_θ := by positivity
    let h₀ := min (min (r_min / M_θ) r_min) h_near
    refine ⟨C, h₀, mul_nonneg hM_nod.le hM_C,
      lt_min (lt_min (div_pos hr_min hM_θ) hr_min) hh_near, fun h hh θ hθ ↦ ?_⟩
    have hξ_mem : θ - (i : ℝ) ∈ Set.Icc (a - (i : ℝ)) (b - (i : ℝ)) :=
      ⟨sub_le_sub_right hθ.1 _, sub_le_sub_right hθ.2 _⟩
    obtain ⟨p₀, hp₀_t, hξ_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hξ_mem)
    have hr_le : r_min ≤ r p₀.1 p₀.2 / 2 := Finset.inf'_le _ hp₀_t
    have hθ_abs : |θ| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hθ.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hθ.2]⟩
    have hθh_lt : dist (θ * h) 0 < r p₀.1 p₀.2 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
      calc |θ| * |h| ≤ M_θ * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < M_θ * (r_min / M_θ) := mul_lt_mul_of_pos_left
            (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))) hM_θ
        _ = r_min := mul_div_cancel₀ _ hM_θ.ne'
        _ ≤ r p₀.1 p₀.2 / 2 := hr_le
        _ < r p₀.1 p₀.2 := half_lt_self (hr_pos p₀.1 p₀.2)
    have hh_lt : dist h 0 < r p₀.1 p₀.2 := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact lt_trans (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _)))
        (lt_of_le_of_lt hr_le (half_lt_self (hr_pos p₀.1 p₀.2)))
    obtain ⟨hfac, hC_le⟩ := hr_prop p₀.1 p₀.2 (θ * h, θ - (i : ℝ), h)
      ⟨hθh_lt, Metric.ball_subset_ball (half_le_self (hr_pos p₀.1 p₀.2).le) hξ_ball, hh_lt⟩
    have hC_le_M : ‖C_k (θ * h, θ - (i : ℝ), h)‖ ≤ M_C := hC_le.trans (Finset.le_sup'
      (f := fun p : Set.Icc (a - (i : ℝ)) (b - (i : ℝ)) ↦ ‖C_k (0, p.1, 0)‖ + 1) hp₀_t)
    have hnod_le : |nodalVal k (θ - (i : ℝ))| ≤ M_nod := by
      rw [nodalVal_def, Finset.abs_prod]
      have hξ_abs : |θ - (i : ℝ)| ≤ max |a - (i : ℝ)| |b - (i : ℝ)| := abs_le.mpr
        ⟨by linarith [neg_abs_le (a - (i : ℝ)), le_max_left |a - (i : ℝ)| |b - (i : ℝ)|, hξ_mem.1],
         by linarith [le_abs_self (b - (i : ℝ)),
           le_max_right |a - (i : ℝ)| |b - (i : ℝ)|, hξ_mem.2]⟩
      calc ∏ m ∈ Finset.range (k + 1), |θ - (i : ℝ) - (m : ℝ)|
          ≤ ∏ _ ∈ Finset.range (k + 1),
              (max |a - (i : ℝ)| |b - (i : ℝ)| + ((k + 1 : ℕ) : ℝ)) := by
            gcongr with m hm
            have hm_le : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hm)
            calc |θ - (i : ℝ) - (m : ℝ)| ≤ |θ - (i : ℝ)| + |(m : ℝ)| := abs_sub _ _
              _ ≤ max |a - (i : ℝ)| |b - (i : ℝ)| + ((k + 1 : ℕ) : ℝ) := by
                  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]; linarith
        _ = (max |a - (i : ℝ)| |b - (i : ℝ)| + ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
            simp [Finset.prod_const, Finset.card_range]
        _ ≤ M_nod := by linarith
    have herr_norm : ‖siderLogError γ k i θ h‖ ≤ C * |h| ^ (k + 1) := by
      rw [← siderLocalError_diag, hfac, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
      calc |h| ^ (k + 1) * |nodalVal k (θ - (i : ℝ))| * ‖C_k (θ * h, θ - (i : ℝ), h)‖
          ≤ |h| ^ (k + 1) * M_nod * M_C := by gcongr
        _ = C * |h| ^ (k + 1) := by dsimp only [C]; ring
    have hne_ant : siderCurve γ k i θ h ≠ -sphereToQuat (γ (θ * h)) :=
      hne_ant_all h (lt_of_lt_of_le hh (min_le_right _ _)) θ hθ
    have hsub_eq : (⟨siderCurve γ k i θ h, by simp [norm_siderCurve]⟩ : UnitQuaternion) =
        sphereToUnitQuat (quatToSphere
          (siderCurve γ k i θ h) (siderCurve_mem_imaginaryUnitSphere γ k i θ h)) :=
      Subtype.ext (sphereToQuat_quatToSphere (siderCurve_mem_imaginaryUnitSphere γ k i θ h)).symm
    rwa [norm_siderLogError_eq_sphericalDist γ k i θ h hne_ant, hsub_eq,
      sphericalDist_sphereToUnitQuat] at herr_norm
  · refine ⟨0, 1, le_rfl, zero_lt_one, fun _ _ θ hθ ↦ absurd (hθ.1.trans hθ.2) hab⟩

/-- **SIDER2 base accuracy estimate** (Section 5, Proposition `\label{prop:q_sider2_base}`):
For smooth $\gamma : \mathbb{R} \to S^2$, $i \in \mathbb{Z}$, and $[a, b]$, there exists filtered
$C_2 : \mathbb{R}^3 \to \mathbb{H}$ with $E_{\mathrm{loc}}(\gamma, 2, \theta h, \theta - i, h) =
h^3 \Pi_2(\theta - i) C_2(\theta h, \theta - i, h)$, $C_2(\theta h, \theta - i, h) =
-\frac{1}{6} \Omega_3(\theta h) + O(|h|)$, and
$d_{S^2}(\gamma(\theta h), P_i^{[2]}(\theta; h)) \le C |h|^3$ uniformly for $\theta \in [a, b]$. -/
theorem sider2_base_estimate {γ : ℝ → UnitSphereTwo} (hγ : ContDiff ℝ ∞ (curveQuat γ))
    (i : ℤ) (a b : ℝ) :
    ∃ (C₂ : ℝ × ℝ × ℝ → ℍ) (C C' h₀ : ℝ), 0 ≤ C ∧ 0 ≤ C' ∧ 0 < h₀ ∧
      (∀ ξ₀ : ℝ, IsLocalDividedError 2
        (fun p : ℝ × ℝ × ℝ ↦ siderLocalError γ 2 p.1 p.2.1 p.2.2) C₂ 0 ξ₀) ∧
      (∀ h : ℝ, |h| < h₀ → ∀ θ ∈ Set.Icc a b,
        ‖C₂ (θ * h, θ - (i : ℝ), h) - (-(1 / 6 : ℝ) • logTaylorCoeff γ 3 (θ * h))‖ ≤ C' * |h|) ∧
      (∀ h : ℝ, |h| < h₀ → ∀ θ ∈ Set.Icc a b,
        Metric.sphericalDist (γ (θ * h))
          (quatToSphere (siderCurve γ 2 i θ h)
            (siderCurve_mem_imaginaryUnitSphere γ 2 i θ h)) ≤ C * |h| ^ 3) := by
  obtain ⟨C₂, hC₂_div, hC₂_ev, g₂, hg₂_cd, hC₂_eq⟩ :=
    exists_isLocalDividedError_siderLocalError_two hγ 0
  obtain ⟨C, h₁, hC, hh₁, hdist⟩ :=
    sphericalDist_siderCurve_le_of_isLocalDividedError hγ (fun ξ _ ↦ hC₂_div ξ)
  obtain ⟨C', h₂, hC', hh₂, hsub⟩ :=
    exists_sub_zero_bound_uniform_on_Icc (hg₂_cd.of_le (WithTop.coe_le_coe.mpr le_top)) i a b
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hC₂_ev
  let M_θ := max |a| |b| + 1; have hM_θ : 0 < M_θ := by positivity
  refine ⟨C₂, C, C', min (min h₁ h₂) (r / M_θ), hC, hC',
    lt_min (lt_min hh₁ hh₂) (div_pos hr hM_θ), hC₂_div, fun h hh θ hθ ↦ ?_, fun h hh θ hθ ↦ ?_⟩
  · have hθ_abs : |θ| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hθ.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hθ.2]⟩
    have hθh_ball : θ * h ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg θ, abs_nonneg h, div_mul_cancel₀ r hM_θ.ne',
        lt_of_lt_of_le hh (min_le_right _ _)]
    rw [hC₂_eq, ← hball hθh_ball, ← show g₂ (θ * h, 0, 0) = C₂ (θ * h, 0, 0) by simp [hC₂_eq]]
    exact hsub h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))) θ hθ
  · exact hdist h (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))) θ hθ
end FilteredDividedErrorBase
end Papers.arxiv_2606_12833
