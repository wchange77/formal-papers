module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.MultiOutputOcf

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Ball-Local Multi-Output Poincaré Gradient Lemma

Establishes the ball-local Poincaré lemma (`exists_gradient_ball_of_curlFree`) on arbitrary open
balls `Metric.ball y₀ ρ ⊆ ℝ^ω`, recovering a smooth scalar potential from a curl-free smooth vector
field, together with the local `ContDiffOn` version of Lemma 4
(`partialCoord_iterMultiTotalDeriv_on`) used in `MultiOutputLocalFms`.

## Main declarations

- `Papers.arxiv_2608_18804.partialCoord_iterMultiTotalDeriv_on`: local `ContDiffOn` version of
  Lemma 4 (`partialCoord_iterMultiTotalDeriv`) for functions smooth on an open output neighborhood.
- `Papers.arxiv_2608_18804.exists_gradient_ball_of_curlFree`: Poincaré lemma on open balls
  `Metric.ball y₀ ρ ⊆ ℝ^ω`, recovering a smooth scalar potential from a curl-free vector field.

## Source correspondence

- `FMCF_arXiv.tex` §4 (`thm:PHm`, `lem:D-multi`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix Topology

private lemma contDiff_coord_fin_local {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x i) :=
  contDiff_pi.mp contDiff_id i

private lemma contDiffOn_partialCoord_local {n : ℕ} {g : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U) (i : Fin n) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialCoord i g) U := by
  have hfun : partialCoord i g = fun x ↦ fderiv ℝ g x (Pi.single i 1) :=
    funext fun x ↦ partialCoord_def i g x
  rw [hfun]
  exact (hg.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

/-- Local `ContDiffOn` version of Lemma 4 (`partialCoord_iterMultiTotalDeriv`) for functions `F`
smooth on an open output set `U_y ⊆ ℝ^ω`. -/
theorem partialCoord_iterMultiTotalDeriv_on (ω v : ℕ) (hv : 0 < v) (m : ℕ)
    {U_y : Set (Fin ω → ℝ)} (hUy : IsOpen U_y) {F : (Fin ω → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U_y)
    (i : Fin (ω * v)) {x : Fin (ω * v) → ℝ} (hx : multiOutputProj ω v hv x ∈ U_y) :
    partialCoord i (iterMultiTotalDeriv ω v m (fun z ↦ F (multiOutputProj ω v hv z))) x =
      if i.val % v ≤ m then
        (Nat.choose m (i.val % v) : ℝ) *
          iterMultiTotalDeriv ω v (m - i.val % v)
            (fun z ↦ partialCoord ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
              F (multiOutputProj ω v hv z)) x
      else 0 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hUy.mem_nhds hx)
  obtain ⟨F_ext, hF_ext, hF_eq⟩ :=
    exists_smooth_extension_from_ball (multiOutputProj ω v hv x) hρ (hF.mono hball)
  have hpre : multiOutputProj ω v hv ⁻¹' Metric.ball (multiOutputProj ω v hv x) (ρ / 4) ∈ 𝓝 x :=
    (contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
  have hev : (fun w ↦ F (multiOutputProj ω v hv w)) =ᶠ[𝓝 x]
      fun w ↦ F_ext (multiOutputProj ω v hv w) := by
    filter_upwards [hpre] with w hw
    exact (hF_eq (multiOutputProj ω v hv w) hw).symm
  have hev_lhs :
      iterMultiTotalDeriv ω v m (fun z ↦ F (multiOutputProj ω v hv z)) =ᶠ[𝓝 x]
      iterMultiTotalDeriv ω v m (fun z ↦ F_ext (multiOutputProj ω v hv z)) :=
    iterMultiTotalDeriv_congr_eventuallyEq m hev
  rw [partialCoord_def, hev_lhs.fderiv_eq, ← partialCoord_def,
    partialCoord_iterMultiTotalDeriv ω v hv m hF_ext i x]
  split_ifs with hle
  · congr 1
    have hev_part : (fun z ↦ partialCoord ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
        F (multiOutputProj ω v hv z)) =ᶠ[𝓝 x]
        fun z ↦ partialCoord ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
          F_ext (multiOutputProj ω v hv z) := by
      filter_upwards [hpre] with w hw
      have hev_w : F =ᶠ[𝓝 (multiOutputProj ω v hv w)] F_ext := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
        exact (hF_eq u hu).symm
      rw [partialCoord_def, partialCoord_def, hev_w.fderiv_eq]
    exact (iterMultiTotalDeriv_congr_eventuallyEq (m - i.val % v) hev_part).eq_of_nhds.symm
  · rfl

/-! ### Curl-Free Ball Poincaré Lemma (`exists_gradient_ball_of_curlFree`) -/

private lemma mul_mem_uIcc_zero_local {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (b : ℝ) :
    t * b ∈ Set.uIcc (0 : ℝ) b := by
  by_cases hb : 0 ≤ b
  · rw [Set.uIcc_of_le hb]
    exact ⟨mul_nonneg ht.1 hb, mul_le_of_le_one_left hb ht.2⟩
  · push Not at hb
    rw [Set.uIcc_of_ge hb.le]
    exact ⟨by simpa using mul_le_mul_of_nonpos_right ht.2 hb.le,
      mul_nonpos_of_nonneg_of_nonpos ht.1 hb.le⟩

private lemma intervalIntegral_eq_mul_setIntegral_unit_local
    (φ : ℝ → ℝ) (u : ℝ) (_hφ : ContinuousOn φ (Set.uIcc 0 u)) :
    (∫ s in (0 : ℝ)..u, φ s) = u * ∫ t in Set.Ioc (0 : ℝ) 1, φ (t * u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcomm : (∫ t in (0 : ℝ)..1, φ (t * u)) = ∫ t in (0 : ℝ)..1, φ (u * t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring_nf
    rw [hcomm, intervalIntegral.integral_comp_mul_left φ hu, mul_zero, mul_one,
      smul_eq_mul, mul_inv_cancel_left₀ hu]

private lemma contDiff_prefixOutputVec_local {ω : ℕ} (j : Fin ω) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (Fin ω → ℝ) × ℝ ↦ prefixOutputVec j p.1 p.2) := by
  rw [contDiff_pi]
  intro m
  by_cases hm_lt : m.val < j.val
  · have hfun : (fun p : (Fin ω → ℝ) × ℝ ↦ prefixOutputVec j p.1 p.2 m) = fun p ↦ p.1 m := by
      ext p; exact prefixOutputVec_lt j m hm_lt p.1 p.2
    rw [hfun]; exact (contDiff_coord_fin_local m).comp contDiff_fst
  · by_cases hm_eq : m = j
    · subst hm_eq
      have hfun : (fun p : (Fin ω → ℝ) × ℝ ↦ prefixOutputVec m p.1 p.2 m) = fun p ↦ p.2 := by
        ext p; exact prefixOutputVec_self m p.1 p.2
      rw [hfun]; exact contDiff_snd
    · have hm_gt : j.val < m.val := by
        have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h); omega
      have hfun : (fun p : (Fin ω → ℝ) × ℝ ↦ prefixOutputVec j p.1 p.2 m) = fun _ ↦ 0 := by
        ext p; exact prefixOutputVec_gt j m hm_gt p.1 p.2
      rw [hfun]; exact contDiff_const

private lemma prefixOutputVec_add_single_lt_local {ω : ℕ} {i j : Fin ω} (hij : i.val < j.val)
    (y : Fin ω → ℝ) (t s : ℝ) :
    prefixOutputVec j (y + t • Pi.single i 1) s = prefixOutputVec j y s + t • Pi.single i 1 := by
  ext m
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hm_lt : m.val < j.val
  · rw [prefixOutputVec_lt j m hm_lt, prefixOutputVec_lt j m hm_lt]
    simp [Pi.add_apply, Pi.smul_apply, Pi.single_apply]
  · by_cases hm_eq : m = j
    · subst hm_eq; rw [prefixOutputVec_self, prefixOutputVec_self]
      have hne : m ≠ i := fun h ↦ by subst h; omega
      simp [hne]
    · have hm_gt : j.val < m.val := by
        have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h); omega
      rw [prefixOutputVec_gt j m hm_gt, prefixOutputVec_gt j m hm_gt]
      have hne : m ≠ i := fun h ↦ by subst h; omega
      simp [hne]

private lemma prefixOutputVec_add_single_eq_local {ω : ℕ} (i : Fin ω)
    (y : Fin ω → ℝ) (t s : ℝ) :
    prefixOutputVec i (y + t • Pi.single i 1) s = prefixOutputVec i y s := by
  ext m
  by_cases hm_lt : m.val < i.val
  · rw [prefixOutputVec_lt i m hm_lt, prefixOutputVec_lt i m hm_lt]
    have hne : m ≠ i := fun h ↦ by subst h; omega
    simp [Pi.add_apply, Pi.smul_apply, hne]
  · by_cases hm_eq : m = i
    · subst hm_eq; rw [prefixOutputVec_self, prefixOutputVec_self]
    · have hm_gt : i.val < m.val := by
        have hne : m.val ≠ i.val := fun h ↦ hm_eq (Fin.ext h); omega
      rw [prefixOutputVec_gt i m hm_gt, prefixOutputVec_gt i m hm_gt]

private lemma prefixOutputVec_add_single_gt_local {ω : ℕ} {i j : Fin ω} (hji : j.val < i.val)
    (y : Fin ω → ℝ) (t s : ℝ) :
    prefixOutputVec j (y + t • Pi.single i 1) s = prefixOutputVec j y s := by
  ext m
  by_cases hm_lt : m.val < j.val
  · rw [prefixOutputVec_lt j m hm_lt, prefixOutputVec_lt j m hm_lt]
    have hne : m ≠ i := fun h ↦ by subst h; omega
    simp [Pi.add_apply, Pi.smul_apply, hne]
  · by_cases hm_eq : m = j
    · subst hm_eq; rw [prefixOutputVec_self, prefixOutputVec_self]
    · have hm_gt : j.val < m.val := by
        have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h); omega
      rw [prefixOutputVec_gt j m hm_gt, prefixOutputVec_gt j m hm_gt]

private lemma prefixOutputVec_succ_zero_local {ω : ℕ} (m : ℕ) (hm : m + 1 < ω) (y : Fin ω → ℝ) :
    prefixOutputVec ⟨m + 1, hm⟩ y 0 =
      prefixOutputVec ⟨m, by omega⟩ y (y ⟨m, by omega⟩) := by
  ext q
  by_cases hq_lt : q.val < m
  · rw [prefixOutputVec_lt _ q (by dsimp; omega), prefixOutputVec_lt _ q hq_lt]
  · by_cases hq_eq : q.val = m
    · have hq1 : q = ⟨m, by omega⟩ := Fin.ext hq_eq
      rw [prefixOutputVec_lt _ q (by dsimp; omega), hq1, prefixOutputVec_self]
    · by_cases hq_succ : q.val = m + 1
      · have hq2 : q = ⟨m + 1, hm⟩ := Fin.ext hq_succ
        rw [hq2, prefixOutputVec_self, prefixOutputVec_gt _ _ (by dsimp; omega)]
      · rw [prefixOutputVec_gt _ q (by dsimp; omega), prefixOutputVec_gt _ q (by dsimp; omega)]

private lemma prefixOutputVec_last_self_local {ω : ℕ} (hω : 0 < ω) (y : Fin ω → ℝ) :
    prefixOutputVec ⟨ω - 1, Nat.sub_lt hω Nat.one_pos⟩ y
      (y ⟨ω - 1, Nat.sub_lt hω Nat.one_pos⟩) = y := by
  ext q
  have := q.isLt
  by_cases hq_lt : q.val < ω - 1
  · rw [prefixOutputVec_lt _ q hq_lt]
  · have hq_eq : q = ⟨ω - 1, Nat.sub_lt hω Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hq_eq, prefixOutputVec_self]

private lemma prefixOutputVec_mem_ball_zero {ω : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (j : Fin ω) {y : Fin ω → ℝ} (hy : y ∈ Metric.ball (0 : Fin ω → ℝ) ρ)
    {s : ℝ} (hs : |s| < ρ) :
    prefixOutputVec j y s ∈ Metric.ball (0 : Fin ω → ℝ) ρ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hρ] at hy ⊢
  intro m
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  by_cases hm_lt : m.val < j.val
  · rw [prefixOutputVec_lt j m hm_lt]
    simpa [Real.dist_eq] using hy m
  · by_cases hm_eq : m = j
    · subst hm_eq; rw [prefixOutputVec_self]; exact hs
    · have hm_gt : j.val < m.val := by
        have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h); omega
      rw [prefixOutputVec_gt j m hm_gt, abs_zero]; exact hρ

private lemma hasDerivAt_integral_param_open_local (φ : ℝ → ℝ → ℝ)
    {U_t U_s : Set ℝ} (hUt : IsOpen U_t) (hUs : IsOpen U_s)
    (h0 : (0 : ℝ) ∈ U_t) (b : ℝ) (hb : Set.uIcc (0 : ℝ) b ⊆ U_s)
    (hφ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry φ) (U_t ×ˢ U_s)) :
    HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..b, φ t s)
      (∫ s in (0 : ℝ)..b, deriv (fun u ↦ φ u s) 0) 0 := by
  have h1 : ∀ᶠ t in nhds (0 : ℝ), (∫ s in (0 : ℝ)..b, φ t s) =
      b * ∫ u in Set.Ioc (0 : ℝ) 1, φ t (u * b) := by
    filter_upwards [hUt.mem_nhds h0] with t ht
    have hcont : ContinuousOn (fun s : ℝ ↦ φ t s) (Set.uIcc 0 b) :=
      hφ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ Set.mk_mem_prod ht (hb hs))
    exact intervalIntegral_eq_mul_setIntegral_unit_local (φ t) b hcont
  have hker_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (t : ℝ) (u : ℝ) ↦ φ t (u * b))
      (U_t ×ˢ Set.Icc (0 : ℝ) 1) :=
    hφ.comp (contDiff_fst.prodMk (contDiff_snd.mul contDiff_const)).contDiffOn
      (fun q hq ↦ Set.mk_mem_prod hq.1 (hb (mul_mem_uIcc_zero_local hq.2 b)))
  have hker : ContDiffOn ℝ 1 (Function.uncurry fun (t : ℝ) (u : ℝ) ↦ φ t (u * b))
      (U_t ×ˢ Set.Icc (0 : ℝ) 1) :=
    hker_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hparam := hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume) (x₀ := (0 : ℝ))
    (hUt.mem_nhds h0) isCompact_Icc (by simp) Set.Ioc_subset_Icc_self hker
  have hfd_point : ∀ s ∈ U_s, fderiv ℝ (fun x ↦ φ x s) 0 =
      (fderiv ℝ (Function.uncurry φ) (0, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    intro s hs; ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have h1_at :=
      ((hφ.contDiffAt ((hUt.prod hUs).mem_nhds (Set.mk_mem_prod h0 hs))).differentiableAt
        (by simp)).hasFDerivAt
    have hinl : HasFDerivAt (fun t : ℝ ↦ (t, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const s (0 : ℝ))
    exact congrArg (fun L ↦ L (1 : ℝ)) (h1_at.comp (0 : ℝ) hinl).fderiv
  have hfderiv_clm_cont : ContinuousOn (fun u : ℝ ↦ fderiv ℝ (fun x ↦ φ x (u * b)) 0)
      (Set.Icc (0 : ℝ) 1) := by
    have hfd_eq : Set.EqOn (fun u : ℝ ↦ fderiv ℝ (fun x ↦ φ x (u * b)) 0)
        (fun u : ℝ ↦ (fderiv ℝ (Function.uncurry φ) (0, u * b)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      fun u hu ↦ hfd_point (u * b) (hb (mul_mem_uIcc_zero_local hu b))
    refine ContinuousOn.congr ?_ hfd_eq
    exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ |>.flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
      ((hφ.fderiv_of_isOpen (m := (0 : ℕ)) (hUt.prod hUs) (by simp)).continuousOn.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
        (fun u hu ↦ Set.mk_mem_prod h0 (hb (mul_mem_uIcc_zero_local hu b))))
  have hfderiv_cont : ContinuousOn (fun u : ℝ ↦ deriv (fun t ↦ φ t (u * b)) 0)
      (Set.Icc (0 : ℝ) 1) := by
    have hfd_eq : Set.EqOn (fun u : ℝ ↦ deriv (fun t ↦ φ t (u * b)) 0)
        (fun u : ℝ ↦ fderiv ℝ (fun x ↦ φ x (u * b)) 0 1) (Set.Icc (0 : ℝ) 1) := by
      intro u _; dsimp only; rw [fderiv_eq_smul_deriv]; simp
    exact ((hfderiv_clm_cont.clm_apply continuousOn_const)).congr hfd_eq
  have hint_apply :
      (∫ u in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun x ↦ φ x (u * b)) 0) 1 =
        ∫ u in Set.Ioc (0 : ℝ) 1, deriv (fun t ↦ φ t (u * b)) 0 := by
    rw [ContinuousLinearMap.integral_apply
      (hfderiv_clm_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [fderiv_eq_smul_deriv]; simp
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ b * ∫ u in Set.Ioc (0 : ℝ) 1, φ t (u * b))
      (b * ∫ u in Set.Ioc (0 : ℝ) 1, deriv (fun t ↦ φ t (u * b)) 0) 0 := by
    rw [← hint_apply]; exact (hparam.hasDerivAt).const_mul b
  have hcont_d : ContinuousOn (fun s : ℝ ↦ deriv (fun u ↦ φ u s) 0) (Set.uIcc 0 b) := by
    have hfd_eq : Set.EqOn (fun s : ℝ ↦ deriv (fun u ↦ φ u s) 0)
        (fun s : ℝ ↦ (fderiv ℝ (Function.uncurry φ) (0, s)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ) 1) (Set.uIcc 0 b) := by
      intro s hs; dsimp only; rw [← hfd_point s (hb hs), fderiv_eq_smul_deriv]; simp
    refine ContinuousOn.congr ?_ hfd_eq
    exact (((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ |>.flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
      ((hφ.fderiv_of_isOpen (m := (0 : ℕ)) (hUt.prod hUs) (by simp)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ Set.mk_mem_prod h0 (hb hs)))).clm_apply continuousOn_const)
  refine (hderiv1.congr_of_eventuallyEq h1).congr_deriv ?_
  rw [intervalIntegral_eq_mul_setIntegral_unit_local _ b hcont_d]

private lemma exists_gradient_ball_zero_of_curlFree {ω : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {H : Fin ω → (Fin ω → ℝ) → ℝ}
    (hH_smooth : ∀ j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H j) (Metric.ball 0 ρ))
    (hH_curl : ∀ i j : Fin ω, ∀ y ∈ Metric.ball 0 ρ,
      partialCoord i (H j) y = partialCoord j (H i) y) :
    ∃ F : (Fin ω → ℝ) → ℝ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (Metric.ball 0 ρ) ∧
      ∀ i : Fin ω, ∀ y ∈ Metric.ball 0 ρ, partialCoord i F y = H i y := by
  let F : (Fin ω → ℝ) → ℝ := fun y ↦
    ∑ j : Fin ω, ∫ s in (0 : ℝ)..y j, H j (prefixOutputVec j y s)
  have hF_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (Metric.ball 0 ρ) := by
    have heq : Set.EqOn F
        (fun y ↦ ∑ j : Fin ω, y j *
          ∫ t in Set.Ioc (0 : ℝ) 1, H j (prefixOutputVec j y (t * y j)))
        (Metric.ball 0 ρ) := by
      intro y hy
      dsimp only [F]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcont : ContinuousOn (fun s : ℝ ↦ H j (prefixOutputVec j y s)) (Set.uIcc 0 (y j)) := by
        refine (hH_smooth j).continuousOn.comp
          ((contDiff_prefixOutputVec_local j).continuous.comp
            (continuous_const.prodMk continuous_id)).continuousOn fun s hs ↦ ?_
        refine prefixOutputVec_mem_ball_zero hρ j hy ?_
        have hdist : |y j| < ρ := by
          simpa [Real.dist_eq] using (dist_le_pi_dist y 0 j).trans_lt (Metric.mem_ball.mp hy)
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [abs_lt] at hdist ⊢ <;> constructor <;> linarith
      exact intervalIntegral_eq_mul_setIntegral_unit_local _ (y j) hcont
    have hsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : Fin ω → ℝ ↦ ∑ j : Fin ω, y j *
          ∫ t in Set.Ioc (0 : ℝ) 1, H j (prefixOutputVec j y (t * y j)))
        (Metric.ball 0 ρ) := by
      refine ContDiffOn.sum fun j _ ↦ ?_
      have hker : ContDiffOn ℝ (⊤ : ℕ∞)
          (Function.uncurry fun (y : Fin ω → ℝ) (t : ℝ) ↦
            H j (prefixOutputVec j y (t * y j)))
          (Metric.ball 0 ρ ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun q : (Fin ω → ℝ) × ℝ ↦ H j (prefixOutputVec j q.1 (q.2 * q.1 j)))
            (Metric.ball 0 ρ ×ˢ Set.Icc (0 : ℝ) 1) :=
          (hH_smooth j).comp
            ((contDiff_prefixOutputVec_local j).comp (contDiff_fst.prodMk
              (contDiff_snd.mul ((contDiff_coord_fin_local j).comp contDiff_fst)))).contDiffOn
            fun q hq ↦ by
              refine prefixOutputVec_mem_ball_zero hρ j hq.1 ?_
              have hdist : |q.1 j| < ρ := by
                simpa [Real.dist_eq] using
                  (dist_le_pi_dist q.1 0 j).trans_lt (Metric.mem_ball.mp hq.1)
              have ht1 : |q.2| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2.1], hq.2.2⟩
              calc |q.2 * q.1 j| = |q.2| * |q.1 j| := abs_mul _ _
                _ ≤ 1 * |q.1 j| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
                _ = |q.1 j| := one_mul _
                _ < ρ := hdist
        exact hsm.of_le le_rfl
      have hparam : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin ω → ℝ ↦
          ∫ t in Set.Ioc (0 : ℝ) 1, H j (prefixOutputVec j y (t * y j)))
          (Metric.ball 0 ρ) :=
        (ContDiffOn.parametric_integral (μ := MeasureTheory.volume)
          Metric.isOpen_ball isCompact_Icc Set.Ioc_subset_Icc_self hker (by simp)).of_le le_rfl
      exact (contDiff_coord_fin_local j).contDiffOn.mul hparam
    exact hsmooth.congr heq
  refine ⟨F, hF_smooth, fun i y hy ↦ ?_⟩
  rw [partialCoord_def]
  have hy_dist : dist y 0 < ρ := Metric.mem_ball.mp hy
  have hterm_deriv : ∀ j : Fin ω,
      HasDerivAt (fun t : ℝ ↦
        ∫ s in (0 : ℝ)..((y + t • Pi.single i 1) : Fin ω → ℝ) j,
          H j (prefixOutputVec j (y + t • Pi.single i 1) s))
        (if j.val < i.val then 0
         else if j = i then H i (prefixOutputVec i y (y i))
         else H i (prefixOutputVec j y (y j)) - H i (prefixOutputVec j y 0)) 0 := by
    intro j
    by_cases hji : j.val < i.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h]
      have hconst : (fun t : ℝ ↦
          ∫ s in (0 : ℝ)..((y + t • Pi.single i 1) : Fin ω → ℝ) j,
            H j (prefixOutputVec j (y + t • Pi.single i 1) s)) =
          fun _ ↦ ∫ s in (0 : ℝ)..y j, H j (prefixOutputVec j y s) := by
        ext t
        have hne : j ≠ i := fun h ↦ by subst h; omega
        simp [hne, prefixOutputVec_add_single_gt_local hji]
      rw [hconst]
      exact hasDerivAt_const 0 _
    · by_cases hjeq : j = i
      · subst hjeq
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hfn : (fun t : ℝ ↦
            ∫ s in (0 : ℝ)..((y + t • Pi.single j 1) : Fin ω → ℝ) j,
              H j (prefixOutputVec j (y + t • Pi.single j 1) s)) =
            fun t ↦ ∫ s in (0 : ℝ)..(y j + t), H j (prefixOutputVec j y s) := by
          ext t; simp [prefixOutputVec_add_single_eq_local j]
        rw [hfn]
        let U_s : Set ℝ := {s : ℝ | prefixOutputVec j y s ∈ Metric.ball 0 ρ}
        have hUs_open : IsOpen U_s :=
          Metric.isOpen_ball.preimage ((contDiff_prefixOutputVec_local j).continuous.comp
            (continuous_const.prodMk continuous_id))
        have hcont : ContinuousOn (fun s : ℝ ↦ H j (prefixOutputVec j y s)) U_s :=
          (hH_smooth j).continuousOn.comp
            ((contDiff_prefixOutputVec_local j).continuous.comp
              (continuous_const.prodMk continuous_id)).continuousOn fun _ hs ↦ hs
        have hsub : Set.uIcc 0 (y j) ⊆ U_s := by
          intro s hs
          refine prefixOutputVec_mem_ball_zero hρ j hy ?_
          have hdist : |y j| < ρ := by
            simpa [Real.dist_eq] using (dist_le_pi_dist y 0 j).trans_lt hy_dist
          rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [abs_lt] at hdist ⊢ <;> constructor <;> linarith
        have htop_mem : y j ∈ U_s := hsub Set.right_mem_uIcc
        have hftc := intervalIntegral.integral_hasDerivAt_right
          (hcont.mono hsub).intervalIntegrable
          (ContinuousAt.stronglyMeasurableAtFilter hUs_open
            (fun s hs ↦ hcont.continuousAt (hUs_open.mem_nhds hs)) (y j) htop_mem)
          (hcont.continuousAt (hUs_open.mem_nhds htop_mem))
        have hcomp := hftc.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (y j))
          (add_zero (y j)).symm
        rw [Function.comp_def] at hcomp
        simpa using hcomp
      · have hij : i.val < j.val := by
          have hne : j.val ≠ i.val := fun h ↦ hjeq (Fin.ext h); omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji,
          ite_eq_right_iff.mpr fun h ↦ absurd h hjeq]
        have hfn : (fun t : ℝ ↦
            ∫ s in (0 : ℝ)..((y + t • Pi.single i 1) : Fin ω → ℝ) j,
              H j (prefixOutputVec j (y + t • Pi.single i 1) s)) =
            fun t ↦ ∫ s in (0 : ℝ)..y j, H j (prefixOutputVec j y s + t • Pi.single i 1) := by
          ext t; simp [hjeq, prefixOutputVec_add_single_lt_local hij]
        rw [hfn]
        let r_t : ℝ := (ρ - dist y 0) / 2
        let r_s : ℝ := (ρ + dist y 0) / 2
        have hrt_pos : 0 < r_t := by dsimp [r_t]; linarith
        have hrs_lt : r_s < ρ := by dsimp [r_s]; linarith
        let U_t : Set ℝ := Metric.ball 0 r_t
        let U_s : Set ℝ := Metric.ball 0 r_s
        have huIcc_Us : Set.uIcc (0 : ℝ) (y j) ⊆ U_s := by
          intro s hs
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          have hyj : |y j| ≤ dist y 0 := by simpa [Real.dist_eq] using dist_le_pi_dist y 0 j
          have hrs_gt : dist y 0 < r_s := by dsimp [r_s]; linarith
          rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [abs_lt] <;> rw [abs_le] at hyj <;> constructor <;> linarith
        have hprod_ball : ∀ q ∈ U_t ×ˢ U_s,
            prefixOutputVec j y q.2 + q.1 • Pi.single i 1 ∈ Metric.ball 0 ρ := by
          rintro ⟨t, s⟩ hq
          rcases Set.mem_prod.mp hq with ⟨ht, hs⟩
          dsimp only at ht hs ⊢
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht hs
          rw [Metric.mem_ball, dist_pi_lt_iff hρ]
          intro m
          rw [Real.dist_eq, Pi.zero_apply, sub_zero, Pi.add_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul]
          by_cases hm_eq : m = j
          · rw [hm_eq, prefixOutputVec_self]
            have hne : j ≠ i := hjeq
            simp only [hne, ↓reduceIte, mul_zero, add_zero]
            exact hs.trans hrs_lt
          · have hbase : |prefixOutputVec j y s m| ≤ dist y 0 := by
              by_cases hm_lt : m.val < j.val
              · rw [prefixOutputVec_lt j m hm_lt]
                simpa [Real.dist_eq] using dist_le_pi_dist y 0 m
              · have hm_gt : j.val < m.val := by
                  have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h); omega
                rw [prefixOutputVec_gt j m hm_gt, abs_zero]
                exact dist_nonneg
            have hdelta : |t * (if m = i then (1 : ℝ) else 0)| ≤ |t| := by
              split_ifs <;> simp
            calc |prefixOutputVec j y s m + t * (if m = i then (1 : ℝ) else 0)|
                ≤ |prefixOutputVec j y s m| + |t * (if m = i then (1 : ℝ) else 0)| :=
                  abs_add_le _ _
              _ ≤ dist y 0 + |t| := add_le_add hbase hdelta
              _ < dist y 0 + r_t := add_lt_add_of_le_of_lt le_rfl ht
              _ = r_s := by dsimp [r_t, r_s]; ring
              _ < ρ := hrs_lt
        have hφ_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (Function.uncurry fun (t : ℝ) (s : ℝ) ↦
              H j (prefixOutputVec j y s + t • Pi.single i 1))
            (U_t ×ˢ U_s) :=
          (hH_smooth j).comp
            (((contDiff_prefixOutputVec_local j).comp (contDiff_const.prodMk contDiff_snd)).add
              (contDiff_fst.smul contDiff_const)).contDiffOn hprod_ball
        have hparam := hasDerivAt_integral_param_open_local
          (fun t s ↦ H j (prefixOutputVec j y s + t • Pi.single i 1))
          Metric.isOpen_ball Metric.isOpen_ball (Metric.mem_ball_self hrt_pos)
          (y j) huIcc_Us hφ_smooth
        have hderiv_eq : (∫ s in (0 : ℝ)..y j,
            deriv (fun t : ℝ ↦ H j (prefixOutputVec j y s + t • Pi.single i 1)) 0) =
            H i (prefixOutputVec j y (y j)) - H i (prefixOutputVec j y 0) := by
          have hball_s : ∀ s ∈ Set.uIcc (0 : ℝ) (y j),
              prefixOutputVec j y s ∈ Metric.ball 0 ρ := by
            intro s hs
            have h := hprod_ball (0, s) (Set.mk_mem_prod (Metric.mem_ball_self hrt_pos)
              (huIcc_Us hs))
            simpa using h
          have hintegrand : Set.EqOn
              (fun s : ℝ ↦ deriv (fun t : ℝ ↦ H j (prefixOutputVec j y s + t • Pi.single i 1)) 0)
              (fun s : ℝ ↦ deriv (fun u : ℝ ↦ H i (prefixOutputVec j y u)) s)
              (Set.uIcc 0 (y j)) := by
            intro s hs
            dsimp only
            have hz_ball : prefixOutputVec j y s ∈ Metric.ball 0 ρ := hball_s s hs
            have hHj_at := (hH_smooth j).contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball)
            have hHi_at := (hH_smooth i).contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball)
            have hd1 : deriv (fun t : ℝ ↦ H j (prefixOutputVec j y s + t • Pi.single i 1)) 0 =
                partialCoord i (H j) (prefixOutputVec j y s) := by
              rw [partialCoord_def]
              have hline : HasDerivAt (fun t : ℝ ↦ prefixOutputVec j y s + t • Pi.single i 1)
                  (Pi.single i 1) 0 := by
                have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add
                  (prefixOutputVec j y s)
                rwa [one_smul] at h1
              have hfd : HasFDerivAt (H j) (fderiv ℝ (H j) (prefixOutputVec j y s))
                  (prefixOutputVec j y s + (0 : ℝ) • Pi.single i 1) := by
                rw [zero_smul, add_zero]; exact (hHj_at.differentiableAt (by simp)).hasFDerivAt
              have hc := hfd.comp_hasDerivAt (0 : ℝ) hline
              rw [Function.comp_def] at hc; simpa using hc.deriv
            have hd2 : deriv (fun u : ℝ ↦ H i (prefixOutputVec j y u)) s =
                partialCoord j (H i) (prefixOutputVec j y s) := by
              have hshift : ∀ u : ℝ, prefixOutputVec j y (s + u) =
                  prefixOutputVec j y s + u • Pi.single j 1 := by
                intro u; ext m
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                by_cases hm_lt : m.val < j.val
                · rw [prefixOutputVec_lt j m hm_lt, prefixOutputVec_lt j m hm_lt]
                  have hne : m ≠ j := fun h ↦ by subst h; omega
                  simp [hne]
                · by_cases hm_eq : m = j
                  · subst hm_eq; rw [prefixOutputVec_self, prefixOutputVec_self]; simp
                  · have hm_gt : j.val < m.val := by
                      have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h); omega
                    rw [prefixOutputVec_gt j m hm_gt, prefixOutputVec_gt j m hm_gt]
                    have hne : m ≠ j := fun h ↦ by subst h; omega
                    simp [hne]
              have hd0 : HasDerivAt (fun u : ℝ ↦ H i (prefixOutputVec j y (s + u)))
                  (partialCoord j (H i) (prefixOutputVec j y s)) 0 := by
                have hfn : (fun u : ℝ ↦ H i (prefixOutputVec j y (s + u))) =
                    fun u ↦ H i (prefixOutputVec j y s + u • Pi.single j 1) :=
                  funext fun u ↦ by rw [hshift u]
                rw [hfn, partialCoord_def]
                have hfd : HasFDerivAt (H i) (fderiv ℝ (H i) (prefixOutputVec j y s))
                    (prefixOutputVec j y s + (0 : ℝ) • Pi.single j 1) := by
                  rw [zero_smul, add_zero]; exact (hHi_at.differentiableAt (by simp)).hasFDerivAt
                have hline : HasDerivAt (fun u : ℝ ↦ prefixOutputVec j y s + u • Pi.single j 1)
                    (Pi.single j 1) 0 := by
                  have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add
                    (prefixOutputVec j y s)
                  rwa [one_smul] at h1
                exact hfd.comp_hasDerivAt (0 : ℝ) hline
              have hd_sub := hd0.comp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
              rw [Function.comp_def] at hd_sub
              have heq : (fun x : ℝ ↦ H i (prefixOutputVec j y (s + (id x - s)))) =
                  fun u ↦ H i (prefixOutputVec j y u) := by ext x; simp
              rw [heq] at hd_sub
              simpa using hd_sub.deriv
            rw [hd1, hd2, hH_curl i j _ hz_ball]
          rw [intervalIntegral.integral_congr hintegrand]
          have hderiv_line : ∀ s ∈ Set.uIcc (0 : ℝ) (y j),
              HasDerivAt (fun u : ℝ ↦ H i (prefixOutputVec j y u))
                (partialCoord j (H i) (prefixOutputVec j y s)) s := by
            intro s hs
            have hz_ball : prefixOutputVec j y s ∈ Metric.ball 0 ρ := hball_s s hs
            have hHi_at := (hH_smooth i).contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball)
            have hshift : ∀ u : ℝ, prefixOutputVec j y (s + u) =
                prefixOutputVec j y s + u • Pi.single j 1 := by
              intro u; ext m
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hm_lt : m.val < j.val
              · rw [prefixOutputVec_lt j m hm_lt, prefixOutputVec_lt j m hm_lt]
                have hne : m ≠ j := fun h ↦ by subst h; omega
                simp [hne]
              · by_cases hm_eq : m = j
                · subst hm_eq; rw [prefixOutputVec_self, prefixOutputVec_self]; simp
                · have hm_gt : j.val < m.val := by
                    have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h); omega
                  rw [prefixOutputVec_gt j m hm_gt, prefixOutputVec_gt j m hm_gt]
                  have hne : m ≠ j := fun h ↦ by subst h; omega
                  simp [hne]
            have hd0 : HasDerivAt (fun u : ℝ ↦ H i (prefixOutputVec j y (s + u)))
                (partialCoord j (H i) (prefixOutputVec j y s)) 0 := by
              have hfn : (fun u : ℝ ↦ H i (prefixOutputVec j y (s + u))) =
                  fun u ↦ H i (prefixOutputVec j y s + u • Pi.single j 1) :=
                funext fun u ↦ by rw [hshift u]
              rw [hfn, partialCoord_def]
              have hfd : HasFDerivAt (H i) (fderiv ℝ (H i) (prefixOutputVec j y s))
                  (prefixOutputVec j y s + (0 : ℝ) • Pi.single j 1) := by
                rw [zero_smul, add_zero]; exact (hHi_at.differentiableAt (by simp)).hasFDerivAt
              have hline : HasDerivAt (fun u : ℝ ↦ prefixOutputVec j y s + u • Pi.single j 1)
                  (Pi.single j 1) 0 := by
                have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add
                  (prefixOutputVec j y s)
                rwa [one_smul] at h1
              exact hfd.comp_hasDerivAt (0 : ℝ) hline
            have hd_sub := hd0.comp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
            rw [Function.comp_def] at hd_sub
            have heq : (fun x : ℝ ↦ H i (prefixOutputVec j y (s + (id x - s)))) =
                fun u ↦ H i (prefixOutputVec j y u) := by ext x; simp
            rw [heq] at hd_sub
            simpa using hd_sub
          have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_line ?_
          · have hcongr : (∫ s in (0 : ℝ)..y j, deriv (fun u ↦ H i (prefixOutputVec j y u)) s) =
                ∫ s in (0 : ℝ)..y j, partialCoord j (H i) (prefixOutputVec j y s) :=
              intervalIntegral.integral_congr fun s hs ↦ (hderiv_line s hs).deriv
            rw [hcongr, hint_eq]
          · have hcont_p : ContinuousOn
                (fun s : ℝ ↦ partialCoord j (H i) (prefixOutputVec j y s))
                (Set.uIcc 0 (y j)) :=
              (contDiffOn_partialCoord_local Metric.isOpen_ball (hH_smooth i) j).continuousOn.comp
                ((contDiff_prefixOutputVec_local j).continuous.comp
                  (continuous_const.prodMk continuous_id)).continuousOn
                (fun s hs ↦ hball_s s hs)
            exact hcont_p.intervalIntegrable
        rwa [hderiv_eq] at hparam
  have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm_deriv j
  have hF_deriv : HasDerivAt (fun t : ℝ ↦ F (y + t • Pi.single i 1))
      (fderiv ℝ F y (Pi.single i 1)) 0 := by
    have hF_at := hF_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    have hfd : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • Pi.single i 1) := by
      rw [zero_smul, add_zero]; exact (hF_at.differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add y
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    change HasDerivAt (fun t : ℝ ↦ F (y + t • Pi.single i 1))
      ((fderiv ℝ F y) (Pi.single i 1)) 0 at hcomp
    exact hcomp
  rw [hF_deriv.unique hsum_deriv]
  have hω_pos : 0 < ω := Fin.pos i
  let f : ℕ → ℝ := fun m ↦
    if hm : m < ω then H i (prefixOutputVec ⟨m, hm⟩ y (y ⟨m, hm⟩)) else 0
  have hsum_eq :
      (∑ j : Fin ω,
        if j.val < i.val then 0
        else if j = i then H i (prefixOutputVec i y (y i))
        else H i (prefixOutputVec j y (y j)) - H i (prefixOutputVec j y 0)) =
      ∑ m ∈ Finset.Ico i.val ω,
        (if m = i.val then f i.val else f m - f (m - 1)) := by
    have hbij :
        (∑ j : Fin ω,
          if j.val < i.val then 0
          else if j = i then H i (prefixOutputVec i y (y i))
          else H i (prefixOutputVec j y (y j)) - H i (prefixOutputVec j y 0)) =
        ∑ m ∈ Finset.range ω,
          (if m < i.val then 0 else if m = i.val then f i.val else f m - f (m - 1)) := by
      refine Finset.sum_bij (fun j _ ↦ j.val)
        (fun j _ ↦ Finset.mem_range.mpr j.isLt) (fun j₁ _ j₂ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩) ?_
      intro j _
      by_cases hji : j.val < i.val
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h,
          ite_eq_left_iff.mpr fun h ↦ absurd hji h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji,
          ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        by_cases hjeq : j = i
        · rw [hjeq]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          simp [f, i.isLt]
        · have hjval_ne : j.val ≠ i.val := fun h ↦ hjeq (Fin.ext h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjeq,
            ite_eq_right_iff.mpr fun h ↦ absurd h hjval_ne]
          have hj_pos : 0 < j.val := by omega
          obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj_pos)
          have hm_lt : m < ω := by have := j.isLt; omega
          have hj_fin : j = ⟨m + 1, by omega⟩ := Fin.ext hm_eq
          dsimp [f]; simp only [j.isLt, show j.val - 1 < ω by omega, ↓reduceDIte]
          congr 1
          have hsub_fin : (⟨j.val - 1, by omega⟩ : Fin ω) = ⟨m, hm_lt⟩ := by
            ext; dsimp; omega
          rw [hsub_fin, hj_fin, prefixOutputVec_succ_zero_local]
    rw [hbij, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le i.val) i.isLt.le]
    have hzero_bot :
        (∑ m ∈ Finset.Ico 0 i.val,
          if m < i.val then 0 else if m = i.val then f i.val else f m - f (m - 1)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hm).2 h
    rw [hzero_bot, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hm).1 (Nat.not_le.mpr h)
  rw [hsum_eq, Finset.sum_eq_sum_Ico_succ_bot (by omega : i.val < ω),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have htail :
      (∑ m ∈ Finset.Ico (i.val + 1) ω, (if m = i.val then f i.val else f m - f (m - 1))) =
      ∑ k ∈ Finset.range (ω - (i.val + 1)), (f (i.val + 1 + k) - f (i.val + k)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right_iff.mpr (by omega)]
    have hsub : i.val + 1 + k - 1 = i.val + k := by omega
    rw [hsub]
  rw [htail]
  simp only [Nat.add_assoc, Nat.add_comm 1, Finset.sum_range_sub (fun k ↦ f (i.val + k)),
    Nat.add_zero, add_sub_cancel]
  have htop_idx : i.val + (ω - (i.val + 1)) = ω - 1 := by omega
  rw [htop_idx]
  dsimp [f]
  simp only [Nat.sub_lt hω_pos Nat.one_pos, ↓reduceDIte, prefixOutputVec_last_self_local hω_pos y]

/-- **Poincaré Lemma on an Open Ball**: any smooth curl-free vector field
`H : Fin ω → (Fin ω → ℝ) → ℝ` on `Metric.ball y₀ ρ` (`∂_i H_j = ∂_j H_i`) is the gradient
of a smooth potential `F : (Fin ω → ℝ) → ℝ` on `Metric.ball y₀ ρ`. -/
theorem exists_gradient_ball_of_curlFree {ω : ℕ} (y₀ : Fin ω → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {H : Fin ω → (Fin ω → ℝ) → ℝ}
    (hH_smooth : ∀ j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H j) (Metric.ball y₀ ρ))
    (hH_curl : ∀ i j : Fin ω, ∀ y ∈ Metric.ball y₀ ρ,
      partialCoord i (H j) y = partialCoord j (H i) y) :
    ∃ F : (Fin ω → ℝ) → ℝ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (Metric.ball y₀ ρ) ∧
      ∀ i : Fin ω, ∀ y ∈ Metric.ball y₀ ρ, partialCoord i F y = H i y := by
  let H₀ : Fin ω → (Fin ω → ℝ) → ℝ := fun j z ↦ H j (y₀ + z)
  have hH₀_smooth : ∀ j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H₀ j) (Metric.ball 0 ρ) := fun j ↦
    (hH_smooth j).comp (contDiff_const.add contDiff_id).contDiffOn fun z hz ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hpart_shift : ∀ (g : (Fin ω → ℝ) → ℝ) (k : Fin ω) (z : Fin ω → ℝ),
      DifferentiableAt ℝ g (y₀ + z) →
      partialCoord k (fun w ↦ g (y₀ + w)) z = partialCoord k g (y₀ + z) := by
    intro g k z hg
    rw [partialCoord_def, partialCoord_def]
    have hadd : HasFDerivAt (fun w : Fin ω → ℝ ↦ y₀ + w) (ContinuousLinearMap.id ℝ (Fin ω → ℝ)) z :=
      (hasFDerivAt_id z).const_add y₀
    have hc := (hg.hasFDerivAt.comp z hadd).fderiv
    change (fderiv ℝ (g ∘ fun w ↦ y₀ + w) z) (Pi.single k 1) = _
    rw [hc, ContinuousLinearMap.comp_id]
  have hH₀_curl : ∀ i j : Fin ω, ∀ z ∈ Metric.ball 0 ρ,
      partialCoord i (H₀ j) z = partialCoord j (H₀ i) z := by
    intro i j z hz
    have hmem : y₀ + z ∈ Metric.ball y₀ ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hdi := ((hH_smooth i).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt
      (by simp)
    have hdj := ((hH_smooth j).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt
      (by simp)
    rw [hpart_shift (H j) i z hdj, hpart_shift (H i) j z hdi, hH_curl i j (y₀ + z) hmem]
  obtain ⟨F₀, hF₀_smooth, hF₀_grad⟩ :=
    exists_gradient_ball_zero_of_curlFree hρ hH₀_smooth hH₀_curl
  let F : (Fin ω → ℝ) → ℝ := fun y ↦ F₀ (y - y₀)
  refine ⟨F, hF₀_smooth.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hy, ?_⟩
  intro i y hy
  have hy0 : y - y₀ ∈ Metric.ball 0 ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hF0_diff := (hF₀_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy0)).differentiableAt
    (by simp)
  rw [partialCoord_def]
  have hsub : HasFDerivAt (fun w : Fin ω → ℝ ↦ w - y₀) (ContinuousLinearMap.id ℝ (Fin ω → ℝ)) y :=
    (hasFDerivAt_id y).sub_const y₀
  have hc := (hF0_diff.hasFDerivAt.comp y hsub).fderiv
  change (fderiv ℝ (F₀ ∘ fun w ↦ w - y₀) y) (Pi.single i 1) = _
  rw [hc, ContinuousLinearMap.comp_id, ← partialCoord_def, hF₀_grad i (y - y₀) hy0]
  dsimp [H₀]; simp

end Papers.arxiv_2608_18804
