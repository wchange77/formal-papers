module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs
public import Papers.arxiv_2103_16537.SRVTPreShape
public import Papers.arxiv_2103_16537.OptimalReparamExistence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backward Finite-Difference SRVT and Forcing Approximation

Formalisation of Appendix A (`chapters/appendix.tex`) for `arXiv:2103.16537` under standard Lean
axioms: backward finite-difference SRVT approximations `fdSrvt` / `fdSrvtStep`, forcing
approximations `fdForcing` / `fdForcingStep`, uniform convergence on compact subintervals
$[a, 1] \subseteq (0, 1]$, pointwise consistency, and uniform forcing convergence on compact
rectangles $[a, 1] \times [b, 1] \subseteq (0, 1]^2$.

## Main declarations

* `Papers.arxiv_2103_16537.fdSrvt`, `fdSrvtStep`, `fdForcing`, `fdForcingStep`: finite-difference
  SRVT and forcing operators.
* `Papers.arxiv_2103_16537.fdSrvtStep_eq`, `mul_fdForcingStep_eq`, `mul_fdForcing_eq`: scaling
  and normalisation identities.
* `Papers.arxiv_2103_16537.uniform_fdSrvt`, `tendsto_fdSrvt`,
  `tendsto_fdSrvt_of_curveLength_eq_one`, `tendsto_fdSrvtStep`,
  `tendsto_fdSrvtStep_of_curveLength_eq_one`: pointwise and uniform SRVT convergence.
* `Papers.arxiv_2103_16537.tendsto_fdForcing`, `tendsto_fdForcing_of_curveLength_eq_one`,
  `tendsto_fdForcingStep`, `tendsto_fdForcingStep_of_curveLength_eq_one`, `uniform_fdForcing`:
  pointwise and uniform forcing convergence.

## Source correspondence

* `chapters/appendix.tex`: Appendix A. Relative to `srvt` (Section 2), backward differences
  converge to `Real.sqrt (curveLength c) • srvt c t` on $(0, 1]$, matching `srvt c t` when
  `curveLength c = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal

private lemma zero_mem_u01 : (0 : ℝ) ∈ unitInterval01 := by simp

/-! ### Section 4: Backward Finite-Difference SRVT Approximation -/

/-- Backward finite-difference SRVT approximation
$(c(t) - c(t - h)) / \sqrt{h \lVert c(t) - c(t - h) \rVert}$. -/
def fdSrvt {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) (h t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (h * ‖c t - c (t - h)‖))⁻¹ • (c t - c (t - h))

/-- Definitional unfolding of `fdSrvt`. -/
theorem fdSrvt_def {d : ℕ} : (fdSrvt (d := d)) =
    fun c h t ↦ (Real.sqrt (h * ‖c t - c (t - h)‖))⁻¹ • (c t - c (t - h)) := by rfl

@[simp] theorem fdSrvt_apply {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) (h t : ℝ) :
    fdSrvt c h t = (Real.sqrt (h * ‖c t - c (t - h)‖))⁻¹ • (c t - c (t - h)) := by rfl

/-- Multi-step backward finite-difference SRVT approximation
$(c(t) - c(t - k h)) / \sqrt{h \lVert c(t) - c(t - k h) \rVert}$. -/
def fdSrvtStep {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) (k h t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (h * ‖c t - c (t - k * h)‖))⁻¹ • (c t - c (t - k * h))

/-- Definitional unfolding of `fdSrvtStep`. -/
theorem fdSrvtStep_def {d : ℕ} : (fdSrvtStep (d := d)) =
    fun c k h t ↦ (Real.sqrt (h * ‖c t - c (t - k * h)‖))⁻¹ • (c t - c (t - k * h)) := by rfl

@[simp] theorem fdSrvtStep_apply {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) (k h t : ℝ) :
    fdSrvtStep c k h t =
      (Real.sqrt (h * ‖c t - c (t - k * h)‖))⁻¹ • (c t - c (t - k * h)) := by rfl

/-- Backward finite-difference forcing approximation
$\max\{\langle \mathrm{fdSrvt}\,c_1\,h\,x_0, \mathrm{fdSrvt}\,c_2\,h\,x_1\rangle, 0\}$. -/
def fdForcing {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max ⟪fdSrvt c₁ h (x 0), fdSrvt c₂ h (x 1)⟫_ℝ 0

/-- Definitional unfolding of `fdForcing`. -/
theorem fdForcing_def {d : ℕ} : (fdForcing (d := d)) =
    fun c₁ c₂ h x ↦ max ⟪fdSrvt c₁ h (x 0), fdSrvt c₂ h (x 1)⟫_ℝ 0 := by rfl

@[simp] theorem fdForcing_apply {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fdForcing c₁ c₂ h x = max ⟪fdSrvt c₁ h (x 0), fdSrvt c₂ h (x 1)⟫_ℝ 0 := by rfl

/-- Multi-step backward finite-difference forcing approximation
$\max\{\langle \mathrm{fdSrvtStep}\,c_1\,k\,h\,x_0,
\mathrm{fdSrvtStep}\,c_2\,l\,h\,x_1\rangle, 0\}$. -/
def fdForcingStep {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) (k l h : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max ⟪fdSrvtStep c₁ k h (x 0), fdSrvtStep c₂ l h (x 1)⟫_ℝ 0

/-- Definitional unfolding of `fdForcingStep`. -/
theorem fdForcingStep_def {d : ℕ} : (fdForcingStep (d := d)) =
    fun c₁ c₂ k l h x ↦ max ⟪fdSrvtStep c₁ k h (x 0), fdSrvtStep c₂ l h (x 1)⟫_ℝ 0 := by rfl

@[simp] theorem fdForcingStep_apply {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) (k l h : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fdForcingStep c₁ c₂ k l h x =
      max ⟪fdSrvtStep c₁ k h (x 0), fdSrvtStep c₂ l h (x 1)⟫_ℝ 0 := by rfl

theorem fdSrvtStep_eq {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) {k h : ℝ}
    (hk : 0 ≤ k) (t : ℝ) : fdSrvtStep c k h t = Real.sqrt k • fdSrvt c (k * h) t := by
  rcases hk.eq_or_lt with rfl | hkpos
  · simp [fdSrvtStep_apply]
  · rw [fdSrvtStep_apply, fdSrvt_apply, smul_smul]; congr 1
    rw [show k * h * ‖c t - c (t - k * h)‖ = k * (h * ‖c t - c (t - k * h)‖) by ring,
      Real.sqrt_mul hkpos.le, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hkpos).ne']

theorem mul_fdForcingStep_eq {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) {k l h : ℝ}
    (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 2)) :
    h * fdForcingStep c₁ c₂ k l h x =
      max ⟪(Real.sqrt ‖c₁ (x 0) - c₁ (x 0 - k * h)‖)⁻¹ • (c₁ (x 0) - c₁ (x 0 - k * h)),
        (Real.sqrt ‖c₂ (x 1) - c₂ (x 1 - l * h)‖)⁻¹ • (c₂ (x 1) - c₂ (x 1 - l * h))⟫_ℝ 0 := by
  rcases hh.eq_or_lt with rfl | hpos
  · simp [fdForcingStep_apply]
  · rw [fdForcingStep_apply, mul_max_of_nonneg _ _ hpos.le, mul_zero]; congr 1
    simp only [fdSrvtStep_apply, real_inner_smul_left, real_inner_smul_right,
      Real.sqrt_mul hpos.le, mul_inv]
    have hinv : (Real.sqrt h)⁻¹ * (Real.sqrt h)⁻¹ = h⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le]
    calc _ = (h * ((Real.sqrt h)⁻¹ * (Real.sqrt h)⁻¹)) *
          ((Real.sqrt ‖c₁ (x 0) - c₁ (x 0 - k * h)‖)⁻¹ *
            ((Real.sqrt ‖c₂ (x 1) - c₂ (x 1 - l * h)‖)⁻¹ *
              ⟪c₁ (x 0) - c₁ (x 0 - k * h), c₂ (x 1) - c₂ (x 1 - l * h)⟫_ℝ)) := by ring
      _ = _ := by rw [hinv, mul_inv_cancel₀ hpos.ne', one_mul]; ring

theorem mul_fdForcing_eq {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 2)) :
    h * fdForcing c₁ c₂ h x =
      max ⟪(Real.sqrt ‖c₁ (x 0) - c₁ (x 0 - h)‖)⁻¹ • (c₁ (x 0) - c₁ (x 0 - h)),
        (Real.sqrt ‖c₂ (x 1) - c₂ (x 1 - h)‖)⁻¹ • (c₂ (x 1) - c₂ (x 1 - h))⟫_ℝ 0 := by
  simpa [fdForcing_apply, fdForcingStep_apply, fdSrvtStep_apply, fdSrvt_apply] using
    mul_fdForcingStep_eq c₁ c₂ (k := 1) (l := 1) hh x

private lemma fdSrvt_eq_slope_rescale {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) {h : ℝ}
    (hh : 0 < h) (t : ℝ) :
    let w := h⁻¹ • (c t - c (t - h))
    fdSrvt c h t = (Real.sqrt ‖w‖)⁻¹ • w := by
  intro w; rw [fdSrvt_apply]
  have hcw : c t - c (t - h) = h • w := by simp [w, smul_smul, mul_inv_cancel₀ hh.ne']
  have hnorm : ‖c t - c (t - h)‖ = h * ‖w‖ := by rw [hcw, norm_smul, Real.norm_of_nonneg hh.le]
  rw [hnorm, hcw, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le, smul_smul]
  by_cases hw : ‖w‖ = 0
  · simp [norm_eq_zero.mp hw]
  · have hs := (Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw))).ne'
    congr 1; field_simp [hh.ne', hs]

private lemma sqrt_len_smul_srvt_eq {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) (t : ℝ) :
    Real.sqrt (curveLength c) • srvt c t =
      (Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹ • derivWithin c unitInterval01 t := by
  rw [srvt_def, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (curveLength_pos hc)).ne', one_smul]

private lemma curveLength_nonneg {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ curveLength c := by
  rw [curveLength_def]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _

/-- Uniform convergence on compact subintervals $[a, 1] \subseteq (0, 1]$ of the backward
finite-difference SRVT `fdSrvt c h t` to $\sqrt{\mathrm{Length}(c)}\,Q(c)(t)$ as
$h \to 0^+$. -/
theorem uniform_fdSrvt {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c)
    {a : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ t ∈ Set.Icc a 1,
      ‖fdSrvt c h t - Real.sqrt (curveLength c) • srvt c t‖ < ε := by
  intro ε hε; let v := derivWithin c unitInterval01
  have hv_cont : ContinuousOn v unitInterval01 := continuousOn_derivWithin_of_isC1Immersion hc
  have h01_comp : IsCompact unitInterval01 := unitInterval01_def ▸ isCompact_Icc
  obtain ⟨tmin, htmin, hmin⟩ :=
    h01_comp.exists_isMinOn ⟨0, zero_mem_u01⟩ (continuous_norm.comp_continuousOn hv_cont)
  obtain ⟨tmax, _, hmax⟩ :=
    h01_comp.exists_isMaxOn ⟨0, zero_mem_u01⟩ (continuous_norm.comp_continuousOn hv_cont)
  let m := ‖v tmin‖; let M := ‖v tmax‖
  have hm_pos : 0 < m := norm_pos_iff.mpr ((isC1Immersion_iff.mp hc).2 tmin htmin)
  let K : Set (EuclideanSpace ℝ (Fin d)) := {w | m / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ M + 1}
  have hK_comp : IsCompact K := IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (M + 1))
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun _ hw ↦ mem_closedBall_zero_iff.mpr hw.2
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦ (Real.sqrt ‖w‖)⁻¹ • w
  have hΦ_cont : ContinuousOn Φ K :=
    ((Real.continuous_sqrt.comp continuous_norm).continuousOn.inv₀ fun w (hw : w ∈ K) ↦
      (Real.sqrt_pos.mpr (lt_of_lt_of_le (half_pos hm_pos) hw.1)).ne').smul continuousOn_id
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hΦ_cont) ε hε
  let η := min (m / 2) (min 1 (δ₁ / 2))
  have hη_pos : 0 < η := lt_min (half_pos hm_pos) (lt_min zero_lt_one (half_pos hδ₁_pos))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    (h01_comp.uniformContinuousOn_of_continuous hv_cont) η hη_pos
  refine ⟨min a δ₂, lt_min ha hδ₂_pos, fun h hh t ht ↦ ?_⟩
  have hh0 : 0 < h := hh.1
  have ht01 : t ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨ha.le.trans ht.1, ht.2⟩
  have hth01 : t - h ∈ unitInterval01 :=
    mem_unitInterval01_iff.mpr ⟨by linarith [ht.1, hh.2, min_le_left a δ₂], by linarith [ht.2]⟩
  have hsub2 : uIcc (t - h) t ⊆ unitInterval01 := by
    rw [uIcc_of_le (by linarith), unitInterval01_def]
    exact Icc_subset_Icc (mem_unitInterval01_iff.mp hth01).1 ht.2
  have hi2 : IntervalIntegrable v volume (t - h) t := (hv_cont.mono hsub2).intervalIntegrable
  have hc_int : c t - c (t - h) = ∫ s in (t - h)..t, v s := by
    have h1 := integral_derivWithin_unitInterval01_eq_sub (isC1Immersion_iff.mp hc).1 ht01
    have h2 := integral_derivWithin_unitInterval01_eq_sub (isC1Immersion_iff.mp hc).1 hth01
    have hsub1 : uIcc 0 (t - h) ⊆ unitInterval01 := by
      rw [uIcc_of_le (mem_unitInterval01_iff.mp hth01).1, unitInterval01_def]
      exact Icc_subset_Icc_right (mem_unitInterval01_iff.mp hth01).2
    have hsub := eq_sub_of_add_eq'
      (intervalIntegral.integral_add_adjacent_intervals (hv_cont.mono hsub1).intervalIntegrable hi2)
    rw [h1, h2] at hsub; rw [hsub]; abel
  let w := h⁻¹ • (c t - c (t - h))
  have hdiff_eq : w - v t = h⁻¹ • ∫ s in (t - h)..t, (v s - v t) := by
    have hconst : (∫ _ in (t - h)..t, v t) = h • v t := by
      rw [intervalIntegral.integral_const, sub_sub_cancel]
    rw [show w = h⁻¹ • ∫ s in (t - h)..t, v s from by simp [w, hc_int],
      intervalIntegral.integral_sub hi2 intervalIntegrable_const, hconst,
      smul_sub, smul_smul, inv_mul_cancel₀ hh0.ne', one_smul]
  have hnorm_sub : ‖w - v t‖ ≤ η := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh0.le)]
    have hbd : ‖∫ s in (t - h)..t, (v s - v t)‖ ≤ η * |t - (t - h)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le (by linarith)] at hs
      have hs01 : s ∈ unitInterval01 := mem_unitInterval01_iff.mpr
        ⟨(mem_unitInterval01_iff.mp hth01).1.trans hs.1.le, hs.2.trans ht.2⟩
      exact (hδ₂ s hs01 t ht01 (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1, hh.2, min_le_right a δ₂],
          by linarith [hs.2, hh.2, min_le_right a δ₂]⟩)).le
    rw [show t - (t - h) = h by ring, abs_of_pos hh0] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh0.le)).trans_eq (by field_simp [hh0.ne'])
  have hv_bd : ∀ s ∈ unitInterval01, m ≤ ‖v s‖ ∧ ‖v s‖ ≤ M := fun s hs ↦ ⟨hmin hs, hmax hs⟩
  have hv_mem : v t ∈ K :=
    ⟨(half_le_self hm_pos.le).trans (hv_bd t ht01).1, (hv_bd t ht01).2.trans (by linarith)⟩
  have hw_mem : w ∈ K := by
    have hη_le : η ≤ min (m / 2) 1 := min_le_min le_rfl (min_le_left _ _)
    have h1 : ‖w - v t‖ ≤ m / 2 := hnorm_sub.trans (hη_le.trans (min_le_left _ _))
    have h2 : ‖w - v t‖ ≤ 1 := hnorm_sub.trans (hη_le.trans (min_le_right _ _))
    have htri := norm_le_norm_sub_add (v t) w; rw [norm_sub_rev] at htri
    exact ⟨by linarith [(hv_bd t ht01).1],
      by linarith [norm_le_norm_sub_add w (v t), (hv_bd t ht01).2]⟩
  have hw_dist : dist w (v t) < δ₁ := by
    rw [dist_eq_norm]
    exact hnorm_sub.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
      (half_lt_self hδ₁_pos))
  have hres' : ‖Φ w - Φ (v t)‖ < ε := by
    simpa only [dist_eq_norm] using hδ₁ w hw_mem (v t) hv_mem hw_dist
  dsimp only [Φ] at hres'
  rwa [← fdSrvt_eq_slope_rescale c hh0 t, ← sqrt_len_smul_srvt_eq hc t] at hres'

/-- Pointwise consistency of backward finite-difference SRVT on $(0, 1]$:
`fdSrvt c h t` converges to $\sqrt{\mathrm{Length}(c)}\,Q(c)(t)$ as $h \to 0^+$. -/
theorem tendsto_fdSrvt {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun h ↦ fdSrvt c h t) (𝓝[>] 0) (𝓝 (Real.sqrt (curveLength c) • srvt c t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨h₀, hh₀, hbound⟩ := uniform_fdSrvt hc ht.1 ε hε
  refine ⟨h₀, hh₀, fun {h} (hh0 : 0 < h) hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hdist
  rw [dist_eq_norm]; exact hbound h ⟨hh0, hdist⟩ t ⟨le_rfl, ht.2⟩

/-- Unit-length corollary: when $\mathrm{Length}(c) = 1$, `fdSrvt c h t` converges directly to
$Q(c)(t)$ as $h \to 0^+$. -/
theorem tendsto_fdSrvt_of_curveLength_eq_one {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) (hlen : curveLength c = 1) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun h ↦ fdSrvt c h t) (𝓝[>] 0) (𝓝 (srvt c t)) := by
  simpa [hlen] using tendsto_fdSrvt hc ht

/-- Multi-step backward finite-difference SRVT consistency on $(0, 1]$:
`fdSrvtStep c k h t` converges to $\sqrt{k\,\mathrm{Length}(c)}\,Q(c)(t)$ as $h \to 0^+$. -/
theorem tendsto_fdSrvtStep {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c)
    {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun h ↦ fdSrvtStep c k h t) (𝓝[>] 0)
      (𝓝 ((Real.sqrt k * Real.sqrt (curveLength c)) • srvt c t)) := by
  have hmul : Tendsto (fun h : ℝ ↦ k * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [mul_zero] using ((continuous_const_mul k).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))),
      eventually_of_mem self_mem_nhdsWithin fun _ hh ↦ mul_pos hk hh⟩
  have hten := ((tendsto_fdSrvt hc ht).comp hmul).const_smul (Real.sqrt k)
  rw [smul_smul] at hten
  exact hten.congr' (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ (fdSrvtStep_eq c hk.le t).symm)

/-- Unit-length multi-step corollary on $(0, 1]$. -/
theorem tendsto_fdSrvtStep_of_curveLength_eq_one {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) (hlen : curveLength c = 1) {k : ℝ} (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun h ↦ fdSrvtStep c k h t) (𝓝[>] 0) (𝓝 (Real.sqrt k • srvt c t)) := by
  simpa [hlen] using tendsto_fdSrvtStep hc hk ht

private lemma srvConvexForcing_mul_sqrt_eq {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (x : EuclideanSpace ℝ (Fin 2)) :
    max ⟪Real.sqrt (curveLength c₁) • srvt c₁ (x 0),
        Real.sqrt (curveLength c₂) • srvt c₂ (x 1)⟫_ℝ 0 =
      Real.sqrt (curveLength c₁ * curveLength c₂) * srvConvexForcing c₁ c₂ x := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← Real.sqrt_mul (curveLength_nonneg c₁), srvConvexForcing_apply,
    mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]

/-- Pointwise convergence of the backward finite-difference forcing term on $(0, 1]^2$. -/
theorem tendsto_fdForcing {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ hjbDomain) :
    Tendsto (fun h ↦ fdForcing c₁ c₂ h x) (𝓝[>] 0)
      (𝓝 (Real.sqrt (curveLength c₁ * curveLength c₂) * srvConvexForcing c₁ c₂ x)) := by
  rw [mem_hjbDomain_iff] at hx
  have ht := ((tendsto_fdSrvt hc₁ hx.1).inner (tendsto_fdSrvt hc₂ hx.2)).max
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
  rwa [srvConvexForcing_mul_sqrt_eq] at ht

/-- Unit-length corollary for `fdForcing` on $(0, 1]^2$. -/
theorem tendsto_fdForcing_of_curveLength_eq_one {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hlen₁ : curveLength c₁ = 1) (hlen₂ : curveLength c₂ = 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ hjbDomain) :
    Tendsto (fun h ↦ fdForcing c₁ c₂ h x) (𝓝[>] 0) (𝓝 (srvConvexForcing c₁ c₂ x)) := by
  simpa [hlen₁, hlen₂] using tendsto_fdForcing hc₁ hc₂ hx

/-- Pointwise convergence of the multi-step backward finite-difference forcing term on $(0, 1]^2$.
-/
theorem tendsto_fdForcingStep {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {k l : ℝ} (hk : 0 < k) (hl : 0 < l) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ hjbDomain) :
    Tendsto (fun h ↦ fdForcingStep c₁ c₂ k l h x) (𝓝[>] 0)
      (𝓝 (Real.sqrt (k * l) * Real.sqrt (curveLength c₁ * curveLength c₂) *
        srvConvexForcing c₁ c₂ x)) := by
  rw [mem_hjbDomain_iff] at hx
  have ht := ((tendsto_fdSrvtStep hc₁ hk hx.1).inner (tendsto_fdSrvtStep hc₂ hl hx.2)).max
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
  have hlim : max ⟪(Real.sqrt k * Real.sqrt (curveLength c₁)) • srvt c₁ (x 0),
        (Real.sqrt l * Real.sqrt (curveLength c₂)) • srvt c₂ (x 1)⟫_ℝ 0 =
      Real.sqrt (k * l) * Real.sqrt (curveLength c₁ * curveLength c₂) *
        srvConvexForcing c₁ c₂ x := by
    rw [real_inner_smul_left, real_inner_smul_right,
      show (Real.sqrt k * Real.sqrt (curveLength c₁)) *
          ((Real.sqrt l * Real.sqrt (curveLength c₂)) * ⟪srvt c₁ (x 0), srvt c₂ (x 1)⟫_ℝ) =
        (Real.sqrt (k * l) * Real.sqrt (curveLength c₁ * curveLength c₂)) *
          ⟪srvt c₁ (x 0), srvt c₂ (x 1)⟫_ℝ by
        rw [Real.sqrt_mul hk.le, Real.sqrt_mul (curveLength_pos hc₁).le]; ring,
      srvConvexForcing_apply,
      mul_max_of_nonneg _ _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_zero]
  rwa [hlim] at ht

/-- Unit-length multi-step corollary for `fdForcingStep` on $(0, 1]^2$. -/
theorem tendsto_fdForcingStep_of_curveLength_eq_one {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hlen₁ : curveLength c₁ = 1) (hlen₂ : curveLength c₂ = 1)
    {k l : ℝ} (hk : 0 < k) (hl : 0 < l) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ hjbDomain) :
    Tendsto (fun h ↦ fdForcingStep c₁ c₂ k l h x) (𝓝[>] 0)
      (𝓝 (Real.sqrt (k * l) * srvConvexForcing c₁ c₂ x)) := by
  simpa [hlen₁, hlen₂] using tendsto_fdForcingStep hc₁ hc₂ hk hl hx

/-- Uniform convergence of `fdForcing` on compact sub-rectangles
$[a, 1] \times [b, 1] \subseteq (0, 1]^2$. -/
theorem uniform_fdForcing {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ ε > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 ∈ Set.Icc a 1 → x 1 ∈ Set.Icc b 1 →
      |fdForcing c₁ c₂ h x -
        Real.sqrt (curveLength c₁ * curveLength c₂) * srvConvexForcing c₁ c₂ x| < ε := by
  intro ε hε
  let q₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Real.sqrt (curveLength c₁) • srvt c₁ t
  let q₂ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Real.sqrt (curveLength c₂) • srvt c₂ t
  have h01_comp : IsCompact unitInterval01 := unitInterval01_def ▸ isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := h01_comp.exists_bound_of_continuousOn
    ((continuousOn_srvt hc₁).const_smul (Real.sqrt (curveLength c₁)))
  obtain ⟨M₂, hM₂⟩ := h01_comp.exists_bound_of_continuousOn
    ((continuousOn_srvt hc₂).const_smul (Real.sqrt (curveLength c₂)))
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 zero_mem_u01)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 zero_mem_u01)
  let K := M₁ + M₂ + 1; have hK : 0 < K := by dsimp [K]; linarith
  let δ := min 1 (ε / (2 * K)); have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨h₁, hh₁, hfd₁⟩ := uniform_fdSrvt hc₁ ha δ hδ
  obtain ⟨h₂, hh₂, hfd₂⟩ := uniform_fdSrvt hc₂ hb δ hδ
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun h hh x hx0 hx1 ↦ ?_⟩
  have h1 : ‖fdSrvt c₁ h (x 0) - q₁ (x 0)‖ < δ :=
    hfd₁ h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_left _ _)⟩ (x 0) hx0
  have h2 : ‖fdSrvt c₂ h (x 1) - q₂ (x 1)‖ < δ :=
    hfd₂ h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_right _ _)⟩ (x 1) hx1
  have hm1 : ‖q₁ (x 0)‖ ≤ M₁ := hM₁ (x 0) (mem_unitInterval01_iff.mpr ⟨ha.le.trans hx0.1, hx0.2⟩)
  have hm2 : ‖q₂ (x 1)‖ ≤ M₂ := hM₂ (x 1) (mem_unitInterval01_iff.mpr ⟨hb.le.trans hx1.1, hx1.2⟩)
  have hfd_bd : ‖fdSrvt c₁ h (x 0)‖ ≤ M₁ + 1 := by
    have := norm_le_norm_sub_add (fdSrvt c₁ h (x 0)) (q₁ (x 0))
    linarith [hm1, h1.le.trans (min_le_left _ _)]
  have hin : |⟪fdSrvt c₁ h (x 0), fdSrvt c₂ h (x 1)⟫_ℝ - ⟪q₁ (x 0), q₂ (x 1)⟫_ℝ| ≤
      ‖fdSrvt c₁ h (x 0) - q₁ (x 0)‖ * ‖q₂ (x 1)‖ +
        ‖fdSrvt c₁ h (x 0)‖ * ‖fdSrvt c₂ h (x 1) - q₂ (x 1)‖ := by
    rw [show ⟪fdSrvt c₁ h (x 0), fdSrvt c₂ h (x 1)⟫_ℝ - ⟪q₁ (x 0), q₂ (x 1)⟫_ℝ =
        ⟪fdSrvt c₁ h (x 0) - q₁ (x 0), q₂ (x 1)⟫_ℝ +
          ⟪fdSrvt c₁ h (x 0), fdSrvt c₂ h (x 1) - q₂ (x 1)⟫_ℝ by
      rw [inner_sub_left, inner_sub_right]; ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _))
  have hmax : |fdForcing c₁ c₂ h x -
      Real.sqrt (curveLength c₁ * curveLength c₂) * srvConvexForcing c₁ c₂ x| ≤
      |⟪fdSrvt c₁ h (x 0), fdSrvt c₂ h (x 1)⟫_ℝ - ⟪q₁ (x 0), q₂ (x 1)⟫_ℝ| := by
    dsimp only [q₁, q₂]; rw [fdForcing_apply, ← srvConvexForcing_mul_sqrt_eq]
    exact (abs_max_sub_max_le_max _ (0 : ℝ) _ 0).trans (by simp)
  calc |fdForcing c₁ c₂ h x -
        Real.sqrt (curveLength c₁ * curveLength c₂) * srvConvexForcing c₁ c₂ x|
      ≤ |⟪fdSrvt c₁ h (x 0), fdSrvt c₂ h (x 1)⟫_ℝ - ⟪q₁ (x 0), q₂ (x 1)⟫_ℝ| := hmax
    _ ≤ ‖fdSrvt c₁ h (x 0) - q₁ (x 0)‖ * ‖q₂ (x 1)‖ +
        ‖fdSrvt c₁ h (x 0)‖ * ‖fdSrvt c₂ h (x 1) - q₂ (x 1)‖ := hin
    _ ≤ δ * M₂ + (M₁ + 1) * δ := add_le_add (mul_le_mul h1.le hm2 (norm_nonneg _) hδ.le)
        (mul_le_mul hfd_bd h2.le (norm_nonneg _) (by positivity))
    _ = δ * K := by dsimp [K]; ring
    _ ≤ (ε / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
    _ = ε / 2 := by field_simp [hK.ne']
    _ < ε := half_lt_self hε

end Papers.arxiv_2103_16537
