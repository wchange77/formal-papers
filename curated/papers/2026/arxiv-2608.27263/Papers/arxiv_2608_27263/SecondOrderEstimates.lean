module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chiara Cicolani, Elisa Continelli, and Cristina Pignotti, "Asymptotic consensus and flocking under
decaying persistent excitation on rooted digraphs", arXiv:2608.27263 (v1),
https://arxiv.org/abs/2608.27263. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2608_27263.PathContraction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Delayed Cucker–Smale Model and Velocity Contraction Estimates (`arXiv:2608.27263v1`)

Second-order Cucker–Smale delayed alignment dynamics, radial influence regularity and integral
divergence relations, preliminary velocity and position bounds, `ϕ(t)`, and rooted-path velocity
contraction estimates from C. Cicolani, E. Continelli, and C. Pignotti (`arXiv:2608.27263v1`,
Section 4, lines 540–771).

## Main declarations

- `DelayedAlignment.radialInfluence`, `DelayedAlignment.radialSupNorm`,
  `DelayedAlignment.exists_le_inv_radialSupNorm_isPersistentlyExcited`,
  `DelayedAlignment.minInfluencePrefix`, `DelayedAlignment.continuousOn_minInfluencePrefix`,
  `DelayedAlignment.eta_mul_ecc_lt_one_and_beta_lt`,
  `DelayedAlignment.tendsto_integral_minInfluencePrefix_pow_atTop`,
  `DelayedAlignment.tendsto_integral_minInfluencePrefix_pow_iff_of_antitoneOn_ecc_one`
- `DelayedAlignment.secondOrderCommRate`, `DelayedAlignment.IsSecondOrderAlignmentSol`,
  `DelayedAlignment.ExhibitsAsymptoticFlocking`
- `DelayedAlignment.maxPosDiam`, `DelayedAlignment.maxPosDiam_sub_le_integral_velDiam`,
  `DelayedAlignment.maxPosDiam_le_initDiamBound_add_mul`, `DelayedAlignment.secondOrderArgBound`,
  `DelayedAlignment.secondOrderAuxPhi`, `DelayedAlignment.continuousOn_secondOrderAuxPhi`,
  `DelayedAlignment.secondOrder_inner_mem_Icc_epochScalar`,
  `DelayedAlignment.secondOrder_vel_norm_le_initNormBound`,
  `DelayedAlignment.secondOrder_norm_pos_sub_delayed_le`,
  `DelayedAlignment.secondOrderAuxPhi_mul_le_secondOrderCommRate_of_nonneg`
- `DelayedAlignment.secondOrderContractionFactor`,
  `DelayedAlignment.secondOrderContractionFactor_zero_beta`,
  `DelayedAlignment.secondOrderContractionFactor_mem_Ioo`,
  `DelayedAlignment.secondOrder_inner_mem_Icc_epochInterval`,
  `DelayedAlignment.secondOrder_epochGenDiam_succ_le_one_sub_mul`,
  `DelayedAlignment.secondOrder_epochGenDiam_succ_le_baseContractionConst`

## Source correspondence

Coverage of `GeneralizedPEC_27_August_26.tex` (Section 4
`\label{secdelay}`, lines 540–771, plus estimates used on lines 779, 835, and 841–878):
- Cucker–Smale system and flocking (`\label{psi}`, lines 262–268, 542–580):
  `DelayedAlignment.radialInfluence`, `DelayedAlignment.radialSupNorm`,
  `DelayedAlignment.secondOrderCommRate`, `DelayedAlignment.IsSecondOrderAlignmentSol`,
  `DelayedAlignment.ExhibitsAsymptoticFlocking`.
- Integral divergence and rescaling (`\label{infint}`, lines 584–606):
  `DelayedAlignment.minInfluencePrefix`,
  `DelayedAlignment.eta_mul_ecc_lt_one_and_beta_lt`,
  `DelayedAlignment.tendsto_integral_minInfluencePrefix_pow_atTop`,
  `DelayedAlignment.exists_le_inv_radialSupNorm_isPersistentlyExcited`.
- Preliminary estimates and `ϕ(t)` (`\label{quantcs}`,
  lines 609–705): `DelayedAlignment.secondOrder_inner_mem_Icc_epochScalar`,
  `DelayedAlignment.secondOrder_vel_norm_le_initNormBound`,
  `DelayedAlignment.secondOrder_norm_pos_sub_delayed_le`, `DelayedAlignment.maxPosDiam`,
  `DelayedAlignment.secondOrderArgBound`, `DelayedAlignment.secondOrderAuxPhi`.
- Velocity contraction (`\label{lemma3'cs}`, lines 707–771):
  `DelayedAlignment.secondOrderContractionFactor`,
  `DelayedAlignment.secondOrder_inner_mem_Icc_epochInterval`,
  `DelayedAlignment.secondOrder_epochGenDiam_succ_le_one_sub_mul`.

## Formalization Notes

None.
-/

public section
open Filter Finset Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2608_27263

namespace DelayedAlignment
open _root_.Digraph

/-! ### 1. Radial influence, supremum norm on `[0, +∞)`, rescaling, and prefix minimum -/

section Helpers
private lemma sInf_image_le_of_isCompact_aux {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) {x : ℝ} (hx : x ∈ K) : sInf (f '' K) ≤ f x :=
  csInf_le (hK.image_of_continuousOn hf).bddBelow (mem_image_of_mem f hx)
private lemma le_sSup_image_of_isCompact_aux {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) {x : ℝ} (hx : x ∈ K) : f x ≤ sSup (f '' K) :=
  le_csSup (hK.image_of_continuousOn hf).bddAbove (mem_image_of_mem f hx)
private lemma exists_mem_eq_sInf_image_of_isCompact_aux {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {f : ℝ → ℝ} (hf : ContinuousOn f K) : ∃ x ∈ K, f x = sInf (f '' K) := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf
  exact ⟨x, hx, le_antisymm (le_csInf (hne.image f) (forall_mem_image.mpr hmin))
    (sInf_image_le_of_isCompact_aux hK hf hx)⟩
private lemma exists_mem_eq_sSup_image_of_isCompact_aux {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {f : ℝ → ℝ} (hf : ContinuousOn f K) : ∃ x ∈ K, f x = sSup (f '' K) := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hf
  exact ⟨x, hx, le_antisymm (le_sSup_image_of_isCompact_aux hK hf hx)
    (csSup_le (hne.image f) (forall_mem_image.mpr hmax))⟩
private lemma sInf_Icc_dist_lt_of_le {a u w B δ ε : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ici a))
    (hau : a ≤ u) (huw : u ≤ w) (hwB : w ≤ B)
    (hδ : ∀ x ∈ Icc a B, ∀ y ∈ Icc a B, dist x y < δ → dist (f x) (f y) < ε)
    (hε : 0 < ε) (huw_lt : w - u < δ) : dist (sInf (f '' Icc a u)) (sInf (f '' Icc a w)) < ε := by
  have hfu : ContinuousOn f (Icc a u) := hf.mono fun _ hs ↦ hs.1
  have hfw : ContinuousOn f (Icc a w) := hf.mono fun _ hs ↦ hs.1
  obtain ⟨ru, hru, hru_eq⟩ := exists_mem_eq_sInf_image_of_isCompact_aux isCompact_Icc
    (Set.nonempty_Icc.mpr hau) hfu
  have hanti : sInf (f '' Icc a w) ≤ sInf (f '' Icc a u) :=
    hru_eq ▸ sInf_image_le_of_isCompact_aux isCompact_Icc hfw ⟨hru.1, hru.2.trans huw⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hanti)]
  obtain ⟨rw, hrw, hrw_eq⟩ := exists_mem_eq_sInf_image_of_isCompact_aux isCompact_Icc
    (Set.nonempty_Icc.mpr (hau.trans huw)) hfw
  rcases le_or_gt rw u with hrw_le | hrw_gt
  · linarith [sInf_image_le_of_isCompact_aux isCompact_Icc hfu ⟨hrw.1, hrw_le⟩]
  · have hle_fu := sInf_image_le_of_isCompact_aux isCompact_Icc hfu ⟨hau, le_rfl⟩
    have hf_close := hδ u ⟨hau, huw.trans hwB⟩ rw ⟨hrw.1, hrw.2.trans hwB⟩
      (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrw_gt)]; linarith [hrw.2])
    rw [Real.dist_eq] at hf_close; linarith [(abs_lt.mp hf_close).2]
private lemma continuousOn_Ici_sInf_Icc {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici a)) :
    ContinuousOn (fun t ↦ sInf (f '' Set.Icc a t)) (Set.Ici a) := by
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hf.mono fun _ hs ↦ hs.1 :
      ContinuousOn f (Set.Icc a (t₀ + 1)))) ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun t ht hdist ↦ ?_⟩
  have hlt_δ₁ : |t - t₀| < δ₁ := by simpa [Real.dist_eq] using hdist.trans_le (min_le_left _ _)
  have ht_B : t ≤ t₀ + 1 := by
    have h1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  rcases le_total t t₀ with hle | hle
  · exact sInf_Icc_dist_lt_of_le hf ht hle (by linarith) hδ₁ hε (by linarith [(abs_lt.mp hlt_δ₁).1])
  · rw [dist_comm]
    exact sInf_Icc_dist_lt_of_le hf ht₀ hle ht_B hδ₁ hε (by linarith [(abs_lt.mp hlt_δ₁).2])
private lemma intervalIntegrable_of_continuousOn_Ici {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {c a b : ℝ} (hf : ContinuousOn f (Set.Ici c)) (ha : c ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
  exact hf.mono fun _ hs ↦ ha.trans hs.1
private lemma card_sub_one_pos_sec {V : Type*} [Fintype V] [Nontrivial V] :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
  have hcard : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  linarith
end Helpers

section RadialInfluenceAndPrefix
/-- Radial two-point influence function `ψ(x, y) = ψ_tilde ‖x - y‖`. -/
noncomputable def radialInfluence {d : ℕ} (ψ_tilde : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ψ_tilde ‖x - y‖
lemma radialInfluence_def {d : ℕ} (ψ_tilde : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    radialInfluence ψ_tilde x y = ψ_tilde ‖x - y‖ := by rfl
@[simp, grind =] theorem radialInfluence_apply {d : ℕ} (ψ_tilde : ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : radialInfluence ψ_tilde x y = ψ_tilde ‖x - y‖ := by rfl
/-- Joint continuity of `radialInfluence ψ_tilde` when `ψ_tilde` is continuous on `[0, +∞)`. -/
theorem continuous_uncurry_radialInfluence {d : ℕ} {ψ_tilde : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0)) :
    Continuous (Function.uncurry (radialInfluence (d := d) ψ_tilde)) := by
  have hfun : Function.uncurry (radialInfluence (d := d) ψ_tilde) =
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ψ_tilde ‖p.1 - p.2‖ := by
    funext p; exact radialInfluence_def ψ_tilde p.1 p.2
  rw [hfun]
  exact hψ_cont.comp_continuous (continuous_fst.sub continuous_snd).norm fun _ ↦ norm_nonneg _
/-- Uniform supremum norm `K = sup_{r ≥ 0} |ψ_tilde r|` of `ψ_tilde` on `[0, +∞)`. -/
noncomputable def radialSupNorm (ψ_tilde : ℝ → ℝ) : ℝ := sSup ((fun r : ℝ ↦ |ψ_tilde r|) '' Ici 0)
lemma radialSupNorm_def (ψ_tilde : ℝ → ℝ) :
    radialSupNorm ψ_tilde = sSup ((fun r : ℝ ↦ |ψ_tilde r|) '' Set.Ici 0) := by rfl
/-- Pointwise absolute bound `|ψ_tilde r| ≤ radialSupNorm ψ_tilde` for `r ≥ 0`. -/
theorem abs_le_radialSupNorm {ψ_tilde : ℝ → ℝ} (hψ_bdd : ∃ M, ∀ r ≥ 0, |ψ_tilde r| ≤ M) {r : ℝ}
    (hr : 0 ≤ r) : |ψ_tilde r| ≤ radialSupNorm ψ_tilde := by
  obtain ⟨M, hM⟩ := hψ_bdd; rw [radialSupNorm_def]
  exact le_csSup ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s hs⟩ ⟨r, hr, rfl⟩
/-- Pointwise upper bound `ψ_tilde r ≤ radialSupNorm ψ_tilde` for `r ≥ 0`. -/
theorem le_radialSupNorm {ψ_tilde : ℝ → ℝ} (hψ_bdd : ∃ M, ∀ r ≥ 0, |ψ_tilde r| ≤ M) {r : ℝ}
    (hr : 0 ≤ r) : ψ_tilde r ≤ radialSupNorm ψ_tilde :=
  (le_abs_self (ψ_tilde r)).trans (abs_le_radialSupNorm hψ_bdd hr)
/-- Upper bound `radialInfluence ψ_tilde x y ≤ radialSupNorm ψ_tilde` on `ℝ^d × ℝ^d`. -/
theorem radialInfluence_le_radialSupNorm {d : ℕ} {ψ_tilde : ℝ → ℝ}
    (hψ_bdd : ∃ M, ∀ r ≥ 0, |ψ_tilde r| ≤ M) (x y : EuclideanSpace ℝ (Fin d)) :
    radialInfluence ψ_tilde x y ≤ radialSupNorm ψ_tilde := by
  rw [radialInfluence_apply]; exact le_radialSupNorm hψ_bdd (norm_nonneg (x - y))
/-- Nonnegativity of `radialSupNorm ψ_tilde`. -/
theorem radialSupNorm_nonneg (ψ_tilde : ℝ → ℝ) : 0 ≤ radialSupNorm ψ_tilde := by
  rw [radialSupNorm_def]; exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
/-- Positivity of `radialSupNorm ψ_tilde` when `ψ_tilde` is positive and bounded on `[0, +∞)`. -/
theorem radialSupNorm_pos {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ r ≥ 0, 0 < ψ_tilde r)
    (hψ_bdd : ∃ M, ∀ r ≥ 0, |ψ_tilde r| ≤ M) : 0 < radialSupNorm ψ_tilde :=
  (hψ_pos 0 le_rfl).trans_le (le_radialSupNorm hψ_bdd le_rfl)
/-- Rescaling the persistent-excitation bound below `1 / radialSupNorm ψ_tilde`. -/
theorem exists_le_inv_radialSupNorm_isPersistentlyExcited {V : Type*} {G : Digraph V}
    {α : V → V → ℝ → ℝ} {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {ψ_tilde : ℝ → ℝ} (hK : 0 < radialSupNorm ψ_tilde) :
    ∃ α_tilde' > 0, α_tilde' ≤ 1 / radialSupNorm ψ_tilde ∧
      IsPersistentlyExcited G α β T α_tilde' :=
  ⟨min α_tilde (1 / radialSupNorm ψ_tilde), lt_min hPE.alpha_tilde_pos (one_div_pos.mpr hK),
    min_le_right _ _,
    hPE.mono_alpha_tilde (lt_min hPE.alpha_tilde_pos (one_div_pos.mpr hK)) (min_le_left _ _)⟩
/-- Running minimum `min_{r ∈ [0, t]} ψ_tilde r` of `ψ_tilde` on `[0, t]`. -/
noncomputable def minInfluencePrefix (ψ_tilde : ℝ → ℝ) (t : ℝ) : ℝ := sInf (ψ_tilde '' Icc 0 t)
lemma minInfluencePrefix_def (ψ_tilde : ℝ → ℝ) (t : ℝ) :
    minInfluencePrefix ψ_tilde t = sInf (ψ_tilde '' Set.Icc 0 t) := by rfl
@[simp, grind =] theorem minInfluencePrefix_zero (ψ_tilde : ℝ → ℝ) :
    minInfluencePrefix ψ_tilde 0 = ψ_tilde 0 := by
  rw [minInfluencePrefix_def, Set.Icc_self, Set.image_singleton, csInf_singleton]

section PrefixContinuous
variable {ψ_tilde : ℝ → ℝ} (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
include hψ_cont
/-- On `[0, t]`, `minInfluencePrefix ψ_tilde t ≤ ψ_tilde r`. -/
theorem minInfluencePrefix_le_apply {t r : ℝ} (hr : r ∈ Set.Icc 0 t) :
    minInfluencePrefix ψ_tilde t ≤ ψ_tilde r :=
  sInf_image_le_of_isCompact_aux isCompact_Icc (hψ_cont.mono fun _ hs ↦ hs.1) hr
/-- Attainment of `minInfluencePrefix ψ_tilde t` on `[0, t]` for `0 ≤ t`. -/
theorem exists_eq_minInfluencePrefix {t : ℝ} (ht : 0 ≤ t) :
    ∃ r ∈ Set.Icc 0 t, ψ_tilde r = minInfluencePrefix ψ_tilde t :=
  exists_mem_eq_sInf_image_of_isCompact_aux isCompact_Icc (Set.nonempty_Icc.mpr ht)
    (hψ_cont.mono fun _ hs ↦ hs.1)
/-- Greatest-lower-bound characterization of `minInfluencePrefix ψ_tilde t` for `0 ≤ t`. -/
theorem le_minInfluencePrefix_iff {t C : ℝ} (ht : 0 ≤ t) :
    C ≤ minInfluencePrefix ψ_tilde t ↔ ∀ r ∈ Set.Icc 0 t, C ≤ ψ_tilde r := by
  refine ⟨fun h r hr ↦ h.trans (minInfluencePrefix_le_apply hψ_cont hr), fun h ↦ ?_⟩
  obtain ⟨r, hr, heq⟩ := exists_eq_minInfluencePrefix hψ_cont ht; exact heq ▸ h r hr
/-- Antitonicity of `minInfluencePrefix ψ_tilde` on `[0, +∞)`. -/
theorem antitoneOn_minInfluencePrefix : AntitoneOn (minInfluencePrefix ψ_tilde) (Set.Ici 0) :=
  fun _ ht₁ _ _ hle ↦ (le_minInfluencePrefix_iff hψ_cont ht₁).mpr
    fun _ hr ↦ minInfluencePrefix_le_apply hψ_cont ⟨hr.1, hr.2.trans hle⟩
/-- Continuity of `minInfluencePrefix ψ_tilde` on `[0, +∞)`. -/
theorem continuousOn_minInfluencePrefix : ContinuousOn (minInfluencePrefix ψ_tilde) (Set.Ici 0) :=
  continuousOn_Ici_sInf_Icc hψ_cont
/-- Power-law lower bound `1 / (1 + t) ^ η ≤ minInfluencePrefix ψ_tilde t` (`0 ≤ η`, `t ≥ 0`). -/
theorem one_div_one_add_rpow_le_minInfluencePrefix {η : ℝ} (hη : 0 ≤ η)
    (hψ_low : ∀ r ≥ 0, 1 / (1 + r) ^ η ≤ ψ_tilde r) {t : ℝ} (ht : 0 ≤ t) :
    1 / (1 + t) ^ η ≤ minInfluencePrefix ψ_tilde t :=
  (le_minInfluencePrefix_iff hψ_cont ht).mpr fun r hr ↦
    (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith [hr.1]) η)
      (Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) hη)).trans (hψ_low r hr.1)
/-- Divergence of `∫ r in 0..t, (minInfluencePrefix ψ_tilde r) ^ γ` under power-law lower bound. -/
theorem tendsto_integral_minInfluencePrefix_pow_atTop {η : ℝ} (hη : 0 ≤ η) (γ : ℕ)
    (hηγ : η * (γ : ℝ) ≤ 1) (hψ_low : ∀ r ≥ 0, 1 / (1 + r) ^ η ≤ ψ_tilde r) :
    Tendsto (fun t : ℝ ↦ ∫ r in 0..t, (minInfluencePrefix ψ_tilde r) ^ γ) atTop atTop := by
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + t)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlog; filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hint_inv : IntervalIntegrable (fun r : ℝ ↦ (1 : ℝ) / (1 + r)) volume 0 t :=
    intervalIntegrable_of_continuousOn_Ici (continuousOn_const.div
      (continuousOn_const.add continuousOn_id) fun _ hr ↦ by rw [Set.mem_Ici] at hr; linarith)
      le_rfl ht
  have hlog_eq : Real.log (1 + t) = ∫ r in 0..t, (1 : ℝ) / (1 + r) := by
    have hderiv : ∀ r ∈ Set.uIcc 0 t,
        HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 : ℝ) / (1 + r)) r := fun r hr ↦ by
      rw [Set.uIcc_of_le ht] at hr
      simpa only [one_div] using ((hasDerivAt_id' r).const_add 1).log (by linarith [hr.1])
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv).symm
  rw [hlog_eq]; refine intervalIntegral.integral_mono_on ht hint_inv
    (intervalIntegrable_of_continuousOn_Ici ((continuousOn_minInfluencePrefix hψ_cont).pow γ)
      le_rfl ht) fun r hr ↦ ?_
  have hmin_ge := one_div_one_add_rpow_le_minInfluencePrefix hψ_cont hη hψ_low hr.1
  have hr_pos : 0 < 1 + r := by linarith [hr.1]
  have hrpow_le : (1 + r) ^ (η * (γ : ℝ)) ≤ 1 + r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith [hr.1]) hηγ
  have hpow_eq : ((1 + r) ^ η) ^ γ = (1 + r) ^ (η * (γ : ℝ)) := by
    rw [← Real.rpow_natCast ((1 + r) ^ η) γ, ← Real.rpow_mul hr_pos.le η (γ : ℝ)]
  exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hr_pos _) hrpow_le).trans
    ((by rw [← hpow_eq, one_div_pow] : 1 / (1 + r) ^ (η * (γ : ℝ)) = (1 / (1 + r) ^ η) ^ γ).trans_le
      (pow_le_pow_left₀ (one_div_nonneg.mpr (Real.rpow_nonneg hr_pos.le η)) hmin_ge γ))
end PrefixContinuous

/-- Positivity of `minInfluencePrefix ψ_tilde t` for `0 ≤ t` when `ψ_tilde > 0` on `[0, +∞)`. -/
theorem minInfluencePrefix_pos {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ r ≥ 0, 0 < ψ_tilde r)
    (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    0 < minInfluencePrefix ψ_tilde t := by
  obtain ⟨r, hr, heq⟩ := exists_eq_minInfluencePrefix hψ_cont ht; exact heq ▸ hψ_pos r hr.1
/-- Upper bound `minInfluencePrefix ψ_tilde t ≤ radialSupNorm ψ_tilde` for `0 ≤ t`. -/
theorem minInfluencePrefix_le_radialSupNorm {ψ_tilde : ℝ → ℝ}
    (hψ_bdd : ∃ M, ∀ r ≥ 0, |ψ_tilde r| ≤ M) (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : minInfluencePrefix ψ_tilde t ≤ radialSupNorm ψ_tilde :=
  (minInfluencePrefix_le_apply hψ_cont ⟨le_rfl, ht⟩).trans (le_radialSupNorm hψ_bdd le_rfl)
/-- For antitone `ψ_tilde` on `[0, +∞)`, `minInfluencePrefix ψ_tilde t = ψ_tilde t` (`t ≥ 0`). -/
theorem minInfluencePrefix_eq_self_of_antitoneOn {ψ_tilde : ℝ → ℝ}
    (hψ_anti : AntitoneOn ψ_tilde (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    minInfluencePrefix ψ_tilde t = ψ_tilde t := by
  rw [minInfluencePrefix_def]; exact IsLeast.csInf_eq
    ⟨⟨t, ⟨ht, le_rfl⟩, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact hψ_anti hr.1 ht hr.2⟩
/-- Exponent consequences `η * G.ecc r < 1` and `β < 1 / G.ecc r` from `(η + β) * G.ecc r < 1`. -/
theorem eta_mul_ecc_lt_one_and_beta_lt {V : Type*} [Finite V] [Nontrivial V] {G : Digraph V}
    {r : V} (hroot : Digraph.IsRootedAt G r) {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 < η)
    (hsum : (η + β) * (G.ecc r : ℝ) < 1) : η * (G.ecc r : ℝ) < 1 ∧ β < 1 / (G.ecc r : ℝ) := by
  have hecc_pos : (0 : ℝ) < G.ecc r :=
    zero_lt_one.trans_le (by exact_mod_cast (Digraph.IsRootedAt.one_le_ecc hroot))
  exact ⟨by linarith [mul_nonneg hβ hecc_pos.le],
    (lt_div_iff₀ hecc_pos).mpr (by linarith [mul_pos hη hecc_pos])⟩
/-- Prefix-minimum integral reduces to `∫ u in 0..t, ψ_tilde u` when `G.ecc r = 1` and antitone. -/
theorem integral_minInfluencePrefix_pow_eq_of_antitoneOn_ecc_one {V : Type*} {G : Digraph V}
    {r : V} (hecc : G.ecc r = 1) {ψ_tilde : ℝ → ℝ} (hψ_anti : AntitoneOn ψ_tilde (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in 0..t, (minInfluencePrefix ψ_tilde u) ^ G.ecc r) = ∫ u in 0..t, ψ_tilde u := by
  refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [Set.uIcc_of_le ht] at hu
  rw [hecc, pow_one, minInfluencePrefix_eq_self_of_antitoneOn hψ_anti hu.1]
/-- Prefix-minimum and classical integral divergence agree for antitone `ψ_tilde` (`ecc = 1`). -/
theorem tendsto_integral_minInfluencePrefix_pow_iff_of_antitoneOn_ecc_one {V : Type*}
    {G : Digraph V} {r : V} (hecc : G.ecc r = 1) {ψ_tilde : ℝ → ℝ}
    (hψ_anti : AntitoneOn ψ_tilde (Set.Ici 0)) :
    Tendsto (fun t : ℝ ↦ ∫ u in 0..t, (minInfluencePrefix ψ_tilde u) ^ G.ecc r) atTop atTop ↔
      Tendsto (fun t : ℝ ↦ ∫ u in 0..t, ψ_tilde u) atTop atTop := by
  refine tendsto_congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact integral_minInfluencePrefix_pow_eq_of_antitoneOn_ecc_one hecc hψ_anti ht
end RadialInfluenceAndPrefix

/-! ### 2. Second-order Cucker–Smale system and unconditional asymptotic flocking -/

section SecondOrderModel
section CommRateAndSolDefs
variable {V : Type*} [Fintype V] {d : ℕ}
/-- Pairwise Cucker–Smale communication rate `(1 / (|V| - 1)) * α i j t * ψ_tilde ‖x_i - x_j^τ‖`. -/
noncomputable def secondOrderCommRate (α : V → V → ℝ → ℝ) (ψ_tilde : ℝ → ℝ)
    (τ_d : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) : ℝ :=
  1 / ((Fintype.card V : ℝ) - 1) * α i j t * ψ_tilde ‖x i t - x j (t - τ_d i j t)‖
lemma secondOrderCommRate_def (α : V → V → ℝ → ℝ) (ψ_tilde : ℝ → ℝ) (τ_d : V → V → ℝ → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) :
    secondOrderCommRate α ψ_tilde τ_d x i j t =
      1 / ((Fintype.card V : ℝ) - 1) * α i j t * ψ_tilde ‖x i t - x j (t - τ_d i j t)‖ := by rfl
/-- Local integrability of `secondOrderCommRate` on `Set.Icc 0 T₁`. -/
theorem integrableOn_secondOrderCommRate {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ_tilde : ℝ → ℝ} (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
    (i j : V) (T₁ : ℝ) :
    MeasureTheory.IntegrableOn (secondOrderCommRate α ψ_tilde τ_d x i j) (Set.Icc 0 T₁) := by
  have hα_int : IntegrableOn (α i j) (Set.Icc 0 T₁) := hα_bdd.integrableOn_Icc i j le_rfl
  have hxi_c : ContinuousOn (x i) (Set.Icc 0 T₁) :=
    (hx_cont i).mono fun _ ht ↦ by rw [Set.mem_Ici]; linarith [ht.1, hτ.delay_nonneg]
  have hxj_c : ContinuousOn (fun t ↦ x j (t - τ_d i j t)) (Set.Icc 0 T₁) :=
    (hx_cont j).comp (continuousOn_id.sub ((hτ.continuousOn i j).mono fun _ ht ↦ ht.1))
      fun _ ht ↦ hτ.sub_ge_neg_delay i j ht.1
  have hψ_c : ContinuousOn (fun t ↦ ψ_tilde ‖x i t - x j (t - τ_d i j t)‖) (Set.Icc 0 T₁) :=
    hψ_cont.comp (hxi_c.sub hxj_c).norm fun _ _ ↦ norm_nonneg _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_c
  let C : ℝ := |1 / ((Fintype.card V : ℝ) - 1)| * max M 0
  refine (hα_int.norm.mul_const C).mono'
    (((hα_int.aestronglyMeasurable.const_mul (1 / ((Fintype.card V : ℝ) - 1))).mul
      (hψ_c.aestronglyMeasurable measurableSet_Icc)).congr
      (Eventually.of_forall fun t ↦ (secondOrderCommRate_def α ψ_tilde τ_d x i j t).symm)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [secondOrderCommRate_def, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
  have hψ_le : |ψ_tilde ‖x i t - x j (t - τ_d i j t)‖| ≤ max M 0 := by
    simpa only [Real.norm_eq_abs] using (hM t ht).trans (le_max_left M 0)
  exact (mul_le_mul_of_nonneg_left hψ_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
    (by dsimp [C]; ring)
/-- Carathéodory solution predicate for the second-order Cucker–Smale delayed alignment system. -/
def IsSecondOrderAlignmentSol (G : Digraph V) (α : V → V → ℝ → ℝ) (ψ_tilde : ℝ → ℝ) (τ : ℝ)
    (τ_d : V → V → ℝ → ℝ) (x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧ (∀ i, Set.EqOn (x i) (x₀ i) (Set.Icc (-τ) 0)) ∧
    (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧ IsLinearDelayedAlignmentSol
      (fun i j t ↦
        Digraph.adjIndicator G i j * secondOrderCommRate α ψ_tilde τ_d x i j t) τ τ_d v₀ v
lemma isSecondOrderAlignmentSol_def (G : Digraph V) (α : V → V → ℝ → ℝ) (ψ_tilde : ℝ → ℝ) (τ : ℝ)
    (τ_d : V → V → ℝ → ℝ) (x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v =
      ((∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧ (∀ i, Set.EqOn (x i) (x₀ i) (Set.Icc (-τ) 0)) ∧
        (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧ IsLinearDelayedAlignmentSol
          (fun i j t ↦ Digraph.adjIndicator G i j * secondOrderCommRate α ψ_tilde τ_d x i j t)
          τ τ_d v₀ v) := by rfl
@[simp, grind =] theorem isSecondOrderAlignmentSol_iff (G : Digraph V) (α : V → V → ℝ → ℝ)
    (ψ_tilde : ℝ → ℝ) (τ : ℝ) (τ_d : V → V → ℝ → ℝ)
    (x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v ↔
      (∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧ (∀ i, Set.EqOn (x i) (x₀ i) (Set.Icc (-τ) 0)) ∧
        (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧ (∀ i, ContinuousOn (v i) (Set.Ici (-τ))) ∧
        (∀ i, Set.EqOn (v i) (v₀ i) (Set.Icc (-τ) 0)) ∧
        (∀ i, ∀ T ≥ 0, AbsolutelyContinuousOnInterval (v i) 0 T) ∧
        ∀ i, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), HasDerivAt (v i)
          (linearDelayedRHS
            (fun i' j' s ↦
              Digraph.adjIndicator G i' j' * secondOrderCommRate α ψ_tilde τ_d x i' j' s)
            τ_d v i t) t := by
  rw [isSecondOrderAlignmentSol_def, isLinearDelayedAlignmentSol_iff]
end CommRateAndSolDefs

/-- Almost-everywhere bounds `0 ≤ secondOrderCommRate ≤ radialSupNorm ψ_tilde / (|V| - 1)`. -/
theorem ae_secondOrderCommRate_bounds {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {ψ_tilde : ℝ → ℝ} (hψ_nonneg : ∀ r ≥ 0, 0 ≤ ψ_tilde r) (hψ_bdd : ∃ M, ∀ r ≥ 0, |ψ_tilde r| ≤ M)
    (τ_d : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ secondOrderCommRate α ψ_tilde τ_d x i j t ∧
        secondOrderCommRate α ψ_tilde τ_d x i j t ≤
          radialSupNorm ψ_tilde / ((Fintype.card V : ℝ) - 1) := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := card_sub_one_pos_sec
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioi_subset_Ici_self
    (hα_bdd.ae_mem_Icc_Ici i j)] with t ht
  rw [secondOrderCommRate_def]
  have hψ_nn := hψ_nonneg _ (norm_nonneg (x i t - x j (t - τ_d i j t)))
  have hprod := mul_le_mul ht.2
    (le_radialSupNorm hψ_bdd (norm_nonneg (x i t - x j (t - τ_d i j t)))) hψ_nn zero_le_one
  exact ⟨mul_nonneg (mul_nonneg (one_div_nonneg.mpr hN_pos.le) ht.1) hψ_nn,
    (by ring : 1 / ((Fintype.card V : ℝ) - 1) * α i j t * ψ_tilde ‖x i t - x j (t - τ_d i j t)‖ =
      1 / ((Fintype.card V : ℝ) - 1) * (α i j t * ψ_tilde ‖x i t - x j (t - τ_d i j t)‖)).trans_le
      ((mul_le_mul_of_nonneg_left hprod (one_div_nonneg.mpr hN_pos.le)).trans_eq (by ring))⟩

section SolAccessors
variable {V : Type*} [Fintype V] {d : ℕ} {G : Digraph V} {α : V → V → ℝ → ℝ}
  {ψ_tilde : ℝ → ℝ} {τ : ℝ} {τ_d : V → V → ℝ → ℝ} {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
  (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v)
include hsol
/-- Continuity of position trajectory `x i` on `[-τ, +∞)`. -/
theorem IsSecondOrderAlignmentSol.continuousOn_pos (i : V) : ContinuousOn (x i) (Ici (-τ)) :=
  hsol.1 i
/-- Initial-history agreement of `x i` with `x₀ i` on `[-τ, 0]`. -/
theorem IsSecondOrderAlignmentSol.eqOn_init_pos (i : V) : EqOn (x i) (x₀ i) (Icc (-τ) 0) :=
  hsol.2.1 i
/-- Classical derivative `x_i'(t) = v_i(t)` for every `t > 0`. -/
theorem IsSecondOrderAlignmentSol.hasDerivAt_pos (i : V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (x i) (v i t) t := hsol.2.2.1 i t ht
/-- Linear delayed alignment solution satisfied by the velocity family `v`. -/
theorem IsSecondOrderAlignmentSol.velocitySol : IsLinearDelayedAlignmentSol
    (fun i j t ↦
      Digraph.adjIndicator G i j * secondOrderCommRate α ψ_tilde τ_d x i j t) τ τ_d v₀ v :=
  hsol.2.2.2
/-- Continuity of velocity trajectory `v i` on `[-τ, +∞)`. -/
theorem IsSecondOrderAlignmentSol.continuousOn_vel (i : V) : ContinuousOn (v i) (Ici (-τ)) :=
  hsol.velocitySol.continuousOn i
/-- Initial-history agreement of `v i` with `v₀ i` on `[-τ, 0]`. -/
theorem IsSecondOrderAlignmentSol.eqOn_init_vel (i : V) : EqOn (v i) (v₀ i) (Icc (-τ) 0) :=
  hsol.velocitySol.eqOn_init i
/-- Fundamental theorem of calculus `x i b - x i a = ∫ s in a..b, v i s` for `0 ≤ a ≤ b`. -/
theorem IsSecondOrderAlignmentSol.pos_sub_eq_integral (hτ : 0 ≤ τ) (i : V) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : x i b - x i a = ∫ s in a..b, v i s :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((hsol.continuousOn_pos i).mono fun _ hs ↦ by rw [Set.mem_Ici]; linarith [hs.1, hτ])
    (fun _ hs ↦ hsol.hasDerivAt_pos i (ha.trans_lt hs.1))
    (intervalIntegrable_of_continuousOn_Ici (hsol.continuousOn_vel i) (by linarith) hab)).symm
/-- Position integral representation `x i t = x i 0 + ∫ s in 0..t, v i s` (`0 ≤ τ`, `0 ≤ t`). -/
theorem IsSecondOrderAlignmentSol.pos_eq_add_integral (hτ : 0 ≤ τ) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    x i t = x i 0 + ∫ s in 0..t, v i s := by
  rw [← hsol.pos_sub_eq_integral hτ i le_rfl ht, add_sub_cancel]
end SolAccessors

section SolChar
variable {V : Type*} [Fintype V] {d : ℕ} {G : Digraph V} {α : V → V → ℝ → ℝ}
  (hα_bdd : IsBoundedWeightFamily α) {ψ_tilde : ℝ → ℝ} (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
  {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
  {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
  (hv_cont : ∀ i, ContinuousOn (v i) (Set.Ici (-τ)))
include hα_bdd hψ_cont hτ hx_cont hv_cont
/-- Volterra integral characterization of `DelayedAlignment.IsSecondOrderAlignmentSol`. -/
theorem isSecondOrderAlignmentSol_iff_integral :
    IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v ↔
      (∀ i, EqOn (x i) (x₀ i) (Icc (-τ) 0)) ∧ (∀ i, EqOn (v i) (v₀ i) (Icc (-τ) 0)) ∧
        (∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ s in 0..t, v i s) ∧
        ∀ i, ∀ t ≥ 0, v i t = v i 0 + ∫ s in 0..t, linearDelayedRHS
          (fun i' j' u ↦ Digraph.adjIndicator G i' j' * secondOrderCommRate α ψ_tilde τ_d x i' j' u)
          τ_d v i s := by
  have hv_iff := isLinearDelayedAlignmentSol_iff_integral
    (w := fun i' j' u ↦ Digraph.adjIndicator G i' j' * secondOrderCommRate α ψ_tilde τ_d x i' j' u)
    (y₀ := v₀) (y := v) hτ.delay_nonneg hτ.continuousOn (fun i j _ hs ↦ hτ.mem_Icc i j hs) hv_cont
    fun i j T₁ _ ↦ (integrableOn_secondOrderCommRate hα_bdd hτ hψ_cont hx_cont i j T₁).const_mul _
  refine ⟨fun hsol ↦ ⟨hsol.eqOn_init_pos, (hv_iff.mp hsol.velocitySol).1,
    fun i t ht ↦ hsol.pos_eq_add_integral hτ.delay_nonneg i ht,
    (hv_iff.mp hsol.velocitySol).2⟩, fun ⟨hx_init, hv_init, hx_int, hv_int⟩ ↦ ?_⟩
  rw [isSecondOrderAlignmentSol_def]
  refine ⟨hx_cont, hx_init, fun i t ht ↦ ?_, hv_iff.mpr ⟨hv_init, hv_int⟩⟩
  have hv_ioi : ContinuousOn (v i) (Set.Ioi 0) :=
    (hv_cont i).mono fun _ (hs : _ ∈ Set.Ioi 0) ↦ by
      rw [Set.mem_Ici]; linarith [hs.le, hτ.delay_nonneg]
  refine ((intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_continuousOn_Ici (hv_cont i) (neg_nonpos.mpr hτ.delay_nonneg) ht.le)
    (hv_ioi.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi t ht)
    ((hv_cont i).continuousAt (Ici_mem_nhds (by linarith [hτ.delay_nonneg])))).const_add
    (x i 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs; exact hx_int i s (mem_Ioi.mp hs).le
/-- Classical everywhere-differentiable constructor for `IsSecondOrderAlignmentSol` on `(0, +∞)`. -/
theorem IsSecondOrderAlignmentSol.of_hasDerivAt
    (hx_init : ∀ i, EqOn (x i) (x₀ i) (Icc (-τ) 0)) (hv_init : ∀ i, EqOn (v i) (v₀ i) (Icc (-τ) 0))
    (hx_deriv : ∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t)
    (hv_deriv : ∀ i, ∀ t > 0, HasDerivAt (v i) (linearDelayedRHS
      (fun i' j' s ↦ Digraph.adjIndicator G i' j' * secondOrderCommRate α ψ_tilde τ_d x i' j' s)
      τ_d v i t) t) : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v := by
  rw [isSecondOrderAlignmentSol_def]
  exact ⟨hx_cont, hx_init, hx_deriv, IsLinearDelayedAlignmentSol.of_hasDerivAt hτ.delay_nonneg
    hτ.continuousOn (fun i j _ hs ↦ hτ.mem_Icc i j hs) hv_cont hv_init
    (fun i j T₁ _ ↦
      (integrableOn_secondOrderCommRate hα_bdd hτ hψ_cont hx_cont i j T₁).const_mul _) hv_deriv⟩
end SolChar

section FlockingDef
variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
/-- Unconditional asymptotic flocking: uniform positive bound `d*` on `solDiam x` over `[-τ, +∞)`
and `solDiam v t → 0` as `t → +∞`. -/
def ExhibitsAsymptoticFlocking (τ : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ d_star > 0, ∀ t ≥ -τ, solDiam x t ≤ d_star) ∧ Filter.Tendsto (solDiam v) Filter.atTop (nhds 0)
lemma exhibitsAsymptoticFlocking_def (τ : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    ExhibitsAsymptoticFlocking τ x v = ((∃ d_star > 0, ∀ t ≥ -τ, solDiam x t ≤ d_star) ∧
      Filter.Tendsto (solDiam v) Filter.atTop (nhds 0)) := by rfl
@[simp, grind =] theorem exhibitsAsymptoticFlocking_iff (τ : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) : ExhibitsAsymptoticFlocking τ x v ↔
      (∃ d_star > 0, ∀ t ≥ -τ, solDiam x t ≤ d_star) ∧
        Filter.Tendsto (solDiam v) Filter.atTop (nhds 0) := by rfl
/-- Supremum characterization of `DelayedAlignment.ExhibitsAsymptoticFlocking` on `[-τ, +∞)`. -/
theorem exhibitsAsymptoticFlocking_iff_sSup (τ : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    ExhibitsAsymptoticFlocking τ x v ↔
      (∃ d_star > 0, BddAbove (solDiam x '' Ici (-τ)) ∧ sSup (solDiam x '' Ici (-τ)) ≤ d_star) ∧
        Filter.Tendsto (solDiam v) Filter.atTop (nhds 0) := by
  rw [exhibitsAsymptoticFlocking_iff]
  refine and_congr_left' (exists_congr fun d_star ↦ and_congr_right fun _ ↦ ?_)
  exact ⟨fun h ↦ ⟨⟨d_star, by rintro _ ⟨t, ht, rfl⟩; exact h t ht⟩,
      csSup_le (Set.nonempty_Ici.image (solDiam x)) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩,
    fun ⟨hbdd, hsSup⟩ _ ht ↦ (le_csSup hbdd (Set.mem_image_of_mem (solDiam x) ht)).trans hsSup⟩
end FlockingDef
end SecondOrderModel

/-! ### 3. Auxiliary functions and preliminary velocity/position estimates -/

section AuxiliaryDefsAndBasic
variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
/-- Running maximum `max_{s ∈ [-τ, t]} solDiam x s` of the position diameter over `[-τ, t]`. -/
noncomputable def maxPosDiam (τ : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  sSup (solDiam x '' Set.Icc (-τ) t)
lemma maxPosDiam_def (τ : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    maxPosDiam τ x t = sSup (solDiam x '' Set.Icc (-τ) t) := by rfl
@[simp, grind =] theorem maxPosDiam_zero_eq_initDiamBound (τ : ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) : maxPosDiam τ x 0 = initDiamBound τ x := by
  rw [maxPosDiam_def, initDiamBound_def]
/-- Upper bound `τ * C_0^V + M_0^X + maxPosDiam τ x t` on delayed inter-agent distances. -/
noncomputable def secondOrderArgBound (τ : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ℝ := τ * initNormBound τ v + initOscBound τ x + maxPosDiam τ x t
lemma secondOrderArgBound_def (τ : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    secondOrderArgBound τ x v t =
      τ * initNormBound τ v + initOscBound τ x + maxPosDiam τ x t := by rfl
/-- Auxiliary lower bound `ϕ(t) = min_{r ∈ [0, secondOrderArgBound τ x v t]} ψ_tilde r`. -/
noncomputable def secondOrderAuxPhi (ψ_tilde : ℝ → ℝ) (τ : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  minInfluencePrefix ψ_tilde (secondOrderArgBound τ x v t)
lemma secondOrderAuxPhi_def (ψ_tilde : ℝ → ℝ) (τ : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : secondOrderAuxPhi ψ_tilde τ x v t =
      minInfluencePrefix ψ_tilde (secondOrderArgBound τ x v t) := by rfl

section MaxPosDiamBasic
variable {τ : ℝ} {x : V → ℝ → EuclideanSpace ℝ (Fin d)}
  (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
include hx_cont
/-- Pointwise bound `solDiam x s ≤ maxPosDiam τ x t` for `s ∈ [-τ, t]`. -/
theorem solDiam_le_maxPosDiam {t s : ℝ} (hs : s ∈ Set.Icc (-τ) t) :
    solDiam x s ≤ maxPosDiam τ x t :=
  le_sSup_image_of_isCompact_aux isCompact_Icc
    ((ContinuousOn.solDiam hx_cont).mono fun _ hu ↦ hu.1) hs
/-- Attainment of `maxPosDiam τ x t` on `[-τ, t]` for `t ≥ -τ`. -/
theorem exists_solDiam_eq_maxPosDiam {t : ℝ} (ht : -τ ≤ t) :
    ∃ s ∈ Set.Icc (-τ) t, solDiam x s = maxPosDiam τ x t :=
  exists_mem_eq_sSup_image_of_isCompact_aux isCompact_Icc (Set.nonempty_Icc.mpr ht)
    ((ContinuousOn.solDiam hx_cont).mono fun _ hu ↦ hu.1)
/-- Least-upper-bound characterization of `maxPosDiam τ x t` for `t ≥ -τ`. -/
theorem maxPosDiam_le_iff {t C : ℝ} (ht : -τ ≤ t) :
    maxPosDiam τ x t ≤ C ↔ ∀ s ∈ Set.Icc (-τ) t, solDiam x s ≤ C := by
  refine ⟨fun h s hs ↦ (solDiam_le_maxPosDiam hx_cont hs).trans h, fun h ↦ ?_⟩
  obtain ⟨s, hs, heq⟩ := exists_solDiam_eq_maxPosDiam hx_cont ht; exact heq ▸ h s hs
/-- Nonnegativity of `maxPosDiam τ x t` for `t ≥ -τ`. -/
theorem maxPosDiam_nonneg {t : ℝ} (ht : -τ ≤ t) : 0 ≤ maxPosDiam τ x t :=
  (solDiam_nonneg x (-τ)).trans (solDiam_le_maxPosDiam hx_cont ⟨le_rfl, ht⟩)
/-- Monotonicity of `maxPosDiam τ x` on `[-τ, +∞)`. -/
theorem monotoneOn_maxPosDiam : MonotoneOn (maxPosDiam τ x) (Set.Ici (-τ)) :=
  fun _ ht₁ _ _ hle ↦ (maxPosDiam_le_iff hx_cont ht₁).mpr
    fun _ hs ↦ solDiam_le_maxPosDiam hx_cont ⟨hs.1, hs.2.trans hle⟩
/-- Continuity of `maxPosDiam τ x` on `[-τ, +∞)`. -/
theorem continuousOn_maxPosDiam : ContinuousOn (maxPosDiam τ x) (Set.Ici (-τ)) := by
  have hc_neg : ContinuousOn (fun s ↦ -solDiam x s) (Set.Ici (-τ)) :=
    (ContinuousOn.solDiam hx_cont).neg
  refine (continuousOn_Ici_sInf_Icc hc_neg).neg.congr fun t ht ↦ ?_
  obtain ⟨s, hs, hmax⟩ := exists_solDiam_eq_maxPosDiam hx_cont ht
  have hmin : -solDiam x s = sInf ((fun u ↦ -solDiam x u) '' Set.Icc (-τ) t) :=
    le_antisymm (le_csInf ((Set.nonempty_Icc.mpr ht).image _)
      (by rintro _ ⟨u, hu, rfl⟩; exact neg_le_neg (hmax ▸ solDiam_le_maxPosDiam hx_cont hu)))
      (sInf_image_le_of_isCompact_aux isCompact_Icc (hc_neg.mono fun _ hu ↦ hu.1) hs)
  change maxPosDiam τ x t = -sInf ((fun u ↦ -solDiam x u) '' Set.Icc (-τ) t)
  rw [← hmax, ← hmin, neg_neg]
/-- Monotonicity of `secondOrderArgBound τ x v` on `[-τ, +∞)`. -/
theorem monotoneOn_secondOrderArgBound (v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    MonotoneOn (secondOrderArgBound τ x v) (Set.Ici (-τ)) :=
  fun _ ht₁ _ ht₂ hle ↦ add_le_add le_rfl (monotoneOn_maxPosDiam hx_cont ht₁ ht₂ hle)
/-- Continuity of `secondOrderArgBound τ x v` on `[-τ, +∞)`. -/
theorem continuousOn_secondOrderArgBound (v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (secondOrderArgBound τ x v) (Set.Ici (-τ)) :=
  continuousOn_const.add (continuousOn_maxPosDiam hx_cont)
end MaxPosDiamBasic

/-- Nonnegativity of `secondOrderArgBound τ x v t` for `0 ≤ τ` and `t ≥ -τ`. -/
theorem secondOrderArgBound_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
    (hv_cont : ∀ i, ContinuousOn (v i) (Set.Ici (-τ))) {t : ℝ} (ht : -τ ≤ t) :
    0 ≤ secondOrderArgBound τ x v t := by
  rw [secondOrderArgBound_def]
  have hC0 := initNormBound_nonneg hτ fun i ↦ (hv_cont i).mono fun _ hs ↦ hs.1
  have hM0 := initOscBound_nonneg hτ fun i ↦ (hx_cont i).mono fun _ hs ↦ hs.1
  have hmax := maxPosDiam_nonneg hx_cont ht
  positivity
/-- Strict positivity of `secondOrderAuxPhi ψ_tilde τ x v t` for `0 ≤ τ` and `t ≥ -τ`. -/
theorem secondOrderAuxPhi_pos {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ r ≥ 0, 0 < ψ_tilde r)
    (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0)) {τ : ℝ} (hτ : 0 ≤ τ)
    {x v : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
    (hv_cont : ∀ i, ContinuousOn (v i) (Set.Ici (-τ))) {t : ℝ} (ht : -τ ≤ t) :
    0 < secondOrderAuxPhi ψ_tilde τ x v t :=
  minInfluencePrefix_pos hψ_pos hψ_cont (secondOrderArgBound_nonneg hτ hx_cont hv_cont ht)
/-- Upper bound `secondOrderAuxPhi ψ_tilde τ x v t ≤ radialSupNorm ψ_tilde` (`0 ≤ τ`, `t ≥ -τ`). -/
theorem secondOrderAuxPhi_le_radialSupNorm {ψ_tilde : ℝ → ℝ}
    (hψ_bdd : ∃ M, ∀ r ≥ 0, |ψ_tilde r| ≤ M) (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
    {τ : ℝ} (hτ : 0 ≤ τ) {x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
    (hv_cont : ∀ i, ContinuousOn (v i) (Set.Ici (-τ))) {t : ℝ} (ht : -τ ≤ t) :
    secondOrderAuxPhi ψ_tilde τ x v t ≤ radialSupNorm ψ_tilde :=
  minInfluencePrefix_le_radialSupNorm hψ_bdd hψ_cont
    (secondOrderArgBound_nonneg hτ hx_cont hv_cont ht)

section AuxPhiReg
variable {ψ_tilde : ℝ → ℝ} (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0)) {τ : ℝ} (hτ : 0 ≤ τ)
  {x v : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
  (hv_cont : ∀ i, ContinuousOn (v i) (Set.Ici (-τ)))
include hψ_cont hτ hx_cont hv_cont
/-- Antitonicity of `secondOrderAuxPhi ψ_tilde τ x v` on `[-τ, +∞)`. -/
theorem antitoneOn_secondOrderAuxPhi : AntitoneOn (secondOrderAuxPhi ψ_tilde τ x v) (Ici (-τ)) :=
  fun _ ht₁ _ ht₂ hle ↦ antitoneOn_minInfluencePrefix hψ_cont
    (secondOrderArgBound_nonneg hτ hx_cont hv_cont ht₁)
    (secondOrderArgBound_nonneg hτ hx_cont hv_cont ht₂)
    (monotoneOn_secondOrderArgBound hx_cont v ht₁ ht₂ hle)
/-- Continuity of `secondOrderAuxPhi ψ_tilde τ x v` on `[-τ, +∞)`. -/
theorem continuousOn_secondOrderAuxPhi :
    ContinuousOn (secondOrderAuxPhi ψ_tilde τ x v) (Set.Ici (-τ)) :=
  (continuousOn_minInfluencePrefix hψ_cont).comp (continuousOn_secondOrderArgBound hx_cont v)
    fun _ ht ↦ secondOrderArgBound_nonneg hτ hx_cont hv_cont ht
end AuxPhiReg

/-- Position diameter integral growth `solDiam x b ≤ solDiam x a + ∫ s in a..b, solDiam v s`. -/
theorem secondOrder_posDiam_le_add_integral_velDiam {G : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ_tilde : ℝ → ℝ} {τ : ℝ} {τ_d : V → V → ℝ → ℝ} {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v) (hτ : 0 ≤ τ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : solDiam x b ≤ solDiam x a + ∫ s in a..b, solDiam v s := by
  have ha_ge : -τ ≤ a := by linarith
  have hdV_ii := intervalIntegrable_of_continuousOn_Ici
    (ContinuousOn.solDiam hsol.continuousOn_vel) ha_ge hab
  refine solDiam_le_iff.mpr fun i j ↦ ?_
  have hvi_ii := intervalIntegrable_of_continuousOn_Ici (hsol.continuousOn_vel i) ha_ge hab
  have hvj_ii := intervalIntegrable_of_continuousOn_Ici (hsol.continuousOn_vel j) ha_ge hab
  have hdiff_ii := intervalIntegrable_of_continuousOn_Ici
    (((hsol.continuousOn_vel i).sub (hsol.continuousOn_vel j)).norm) ha_ge hab
  have hsub : x i b - x j b = (x i a - x j a) + ∫ s in a..b, (v i s - v j s) := by
    rw [intervalIntegral.integral_sub hvi_ii hvj_ii, ← hsol.pos_sub_eq_integral hτ i ha hab,
      ← hsol.pos_sub_eq_integral hτ j ha hab]; abel
  rw [hsub]; exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le_solDiam x a i j)
    (intervalIntegral.norm_integral_le_integral_norm hab)).trans
    (add_le_add le_rfl (intervalIntegral.integral_mono_on hab hdiff_ii hdV_ii
      fun s _ ↦ norm_sub_le_solDiam v s i j)))
/-- Increment bound `maxPosDiam τ x u₂ - maxPosDiam τ x u₁ ≤ ∫ s in u₁..u₂, solDiam v s`. -/
theorem maxPosDiam_sub_le_integral_velDiam {G : Digraph V} {α : V → V → ℝ → ℝ} {ψ_tilde : ℝ → ℝ}
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v) (hτ : 0 ≤ τ) {u₁ u₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) :
    maxPosDiam τ x u₂ - maxPosDiam τ x u₁ ≤ ∫ s in u₁..u₂, solDiam v s := by
  have hdV_nn := intervalIntegral.integral_nonneg (μ := volume) hu fun s _ ↦ solDiam_nonneg v s
  obtain ⟨s_star, hs_star, heq⟩ :=
    exists_solDiam_eq_maxPosDiam hsol.continuousOn_pos (by linarith : -τ ≤ u₂)
  rcases le_or_gt s_star u₁ with hle | hgt
  · linarith [solDiam_le_maxPosDiam hsol.continuousOn_pos ⟨hs_star.1, hle⟩]
  · linarith [secondOrder_posDiam_le_add_integral_velDiam hsol hτ hu₁ hgt.le,
      solDiam_le_maxPosDiam hsol.continuousOn_pos (t := u₁) (s := u₁) ⟨by linarith, le_rfl⟩,
      intervalIntegral.integral_mono_interval le_rfl hgt.le hs_star.2
        (Eventually.of_forall fun s ↦ solDiam_nonneg v s)
        (intervalIntegrable_of_continuousOn_Ici (ContinuousOn.solDiam hsol.continuousOn_vel)
          (by linarith : -τ ≤ u₁) hu)]
end AuxiliaryDefsAndBasic

section PreliminaryBounds
variable {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ} {G : Digraph V}
  {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
  {ψ_tilde : ℝ → ℝ} (hψ_nonneg : ∀ s ≥ 0, 0 ≤ ψ_tilde s)
  (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
  {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
  {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
  (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v)

omit [Nontrivial V] in
include hτ hψ_cont hα_bdd hsol in
private lemma int_comm (i' j' : V) (T₁ : ℝ) (_ : T₁ ≥ 0) :
    IntegrableOn (fun s ↦
      Digraph.adjIndicator G i' j' * secondOrderCommRate α ψ_tilde τ_d x i' j' s)
      (Icc 0 T₁) :=
  (integrableOn_secondOrderCommRate hα_bdd hτ hψ_cont hsol.continuousOn_pos i' j' T₁).const_mul _

include hψ_nonneg hα_bdd in
private lemma ae_nn_comm (i' j' : V) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ Digraph.adjIndicator G i' j' * secondOrderCommRate α ψ_tilde τ_d x i' j' t := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := card_sub_one_pos_sec
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioi_subset_Ici_self
    (hα_bdd.ae_mem_Icc_Ici i' j')] with t ht
  rw [secondOrderCommRate_def]
  exact mul_nonneg (Digraph.adjIndicator_nonneg G i' j')
    (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hN_pos.le) ht.1) (hψ_nonneg _ (norm_nonneg _)))

include hτ hψ_nonneg hψ_cont hα_bdd hsol
/-- Lower directional velocity projection invariance on `[epochLeft G r T τ n, +∞)`. -/
theorem secondOrder_epochScalarMin_le_inner (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {t : ℝ}
    (ht : epochLeft G r T τ n ≤ t) (i : V) (w : EuclideanSpace ℝ (Fin d)) :
    epochScalarMin G r T τ n v w ≤ inner ℝ (v i t) w :=
  epochScalarMin_le_inner_of_ge hsol.velocitySol hτ.delay_pos (fun i' j' _ hs ↦ hτ.mem_Icc i' j' hs)
    (int_comm hτ hψ_cont hα_bdd hsol) (ae_nn_comm hψ_nonneg hα_bdd) G r hT n ht i w
/-- Upper directional velocity projection invariance on `[epochLeft G r T τ n, +∞)`. -/
theorem secondOrder_inner_le_epochScalarMax (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {t : ℝ}
    (ht : epochLeft G r T τ n ≤ t) (i : V) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (v i t) w ≤ epochScalarMax G r T τ n v w :=
  inner_le_epochScalarMax_of_ge hsol.velocitySol hτ.delay_pos (fun i' j' _ hs ↦ hτ.mem_Icc i' j' hs)
    (int_comm hτ hψ_cont hα_bdd hsol) (ae_nn_comm hψ_nonneg hα_bdd) G r hT n ht i w
/-- Combined two-sided velocity projection invariance on `[epochLeft G r T τ n, +∞)`. -/
theorem secondOrder_inner_mem_Icc_epochScalar (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {t : ℝ}
    (ht : epochLeft G r T τ n ≤ t) (i : V) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (v i t) w ∈ Set.Icc (epochScalarMin G r T τ n v w) (epochScalarMax G r T τ n v w) :=
  ⟨secondOrder_epochScalarMin_le_inner hτ hψ_nonneg hψ_cont hα_bdd hsol r hT n ht i w,
    secondOrder_inner_le_epochScalarMax hτ hψ_nonneg hψ_cont hα_bdd hsol r hT n ht i w⟩
/-- Two-time pairwise velocity distance bound by `epochGenDiam G r T τ n v` (`F_n`). -/
theorem secondOrder_norm_sub_le_epochGenDiam (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {s t : ℝ}
    (hs : epochLeft G r T τ n ≤ s) (ht : epochLeft G r T τ n ≤ t) (i j : V) :
    ‖v i s - v j t‖ ≤ epochGenDiam G r T τ n v :=
  norm_sub_le_epochGenDiam_of_ge hsol.velocitySol hτ.delay_pos
    (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ) (int_comm hτ hψ_cont hα_bdd hsol)
    (ae_nn_comm hψ_nonneg hα_bdd) G r hT n hs ht i j
/-- Generalized epoch velocity diameters `F_n` are nonincreasing in `n`. -/
theorem secondOrder_epochGenDiam_succ_le (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    epochGenDiam G r T τ (n + 1) v ≤ epochGenDiam G r T τ n v :=
  epochGenDiam_succ_le hsol.velocitySol hτ.delay_pos (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (int_comm hτ hψ_cont hα_bdd hsol) (ae_nn_comm hψ_nonneg hα_bdd) G r hT n
/-- Instantaneous velocity diameter bound `solDiam v t ≤ epochGenDiam G r T τ n v` (`F_n`). -/
theorem secondOrder_velDiam_le_epochGenDiam (r : V) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {t : ℝ}
    (ht : epochLeft G r T τ n ≤ t) : solDiam v t ≤ epochGenDiam G r T τ n v :=
  solDiam_le_epochGenDiam_of_ge hsol.velocitySol hτ.delay_pos (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (int_comm hτ hψ_cont hα_bdd hsol) (ae_nn_comm hψ_nonneg hα_bdd) G r hT n ht
/-- Uniform velocity norm bound `‖v i t‖ ≤ initNormBound τ v` (`C_0^V`) for `t ≥ -τ`. -/
theorem secondOrder_vel_norm_le_initNormBound {t : ℝ} (ht : -τ ≤ t) (i : V) :
    ‖v i t‖ ≤ initNormBound τ v :=
  norm_le_initNormBound hsol.velocitySol hτ.delay_pos (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (int_comm hτ hψ_cont hα_bdd hsol) (ae_nn_comm hψ_nonneg hα_bdd) ht i
private lemma integral_velDiam_le_two_mul_initNormBound {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, solDiam v s) ≤ 2 * initNormBound τ v * t := by
  have hdV_ii := intervalIntegrable_of_continuousOn_Ici
    (ContinuousOn.solDiam hsol.continuousOn_vel) (neg_nonpos.mpr hτ.delay_nonneg) ht
  refine (intervalIntegral.integral_mono_on ht hdV_ii
    (intervalIntegrable_const (c := 2 * initNormBound τ v)) fun s hs ↦ ?_).trans_eq (by simp; ring)
  have hs_ge : -τ ≤ s := by linarith [hs.1, hτ.delay_nonneg]
  exact solDiam_le_iff.mpr fun i j ↦ (norm_sub_le _ _).trans (by
    linarith [secondOrder_vel_norm_le_initNormBound hτ hψ_nonneg hψ_cont hα_bdd hsol hs_ge i,
      secondOrder_vel_norm_le_initNormBound hτ hψ_nonneg hψ_cont hα_bdd hsol hs_ge j])
/-- Linear-in-time upper bound `solDiam x t ≤ solDiam x 0 + 2 * initNormBound τ v * t` (`t ≥ 0`). -/
theorem secondOrder_posDiam_le_add_two_mul_initNormBound {t : ℝ} (ht : 0 ≤ t) :
    solDiam x t ≤ solDiam x 0 + 2 * initNormBound τ v * t :=
  (secondOrder_posDiam_le_add_integral_velDiam hsol hτ.delay_nonneg le_rfl ht).trans
    (add_le_add le_rfl (integral_velDiam_le_two_mul_initNormBound hτ hψ_nonneg hψ_cont hα_bdd
      hsol ht))
/-- Linear growth bound `maxPosDiam τ x T₁ ≤ initDiamBound τ x + 2 * initNormBound τ v * T₁`. -/
theorem maxPosDiam_le_initDiamBound_add_mul {T₁ : ℝ} (hT₁ : 0 ≤ T₁) :
    maxPosDiam τ x T₁ ≤ initDiamBound τ x + 2 * initNormBound τ v * T₁ := by
  have hsub := maxPosDiam_sub_le_integral_velDiam hsol hτ.delay_nonneg le_rfl hT₁
  rw [maxPosDiam_zero_eq_initDiamBound] at hsub
  linarith [integral_velDiam_le_two_mul_initNormBound hτ hψ_nonneg hψ_cont hα_bdd hsol hT₁]
/-- Delayed inter-agent position distance bound for `t ≥ 0` and `i, j : V`. -/
theorem secondOrder_norm_pos_sub_delayed_le (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    ‖x i t - x j (t - τ_d i j t)‖ ≤ τ * initNormBound τ v + initOscBound τ x + solDiam x t := by
  have hx_init : ∀ k, ContinuousOn (x k) (Set.Icc (-τ) 0) :=
    fun k ↦ (hsol.continuousOn_pos k).mono fun _ hs ↦ hs.1
  have hC0_nn := initNormBound_nonneg hτ.delay_nonneg
    fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  have hM0_nn := initOscBound_nonneg hτ.delay_nonneg hx_init
  have hτ_mem := hτ.mem_Icc i j ht
  have hint_norm_bound : ∀ {a : ℝ}, 0 ≤ a → a ≤ t →
      ‖x j t - x j a‖ ≤ (t - a) * initNormBound τ v := fun {a} ha hat ↦ by
    rw [hsol.pos_sub_eq_integral hτ.delay_nonneg j ha hat]
    exact (intervalIntegral.norm_integral_le_integral_norm hat).trans
      ((intervalIntegral.integral_mono_on hat
        (intervalIntegrable_of_continuousOn_Ici (hsol.continuousOn_vel j).norm
          (by linarith [hτ.delay_nonneg]) hat) intervalIntegrable_const fun s hs ↦
        secondOrder_vel_norm_le_initNormBound hτ hψ_nonneg hψ_cont hα_bdd hsol
          (by linarith [hs.1, hτ.delay_nonneg]) j).trans_eq (by simp))
  have hself_diff : ‖x j t - x j (t - τ_d i j t)‖ ≤ τ * initNormBound τ v + initOscBound τ x := by
    rcases le_or_gt 0 (t - τ_d i j t) with hdel_nn | hdel_neg
    · have h1 := hint_norm_bound hdel_nn (hτ.sub_le_self i j ht)
      rw [sub_sub_cancel] at h1; linarith [mul_le_mul_of_nonneg_right hτ_mem.2 hC0_nn]
    · have h1 := hint_norm_bound le_rfl ht; rw [sub_zero] at h1
      have hosc := norm_sub_le_initOscBound_of_mem hx_init j
        ⟨neg_nonpos.mpr hτ.delay_nonneg, le_rfl⟩ ⟨hτ.sub_ge_neg_delay i j ht, hdel_neg.le⟩
      linarith [mul_le_mul_of_nonneg_right (by linarith [hτ_mem.2] : t ≤ τ) hC0_nn,
        norm_sub_le_norm_sub_add_norm_sub (x j t) (x j 0) (x j (t - τ_d i j t))]
  linarith [norm_sub_le_norm_sub_add_norm_sub (x i t) (x j t) (x j (t - τ_d i j t)),
    norm_sub_le_solDiam x t i j]
/-- Pointwise lower bound of `ψ_tilde ‖x i t - x j (t - τ_d i j t)‖` by `secondOrderAuxPhi`. -/
theorem secondOrderAuxPhi_le_ψ_tilde_delayed (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    secondOrderAuxPhi ψ_tilde τ x v t ≤ ψ_tilde ‖x i t - x j (t - τ_d i j t)‖ := by
  have hdist := secondOrder_norm_pos_sub_delayed_le hτ hψ_nonneg hψ_cont hα_bdd hsol i j ht
  have hdiam := solDiam_le_maxPosDiam hsol.continuousOn_pos (t := t) (s := t)
    ⟨by linarith [hτ.delay_nonneg], le_rfl⟩
  refine minInfluencePrefix_le_apply hψ_cont ⟨norm_nonneg _, ?_⟩
  rw [secondOrderArgBound_def]; linarith
/-- Non-uniform pointwise lower bound on `secondOrderCommRate` at `t ≥ 0` when `0 ≤ α i j t`. -/
theorem secondOrderAuxPhi_mul_le_secondOrderCommRate_of_nonneg {i j : V} {t : ℝ}
    (ht : 0 ≤ t) (hα_nn : 0 ≤ α i j t) :
    secondOrderAuxPhi ψ_tilde τ x v t / ((Fintype.card V : ℝ) - 1) * α i j t ≤
      secondOrderCommRate α ψ_tilde τ_d x i j t := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := card_sub_one_pos_sec
  have hψ_ge := secondOrderAuxPhi_le_ψ_tilde_delayed hτ hψ_nonneg hψ_cont hα_bdd hsol i j ht
  rw [secondOrderCommRate_def]
  exact (by ring : secondOrderAuxPhi ψ_tilde τ x v t / ((Fintype.card V : ℝ) - 1) * α i j t =
      1 / ((Fintype.card V : ℝ) - 1) * α i j t * secondOrderAuxPhi ψ_tilde τ x v t).trans_le
    (mul_le_mul_of_nonneg_left hψ_ge (mul_nonneg (one_div_nonneg.mpr hN_pos.le) hα_nn))
/-- Almost-everywhere lower bound on `secondOrderCommRate` on `[0, +∞)` via `secondOrderAuxPhi`. -/
theorem ae_secondOrderAuxPhi_mul_le_secondOrderCommRate (i j : V) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0),
      secondOrderAuxPhi ψ_tilde τ x v t / ((Fintype.card V : ℝ) - 1) * α i j t ≤
        secondOrderCommRate α ψ_tilde τ_d x i j t := by
  filter_upwards [hα_bdd.ae_mem_Icc_Ici i j, ae_restrict_mem measurableSet_Ici] with t hα_mem ht
  exact secondOrderAuxPhi_mul_le_secondOrderCommRate_of_nonneg hτ hψ_nonneg hψ_cont hα_bdd hsol
    ht hα_mem.1
end PreliminaryBounds

/-! ### 4. Rooted-path velocity contraction across epochs -/

section SecondOrderContractionDefs
variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
/-- Epoch contraction factor `Γ̃_n` for the second-order Cucker–Smale velocity alignment system. -/
noncomputable def secondOrderContractionFactor (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ)
    (T τ β α_tilde : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  epochContractionFactor G r (radialSupNorm ψ_tilde) T τ β α_tilde
    (secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1))) n
lemma secondOrderContractionFactor_def (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ)
    (T τ β α_tilde : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n =
      epochContractionFactor G r (radialSupNorm ψ_tilde) T τ β α_tilde
        (secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1))) n := by rfl
/-- Closed-form expression for `DelayedAlignment.secondOrderContractionFactor`. -/
theorem secondOrderContractionFactor_eq (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ)
    (T τ β α_tilde : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n =
      Real.exp (-radialSupNorm ψ_tilde *
          ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
        (secondOrderAuxPhi ψ_tilde τ x v
            (((n + 1 : ℕ) : ℝ) * ((G.ecc r : ℝ) * (T + τ) + τ)) * α_tilde /
          (((Fintype.card V : ℝ) - 1) *
            (1 + (n : ℝ) * ((G.ecc r : ℝ) * (T + τ) + τ) +
              ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β)) ^ G.ecc r := by
  rw [secondOrderContractionFactor_def, epochContractionFactor_def, epochRight_def, epochStep_def]
/-- Factorization of `secondOrderContractionFactor` via `baseContractionConst`. -/
theorem secondOrderContractionFactor_eq_baseContractionConst_mul (G : Digraph V) (r : V)
    (ψ_tilde : ℝ → ℝ) (T τ β α_tilde : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n =
      baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
        (secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) /
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β) ^ G.ecc r := by
  rw [secondOrderContractionFactor_def, epochContractionFactor_eq_baseContractionConst_mul]
@[simp, grind =] theorem secondOrderContractionFactor_zero_beta (G : Digraph V) (r : V)
    (ψ_tilde : ℝ → ℝ) (T τ α_tilde : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    secondOrderContractionFactor G r ψ_tilde T τ 0 α_tilde x v n =
      baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
        (secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1))) ^ G.ecc r := by
  rw [secondOrderContractionFactor_eq_baseContractionConst_mul, Real.rpow_zero, div_one]
end SecondOrderContractionDefs

section SecondOrderContractionBounds
variable {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ} {G : Digraph V} {r : V}
  (hroot : Digraph.IsRootedAt G r)
include hroot
/-- When `α_tilde ≤ 1 / radialSupNorm ψ_tilde`, `secondOrderContractionFactor` lies in `(0, 1)`. -/
theorem secondOrderContractionFactor_mem_Ioo_of_alpha_tilde_le_inv {T τ β α_tilde : ℝ}
    (hT : 0 < T) (hτ : 0 < τ) (hβ : 0 ≤ β) (hα : 0 < α_tilde) {ψ_tilde : ℝ → ℝ}
    (hψ_pos : ∀ s ≥ 0, 0 < ψ_tilde s) (hψ_bdd : ∃ M, ∀ s ≥ 0, |ψ_tilde s| ≤ M)
    (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0)) (hα_le : α_tilde ≤ 1 / radialSupNorm ψ_tilde)
    {x v : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
    (hv_cont : ∀ i, ContinuousOn (v i) (Set.Ici (-τ))) (n : ℕ) :
    secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht_ge : -τ ≤ epochRight G r T τ (n + 1) := by
    linarith [epochRight_nonneg G r hT.le hτ (n + 1)]
  rw [secondOrderContractionFactor_def]
  exact epochContractionFactor_mem_Ioo_of_alpha_tilde_le_inv hroot hT hτ hβ hα
    (secondOrderAuxPhi_pos hψ_pos hψ_cont hτ.le hx_cont hv_cont ht_ge)
    (secondOrderAuxPhi_le_radialSupNorm hψ_bdd hψ_cont hτ.le hx_cont hv_cont ht_ge) hα_le n
/-- Unconditionally under bounded weights and `IsPersistentlyExcited`,
`secondOrderContractionFactor` lies strictly in `(0, 1)`. -/
theorem secondOrderContractionFactor_mem_Ioo {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde) {τ : ℝ} (hτ : 0 < τ)
    {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ s ≥ 0, 0 < ψ_tilde s) (hψ_bdd : ∃ M, ∀ s ≥ 0, |ψ_tilde s| ≤ M)
    (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0)) {x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
    (hv_cont : ∀ i, ContinuousOn (v i) (Set.Ici (-τ))) (n : ℕ) :
    secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht_ge : -τ ≤ epochRight G r T τ (n + 1) := by
    linarith [epochRight_nonneg G r hPE.horizon_pos.le hτ (n + 1)]
  rw [secondOrderContractionFactor_def]
  exact epochContractionFactor_mem_Ioo hroot hα_bdd hPE hτ
    (secondOrderAuxPhi_pos hψ_pos hψ_cont hτ.le hx_cont hv_cont ht_ge)
    (secondOrderAuxPhi_le_radialSupNorm hψ_bdd hψ_cont hτ.le hx_cont hv_cont ht_ge) n
end SecondOrderContractionBounds

section SecondOrderEpochContraction
variable {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ} {G : Digraph V} {r : V}
  (hroot : Digraph.IsRootedAt G r) {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
  {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ s ≥ 0, 0 < ψ_tilde s)
  (hψ_bdd : ∃ M, ∀ s ≥ 0, |ψ_tilde s| ≤ M) (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
  {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
  {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
  {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
  (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v)

include hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol in
private lemma secondOrder_contraction_setup (n : ℕ) :
    0 < secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) ∧
      secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) ≤ radialSupNorm ψ_tilde ∧
      (∀ i' j', ∀ T₁ ≥ 0, IntegrableOn (secondOrderCommRate α ψ_tilde τ_d x i' j') (Icc 0 T₁)) ∧
      (∀ i' j', ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ secondOrderCommRate α ψ_tilde τ_d x i' j' t ∧
        secondOrderCommRate α ψ_tilde τ_d x i' j' t ≤
          radialSupNorm ψ_tilde / ((Fintype.card V : ℝ) - 1)) ∧
      ∀ i' j', G.Adj j' i' →
        ∀ᵐ t ∂volume.restrict (Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))),
          secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) /
              ((Fintype.card V : ℝ) - 1) * α i' j' t ≤
            secondOrderCommRate α ψ_tilde τ_d x i' j' t := by
  have ht_n_nn := epochRight_nonneg G r hPE.horizon_pos.le hτ.delay_pos n
  have ht_ge : -τ ≤ epochRight G r T τ (n + 1) := by
    linarith [epochRight_nonneg G r hPE.horizon_pos.le hτ.delay_pos (n + 1), hτ.delay_nonneg]
  have hψ_nn : ∀ s ≥ 0, 0 ≤ ψ_tilde s := fun s hs ↦ (hψ_pos s hs).le
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := card_sub_one_pos_sec
  have hanti := antitoneOn_secondOrderAuxPhi hψ_cont hτ.delay_nonneg
    hsol.continuousOn_pos hsol.continuousOn_vel
  refine ⟨secondOrderAuxPhi_pos hψ_pos hψ_cont hτ.delay_nonneg hsol.continuousOn_pos
      hsol.continuousOn_vel ht_ge,
    secondOrderAuxPhi_le_radialSupNorm hψ_bdd hψ_cont hτ.delay_nonneg hsol.continuousOn_pos
      hsol.continuousOn_vel ht_ge,
    fun i' j' T₁ _ ↦ integrableOn_secondOrderCommRate hα_bdd hτ hψ_cont hsol.continuousOn_pos
      i' j' T₁, ae_secondOrderCommRate_bounds hα_bdd hψ_nn hψ_bdd τ_d x, fun i' j' _ ↦ ?_⟩
  filter_upwards [hα_bdd.ae_nonneg_on_Icc i' j' ht_n_nn, ae_restrict_mem measurableSet_Icc] with
    s hα_nn hs
  have hs_nn := ht_n_nn.trans hs.1
  have hphi_le := hanti (by rw [Set.mem_Ici]; linarith [hs_nn, hτ.delay_nonneg]) ht_ge hs.2
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hphi_le hN_pos.le) hα_nn).trans
    (secondOrderAuxPhi_mul_le_secondOrderCommRate_of_nonneg hτ hψ_nn hψ_cont hα_bdd hsol hs_nn
      hα_nn)

include hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol
/-- **Two-sided rooted-path directional velocity contraction for second-order alignment.** -/
theorem secondOrder_inner_mem_Icc_epochInterval (n : ℕ) (w : EuclideanSpace ℝ (Fin d)) (i : V)
    {t : ℝ} (ht : t ∈ epochInterval G r T τ (n + 1)) : inner ℝ (v i t) w ∈ Set.Icc
      (epochScalarMin G r T τ n v w + secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n *
        (inner ℝ (v r (epochRight G r T τ n)) w - epochScalarMin G r T τ n v w))
      (epochScalarMax G r T τ n v w - secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n *
        (epochScalarMax G r T τ n v w - inner ℝ (v r (epochRight G r T τ n)) w)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    secondOrder_contraction_setup hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol n
  rw [secondOrderContractionFactor_def]
  exact inner_mem_Icc_epochContractionFactor hroot hα_bdd hPE hτ h1 h2 n hsol.velocitySol h3 h4 h5
    w i ht
/-- **Directional velocity oscillation contraction across epochs (`R_{n+1}^w - r_{n+1}^w`).** -/
theorem secondOrder_epochScalarMax_sub_epochScalarMin_succ_le (n : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) :
    epochScalarMax G r T τ (n + 1) v w - epochScalarMin G r T τ (n + 1) v w ≤
      (1 - secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n) *
        (epochScalarMax G r T τ n v w - epochScalarMin G r T τ n v w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    secondOrder_contraction_setup hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol n
  rw [secondOrderContractionFactor_def]
  exact epochScalarMax_sub_epochScalarMin_succ_le hroot hα_bdd hPE hτ h1 h2 n hsol.velocitySol h3
    h4 h5 w
/-- Directional velocity oscillation contraction rewritten via `baseContractionConst`. -/
theorem secondOrder_epochScalarMax_sub_epochScalarMin_succ_le_baseContractionConst (n : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) :
    epochScalarMax G r T τ (n + 1) v w - epochScalarMin G r T τ (n + 1) v w ≤
      (1 - baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
        (secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) /
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β) ^ G.ecc r) *
        (epochScalarMax G r T τ n v w - epochScalarMin G r T τ n v w) := by
  rw [← secondOrderContractionFactor_eq_baseContractionConst_mul]
  exact secondOrder_epochScalarMax_sub_epochScalarMin_succ_le hroot hτ hψ_pos hψ_bdd hψ_cont
    hα_bdd hPE hsol n w
/-- **One-step generalized velocity diameter contraction (`F_{n+1} ≤ (1 - Γ̃_n) * F_n`).** -/
theorem secondOrder_epochGenDiam_succ_le_one_sub_mul (n : ℕ) : epochGenDiam G r T τ (n + 1) v ≤
    (1 - secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n) *
      epochGenDiam G r T τ n v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    secondOrder_contraction_setup hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hsol n
  rw [secondOrderContractionFactor_def]
  exact epochGenDiam_succ_le_one_sub_mul hroot hα_bdd hPE hτ h1 h2 n hsol.velocitySol h3 h4 h5
/-- Generalized velocity diameter contraction rewritten via `baseContractionConst`. -/
theorem secondOrder_epochGenDiam_succ_le_baseContractionConst (n : ℕ) :
    epochGenDiam G r T τ (n + 1) v ≤
      (1 - baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde *
        (secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) /
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β) ^ G.ecc r) * epochGenDiam G r T τ n v := by
  rw [← secondOrderContractionFactor_eq_baseContractionConst_mul]
  exact secondOrder_epochGenDiam_succ_le_one_sub_mul hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE
    hsol n
end SecondOrderEpochContraction

end DelayedAlignment

end Papers.arxiv_2608_27263
