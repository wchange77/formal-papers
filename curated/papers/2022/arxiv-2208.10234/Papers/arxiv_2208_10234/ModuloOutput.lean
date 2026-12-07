module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari, "Time
   Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation",
   arXiv:2208.10234 (v1), https://arxiv.org/abs/2208.10234, DOI:
   https://doi.org/10.1109/TSP.2022.3210748. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10234.ModuloHysteresis
import PaperLib.Analysis.Fourier.BandLimitedBernstein
public import PaperLib.Analysis.Fourier.BandLimitedSinc
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Modulo-Hysteresis Fold List, Output Range, and Backwards Compatibility (`arXiv:2208.10234v1`)

This module formalizes the finiteness of the modulo-hysteresis fold chain on Paley–Wiener inputs,
the extracted fold list `moduloFoldList`, the analog residual `moduloResidual` and output
`moduloHysteresisOut`, range containment `|moduloHysteresisOut| ≤ lam`, backwards compatibility
when `|g t| < lam`, zero-net-sign balance (`(folds.map Prod.snd).sum = 0`), and a formal
counterexample showing that the `h = 0` boundary of Definition 1 (`h ∈ [0, λ)`) violates fold-sign
dichotomy and output range containment under Definition 1's recursion, from Dorian Florescu and
Ayush Bhandari, *Time Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation*
(`arXiv:2208.10234v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Finiteness, fold list, and modulo-hysteresis output**:
  `Papers.arxiv_2208_10234.exists_moduloFoldChain_eq_none`,
  `Papers.arxiv_2208_10234.moduloFoldCount`, `Papers.arxiv_2208_10234.moduloFoldList`,
  `Papers.arxiv_2208_10234.moduloFoldList_spec`,
  `Papers.arxiv_2208_10234.moduloResidual`, `Papers.arxiv_2208_10234.moduloHysteresisOut`.
- **Ordering, jumps, range bounds, backwards compatibility, and `h = 0` counterexample**:
  `Papers.arxiv_2208_10234.moduloFoldList_gt_tauZero`,
  `Papers.arxiv_2208_10234.moduloFoldList_sign_mem`,
  `Papers.arxiv_2208_10234.moduloFoldList_pairwise_lt`,
  `Papers.arxiv_2208_10234.moduloFoldList_separation`,
  `Papers.arxiv_2208_10234.moduloFoldList_jump_cases`,
  `Papers.arxiv_2208_10234.moduloFoldList_deriv_sign_nonneg`,
  `Papers.arxiv_2208_10234.supNorm_ge_lam_of_moduloFoldList_ne_nil`,
  `Papers.arxiv_2208_10234.abs_moduloHysteresisOut_le_of_ge`,
  `Papers.arxiv_2208_10234.abs_moduloHysteresisOut_le`,
  `Papers.arxiv_2208_10234.exists_tauZero_forall_le_abs_lt`,
  `Papers.arxiv_2208_10234.moduloFoldList_eq_nil_of_abs_lt`,
  `Papers.arxiv_2208_10234.moduloHysteresisOut_eq_self_of_abs_lt`,
  `Papers.arxiv_2208_10234.moduloFoldList_sum_snd_eq_zero`,
  `Papers.arxiv_2208_10234.moduloHysteresisOut_zero_hyst_counterexample`.

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section III-B–C (`subsect:hystmodulo`, `subsect:new_encoder`, `def:cont_modulo`, `eq:zt`,
  `lem:separation`, `eq:deltatau`, `eq:expanded_z`): finiteness of folds for `g ∈ PW_Ω`,
  amplitude containment `|M_H g(t)| ≤ λ`, and backwards compatibility for `|g(t)| < λ`.

## Formalization Notes

- Definition 1 (`def:cont_modulo`, line 330) states `h ∈ [0, λ)`. Fold-chain termination
  (`exists_moduloFoldChain_eq_none`), ordering (`moduloFoldList_gt_tauZero`,
  `moduloFoldList_pairwise_lt`), Lemma 1 separation (`moduloFoldList_separation`), `lam ≤ supNorm g`
  when folds occur (`supNorm_ge_lam_of_moduloFoldList_ne_nil`), and sub-threshold backwards
  compatibility (`moduloFoldList_eq_nil_of_abs_lt`, `moduloHysteresisOut_eq_self_of_abs_lt`) are
  all formalized over the full half-open range `0 ≤ h < lam`.
- By contrast, at the boundary `h = 0`, Definition 1's recursive equation
  `τ_{r+1} = min {t > τ_r | M_λ(g(t) - g(τ_r) + h s_r) = 0}` with
  `s_r = sign(g(τ_r) - g(τ_{r-1}))` triggers whenever `g` returns to `g(τ_r)` without reaching
  `g(τ_r) ± 2λ`, producing `s_{r+1} = sign(0) = 0 ∉ {1, -1}` and allowing `|M_H g(t)| > λ`
  (`moduloHysteresisOut_zero_hyst_counterexample`). Thus `0 < h < lam` is sharp for
  `moduloFoldList_sign_mem`, `moduloFoldList_sum_snd_eq_zero`, `abs_moduloHysteresisOut_le_of_ge`,
  and `abs_moduloHysteresisOut_le` under Definition 1's recursion.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology

/-! ### Section 1: Finiteness of Folds, Fold List, and Modulo-Hysteresis Output -/

private lemma exists_compact_abs_lt_of_isRealBandLimited {Ω ε : ℝ} {g : ℝ → ℝ}
    (hε : 0 < ε) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ t ∉ K, |g t| < ε := by
  have hmem : g ⁻¹' Set.Ioo (-ε) ε ∈ cocompact ℝ :=
    (hg.tendsto_cocompact_of_continuous hg_cont) (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp hmem
  exact ⟨K, hK, fun t ht ↦ abs_lt.mpr (hsub ht)⟩

private lemma exists_entire_ext_of_isRealBandLimited {Ω : ℝ} {g : ℝ → ℝ}
    (hΩ : 0 < Ω) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x : ℝ, F (x : ℂ) = (g x : ℂ) := by
  obtain ⟨F, hF_diff, hF_eq, _⟩ :=
    hg.toIsBandLimited.exists_entire_tight_exp_bound hΩ.le (Complex.continuous_ofReal.comp hg_cont)
      fun x ↦ by simpa using abs_le_supNorm hg_cont hg x
  exact ⟨F, hF_diff, hF_eq⟩

private lemma not_frequently_eq_of_isRealBandLimited {Ω : ℝ} {g : ℝ → ℝ}
    (hΩ : 0 < Ω) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    {c : ℝ} (hc : c ≠ 0) (τ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo τ (τ + δ), g t ≠ c := by
  by_contra h
  push Not at h
  obtain ⟨F, hF_diff, hF_eq⟩ := exists_entire_ext_of_isRealBandLimited hΩ hg_cont hg
  have hG_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ F z - (c : ℂ)) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (hF_diff.sub_const (c : ℂ))
  have hfreq : ∃ᶠ z in 𝓝[≠] (τ : ℂ), F z - (c : ℂ) = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    have hV' : Complex.ofReal ⁻¹' V ∈ 𝓝 τ :=
      (Complex.continuous_ofReal.continuousAt.preimage_mem_nhds hV)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV'
    obtain ⟨t, ht_mem, ht_eq⟩ := h ε hε
    have ht_dist : dist t τ < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_mem.1)]
      linarith [ht_mem.2]
    have ht_V : (t : ℂ) ∈ V := hball ht_dist
    have ht_ne : (t : ℂ) ≠ (τ : ℂ) := by
      exact_mod_cast ht_mem.1.ne'
    refine ⟨(t : ℂ), hVU ⟨ht_V, Set.mem_compl_singleton_iff.mpr ht_ne⟩, ?_⟩
    rw [hF_eq t, ht_eq, sub_self]
  have hzero := hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (τ : ℂ)) hfreq
  obtain ⟨K, hK, hK_lt⟩ := exists_compact_abs_lt_of_isRealBandLimited (abs_pos.mpr hc) hg_cont hg
  obtain ⟨B, hB⟩ := hK.bddAbove
  have hB1_out : B + 1 ∉ K := fun hm ↦ absurd (hB hm) (not_le.mpr (by linarith))
  have hlt_c := hK_lt (B + 1) hB1_out
  have heq_c : g (B + 1) = c := by
    have h0 : F ((B + 1 : ℝ) : ℂ) - (c : ℂ) = 0 := hzero (Set.mem_univ _)
    rw [hF_eq (B + 1), sub_eq_zero] at h0
    exact Complex.ofReal_injective h0
  rw [heq_c] at hlt_c
  exact (lt_self_iff_false |c|).mp hlt_c

private lemma finite_preimage_eq_Icc_of_isRealBandLimited {Ω : ℝ} {g : ℝ → ℝ}
    (hΩ : 0 < Ω) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    {t : ℝ | t ∈ Set.Icc a b ∧ g t = c}.Finite := by
  by_contra hinf
  have hS_inf : {t : ℝ | t ∈ Set.Icc a b ∧ g t = c}.Infinite := hinf
  obtain ⟨t₀, _, ht₀_acc⟩ := hS_inf.exists_accPt_of_subset_isCompact isCompact_Icc fun _ ht ↦ ht.1
  obtain ⟨F, hF_diff, hF_eq⟩ := exists_entire_ext_of_isRealBandLimited hΩ hg_cont hg
  have hG_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ F z - (c : ℂ)) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (hF_diff.sub_const (c : ℂ))
  have hfreq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), F z - (c : ℂ) = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    have hV' : Complex.ofReal ⁻¹' V ∈ 𝓝 t₀ :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds hV
    obtain ⟨t, ⟨htV, _, htc⟩, ht_ne⟩ := (accPt_iff_nhds.mp ht₀_acc) (Complex.ofReal ⁻¹' V) hV'
    refine ⟨(t : ℂ), hVU ⟨htV, Set.mem_compl_singleton_iff.mpr (by exact_mod_cast ht_ne)⟩, ?_⟩
    rw [hF_eq t, htc, sub_self]
  have hzero := hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (t₀ : ℂ)) hfreq
  obtain ⟨K, hK, hK_lt⟩ := exists_compact_abs_lt_of_isRealBandLimited (abs_pos.mpr hc) hg_cont hg
  obtain ⟨B, hB⟩ := hK.bddAbove
  have hlt_c := hK_lt (B + 1) fun hm ↦ absurd (hB hm) (not_le.mpr (by linarith))
  have heq_c : g (B + 1) = c := by
    have h0 : F ((B + 1 : ℝ) : ℂ) - (c : ℂ) = 0 := hzero (Set.mem_univ _)
    rw [hF_eq (B + 1), sub_eq_zero] at h0
    exact Complex.ofReal_injective h0
  rw [heq_c] at hlt_c
  exact (lt_self_iff_false |c|).mp hlt_c

private lemma isClosed_idealModulo_zero_of_h_eq_zero {lam : ℝ} (hlam : 0 < lam) :
    IsClosed {y : ℝ | idealModulo lam y = 0} := by
  have hpos : 0 < 2 * lam := by positivity
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, idealModulo_eq_zero_iff hlam, not_exists] at hy
  let k : ℤ := ⌊y / (2 * lam)⌋
  have hk_lt : (k : ℝ) < y / (2 * lam) :=
    lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hy k ((div_eq_iff hpos.ne').mp heq.symm)
  refine Filter.mem_of_superset
    (Ioo_mem_nhds ((lt_div_iff₀ hpos).mp hk_lt) ((div_lt_iff₀ hpos).mp (Int.lt_floor_add_one _)))
    fun z hz ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, idealModulo_eq_zero_iff hlam, not_exists]
  intro m hm
  have hmz1 : k < m :=
    Int.cast_lt.mp (lt_of_mul_lt_mul_right (hm ▸ hz.1 : (k : ℝ) * (2 * lam) < (m : ℝ) * (2 * lam))
      hpos.le)
  have hmz2 : m < k + 1 :=
    Int.cast_lt.mp (lt_of_mul_lt_mul_right
      (by push_cast; exact hm ▸ hz.2 : (m : ℝ) * (2 * lam) < ((k + 1 : ℤ) : ℝ) * (2 * lam))
      hpos.le)
  omega

private lemma sInf_nextFoldSet_mem_of_h_eq_zero {Ω lam : ℝ} {g : ℝ → ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    {τ s : ℝ} (hgτ : g τ ≠ 0) (hne : (nextFoldSet lam 0 g τ s).Nonempty) :
    sInf (nextFoldSet lam 0 g τ s) ∈ nextFoldSet lam 0 g τ s ∧
      ∀ t ∈ nextFoldSet lam 0 g τ s, sInf (nextFoldSet lam 0 g τ s) ≤ t := by
  obtain ⟨δ₁, hδ₁, hcont_ball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (2 * lam)
    (by positivity)
  obtain ⟨δ₂, hδ₂, hne_eq⟩ := not_frequently_eq_of_isRealBandLimited hΩ hg_cont hg hgτ τ
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  have hlb : ∀ t ∈ nextFoldSet lam 0 g τ s, τ + δ ≤ t := fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    have ht_gt : τ < t := (mem_nextFoldSet_iff.mp ht).1
    have ht_dist : dist t τ < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
      linarith [min_le_left δ₁ δ₂]
    have hg_diff : |g t - g τ| < 2 * lam := by
      simpa [Real.dist_eq] using hcont_ball ht_dist
    have hmod0 : idealModulo lam (g t - g τ) = 0 := by
      have h2 := (mem_nextFoldSet_iff.mp ht).2
      simp only [zero_mul, add_zero] at h2
      exact h2
    obtain ⟨m, hm⟩ := (idealModulo_eq_zero_iff hlam _).mp hmod0
    have hm_abs : |(m : ℝ)| * (2 * lam) < 2 * lam := by
      have h1 : |g t - g τ| = |(m : ℝ)| * (2 * lam) := by
        rw [hm, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)]
      linarith
    have hm_lt1 : |(m : ℝ)| < 1 :=
      lt_of_mul_lt_mul_right (by linarith : |(m : ℝ)| * (2 * lam) < 1 * (2 * lam))
        (by positivity)
    have hm_z : |m| < 1 := by exact_mod_cast hm_lt1
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp hm_z
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hm
    exact hne_eq t ⟨ht_gt, lt_of_lt_of_le hlt (by linarith [min_le_right δ₁ δ₂])⟩ hm
  have hτ_lt : τ < sInf (nextFoldSet lam 0 g τ s) := by
    linarith [le_csInf hne hlb]
  let B : Set ℝ := {t : ℝ | τ ≤ t ∧ idealModulo lam (g t - g τ + 0 * s) = 0}
  have hB_closed : IsClosed B :=
    isClosed_Ici.inter ((isClosed_idealModulo_zero_of_h_eq_zero hlam).preimage
      ((hg_cont.sub continuous_const).add continuous_const))
  have hbdd : BddBelow (nextFoldSet lam 0 g τ s) :=
    ⟨τ, fun _ ht ↦ (mem_nextFoldSet_iff.mp ht).1.le⟩
  have hmem_B : sInf (nextFoldSet lam 0 g τ s) ∈ B :=
    hB_closed.closure_subset
      (closure_mono (fun _ ht ↦
        (⟨(mem_nextFoldSet_iff.mp ht).1.le, (mem_nextFoldSet_iff.mp ht).2⟩ : _ ∈ B))
        (csInf_mem_closure hne hbdd))
  exact ⟨mem_nextFoldSet_iff.mpr ⟨hτ_lt, hmem_B.2⟩, fun t ht ↦ csInf_le hbdd ht⟩

private lemma moduloFoldChain_h_eq_zero_props {Ω lam : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) :
    ∀ {r : ℕ} {τ s : ℝ}, moduloFoldChain lam 0 g τ₀ r = some (τ, s) →
      τ₀ < τ ∧ ∃ k : ℤ, g τ = (2 * (k : ℝ) + 1) * lam
  | 0, _, _, heq => by
    classical
    rw [moduloFoldChain_zero] at heq
    split_ifs at heq with hne
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨(mem_firstFoldSet_iff.mp (sInf_firstFoldSet_mem hlam hg_cont hτ₀ hne).1).1, ?_⟩
    rcases (apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne).1 with hpos | hneg
    · exact ⟨0, by simp [hpos]⟩
    · exact ⟨-1, by push_cast; linarith⟩
  | r + 1, _, _, heq => by
    classical
    rw [moduloFoldChain_succ] at heq
    rcases hr : moduloFoldChain lam 0 g τ₀ r with _ | ⟨τ, s⟩
    · rw [hr] at heq; simp at heq
    · rw [hr] at heq; dsimp only at heq
      split_ifs at heq with hne
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      obtain ⟨hτ_gt, k, hk⟩ := moduloFoldChain_h_eq_zero_props hΩ hlam hg_cont hg hτ₀ hr
      have hgτ_ne : g τ ≠ 0 := by
        rw [hk]
        have hk2 : (2 * k + 1 : ℤ) ≠ 0 := by omega
        exact mul_ne_zero (by exact_mod_cast hk2) hlam.ne'
      have hmem := (sInf_nextFoldSet_mem_of_h_eq_zero hΩ hlam hg_cont hg hgτ_ne hne).1
      have hmod : idealModulo lam (g (sInf (nextFoldSet lam 0 g τ s)) - g τ) = 0 := by
        have h2 := (mem_nextFoldSet_iff.mp hmem).2
        simp only [zero_mul, add_zero] at h2
        exact h2
      obtain ⟨m, hm⟩ := (idealModulo_eq_zero_iff hlam _).mp hmod
      refine ⟨hτ_gt.trans (mem_nextFoldSet_iff.mp hmem).1, k + m, ?_⟩
      push_cast
      linarith

private lemma moduloFoldChain_h_eq_zero_step_lt {Ω lam : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) {r : ℕ} {τ₁ s₁ τ₂ s₂ : ℝ}
    (h1 : moduloFoldChain lam 0 g τ₀ r = some (τ₁, s₁))
    (h2 : moduloFoldChain lam 0 g τ₀ (r + 1) = some (τ₂, s₂)) :
    τ₁ < τ₂ := by
  classical
  rw [moduloFoldChain_succ, h1] at h2; dsimp only at h2
  split_ifs at h2 with hne
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, _⟩
  obtain ⟨_, k, hk⟩ := moduloFoldChain_h_eq_zero_props hΩ hlam hg_cont hg hτ₀ h1
  have hgτ₁_ne : g τ₁ ≠ 0 := by
    rw [hk]
    have hk2 : (2 * k + 1 : ℤ) ≠ 0 := by omega
    exact mul_ne_zero (by exact_mod_cast hk2) hlam.ne'
  exact (mem_nextFoldSet_iff.mp
    (sInf_nextFoldSet_mem_of_h_eq_zero hΩ hlam hg_cont hg hgτ₁_ne hne).1).1

/-- Any continuous `Ω`-band-limited real signal `g` with `0 < Ω`, `0 < lam`, `0 ≤ h < lam`, and
`|g τ₀| < lam` triggers at most finitely many modulo-hysteresis folds after `τ₀`. -/
theorem exists_moduloFoldChain_eq_none {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 ≤ h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · by_contra hall
    push Not at hall
    choose p hp using fun r : ℕ ↦ Option.ne_none_iff_exists'.mp (hall r)
    have hstrict : StrictMono (fun r : ℕ ↦ (p r).1) :=
      strictMono_nat_of_lt_succ fun r ↦
        moduloFoldChain_h_eq_zero_step_lt hΩ hlam hg_cont hg hτ₀ (hp r) (hp (r + 1))
    obtain ⟨K, hK, hK_lt⟩ := exists_compact_abs_lt_of_isRealBandLimited hlam hg_cont hg
    obtain ⟨B, hB⟩ := hK.bddAbove
    let N₀ : ℤ := ⌈supNorm g / lam⌉ + 1
    let S : Set ℝ :=
      ⋃ k ∈ Finset.Icc (-N₀) N₀,
        {t : ℝ | t ∈ Set.Icc τ₀ (max τ₀ B) ∧ g t = (2 * (k : ℝ) + 1) * lam}
    have hS_fin : S.Finite := by
      refine (Finset.finite_toSet _).biUnion fun k _ ↦ ?_
      have hc_ne : (2 * (k : ℝ) + 1) * lam ≠ 0 := by
        have hk2 : (2 * k + 1 : ℤ) ≠ 0 := by omega
        exact mul_ne_zero (by exact_mod_cast hk2) hlam.ne'
      exact finite_preimage_eq_Icc_of_isRealBandLimited hΩ hg_cont hg hc_ne τ₀ (max τ₀ B)
    have hmem_S : ∀ r : ℕ, (p r).1 ∈ S := fun r ↦ by
      obtain ⟨hτ_gt, k, hk⟩ := moduloFoldChain_h_eq_zero_props hΩ hlam hg_cont hg hτ₀ (hp r)
      have hge_lam : lam ≤ |g (p r).1| := by
        rw [hk, abs_mul, abs_of_pos hlam]
        have hk1 : (1 : ℤ) ≤ |2 * k + 1| := by
          rcases le_or_gt 0 (2 * k + 1) with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        have hk1_r : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by exact_mod_cast hk1
        nlinarith
      have hpr_le_B : (p r).1 ≤ B := by
        by_contra hgt
        push Not at hgt
        have hnotK : (p r).1 ∉ K := fun hm ↦ absurd (hB hm) (not_le.mpr hgt)
        linarith [hK_lt (p r).1 hnotK]
      have hbd_k : |(2 * (k : ℝ) + 1)| * lam ≤ supNorm g := by
        rw [← abs_of_pos hlam, ← abs_mul, ← hk]
        exact abs_le_supNorm hg_cont hg _
      have hk_le_ceil : |(2 * (k : ℝ) + 1)| ≤ (⌈supNorm g / lam⌉ : ℝ) := by
        have h1 : |(2 * (k : ℝ) + 1)| ≤ supNorm g / lam := (le_div_iff₀ hlam).mpr hbd_k
        exact h1.trans (Int.le_ceil _)
      have hk_z : |2 * k + 1| ≤ ⌈supNorm g / lam⌉ := by exact_mod_cast hk_le_ceil
      have hk_Icc : k ∈ Finset.Icc (-N₀) N₀ := by
        rw [Finset.mem_Icc]
        dsimp only [N₀]
        have hkz := abs_le.mp hk_z
        omega
      exact Set.mem_iUnion₂.mpr ⟨k, hk_Icc, ⟨hτ_gt.le, hpr_le_B.trans (le_max_right _ _)⟩, hk⟩
    have hinj : Function.Injective (fun r : ℕ ↦ (p r).1) := hstrict.injective
    have hrange_inf : (Set.range (fun r : ℕ ↦ (p r).1)).Infinite :=
      Set.infinite_range_of_injective hinj
    exact hrange_inf (hS_fin.subset (Set.range_subset_iff.mpr hmem_S))
  · by_contra hall
    push Not at hall
    choose p hp using fun r : ℕ ↦ Option.ne_none_iff_exists'.mp (hall r)
    have h0_eq := hp 0
    classical
    rw [moduloFoldChain_zero] at h0_eq
    split_ifs at h0_eq with hne0
    simp only [Option.some.injEq] at h0_eq
    have hg1_cases := (apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0).1
    have hsup_pos : 0 < supNorm g := supNorm_pos_of_ne_zero hg_cont hg
      ⟨sInf (firstFoldSet lam g τ₀), by rcases hg1_cases with h1 | h1 <;> linarith⟩
    let d : ℝ := hStar lam h / (Ω * supNorm g)
    have hd_pos : 0 < d := div_pos (hStar_pos hh_pos hh_lt) (mul_pos hΩ hsup_pos)
    have hstep : ∀ r : ℕ, d ≤ (p (r + 1)).1 - (p r).1 := fun r ↦
      moduloFoldChain_separation hΩ hlam hh_pos.le hh_lt hg_cont hg hτ₀
        (by rw [hp r]) (by rw [hp (r + 1)])
    have hlin : ∀ r : ℕ, (p 0).1 + (r : ℝ) * d ≤ (p r).1 := fun r ↦ by
      induction r with
      | zero => simp
      | succ m ih => have hs := hstep m; push_cast; linarith
    have hhstar_pos : 0 < hStar lam h := hStar_pos hh_pos hh_lt
    obtain ⟨K, hK, hK_lt⟩ :=
      exists_compact_abs_lt_of_isRealBandLimited (div_pos hhstar_pos (by norm_num : (0 : ℝ) < 3))
        hg_cont hg
    obtain ⟨M, hM⟩ := hK.bddAbove
    obtain ⟨r, hr⟩ := exists_nat_gt ((M + 1 - (p 0).1) / d)
    have hpr_gt : M < (p r).1 := by
      have hmul : M + 1 - (p 0).1 < (r : ℝ) * d := (div_lt_iff₀ hd_pos).mp hr
      linarith [hlin r]
    have habs_r : |g (p r).1| < hStar lam h / 3 :=
      hK_lt _ fun hm ↦ absurd (hM hm) (not_le.mpr hpr_gt)
    have habs_r1 : |g (p (r + 1)).1| < hStar lam h / 3 :=
      hK_lt _ fun hm ↦ absurd (hM hm) (not_le.mpr (by linarith [hstep r]))
    have hr1_eq := hp (r + 1)
    rw [moduloFoldChain_succ, hp r] at hr1_eq
    dsimp only at hr1_eq
    split_ifs at hr1_eq with hne_r
    simp only [Option.some.injEq] at hr1_eq
    obtain ⟨_, hs_r⟩ := moduloFoldChain_sign_mem hlam hh_pos hh_lt hg_cont hτ₀ (by rw [hp r])
    have hjump := (sub_sInf_nextFoldSet_cases hlam hh_pos hh_lt hg_cont hs_r hne_r).2.2
    have hp_fst : (p (r + 1)).1 = sInf (nextFoldSet lam h g (p r).1 (p r).2) := by rw [← hr1_eq]
    rw [← hp_fst] at hjump
    have htri : |g (p (r + 1)).1 - g (p r).1| ≤ |g (p (r + 1)).1| + |g (p r).1| := abs_sub _ _
    linarith

/-- Total number of modulo-hysteresis folds after `τ₀`, defined as the first index `R` where
`moduloFoldChain lam h g τ₀ R = none` when finite (and `0` otherwise). -/
def moduloFoldCount (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) : ℕ := by
  classical
  exact if hex : ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none then Nat.find hex else 0

/-- Definitional unfolding of `moduloFoldCount`. -/
theorem moduloFoldCount_def (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    moduloFoldCount lam h g τ₀ =
      by
        classical
        exact if hex : ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none then Nat.find hex else 0 := by
  rfl

/-- Evaluation formula for `moduloFoldCount`. -/
@[grind =]
theorem moduloFoldCount_apply (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    moduloFoldCount lam h g τ₀ =
      by
        classical
        exact if hex : ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none then Nat.find hex else 0 := by
  rfl

/-- Finite ordered list of `(τ_r, s_r)` fold-time and sign pairs extracted from
`moduloFoldChain lam h g τ₀` up to `moduloFoldCount lam h g τ₀`. -/
def moduloFoldList (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) : List (ℝ × ℝ) :=
  (List.range (moduloFoldCount lam h g τ₀)).filterMap (moduloFoldChain lam h g τ₀)

/-- Definitional unfolding of `moduloFoldList`. -/
theorem moduloFoldList_def (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    moduloFoldList lam h g τ₀ =
      (List.range (moduloFoldCount lam h g τ₀)).filterMap (moduloFoldChain lam h g τ₀) := by
  rfl

/-- Evaluation formula for `moduloFoldList`. -/
@[grind =]
theorem moduloFoldList_apply (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    moduloFoldList lam h g τ₀ =
      (List.range (moduloFoldCount lam h g τ₀)).filterMap (moduloFoldChain lam h g τ₀) := by
  rfl

/-- Modulo-hysteresis piecewise-constant fold residual `ε_g(t)` associated with `g` and `τ₀`. -/
def moduloResidual (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) : ℝ :=
  foldResidual lam h (moduloFoldList lam h g τ₀) t

/-- Definitional unfolding of `moduloResidual`. -/
theorem moduloResidual_def (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) :
    moduloResidual lam h g τ₀ t = foldResidual lam h (moduloFoldList lam h g τ₀) t := by rfl

/-- Evaluation formula for `moduloResidual`. -/
@[grind =]
theorem moduloResidual_apply (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) :
    moduloResidual lam h g τ₀ t = foldResidual lam h (moduloFoldList lam h g τ₀) t := by rfl

/-- Analog modulo-hysteresis output `x(t) = g(t) - ε_g(t)` (`eq:zt`, `eq:expanded_z`). -/
def moduloHysteresisOut (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) : ℝ :=
  g t - moduloResidual lam h g τ₀ t

/-- Definitional unfolding of `moduloHysteresisOut`. -/
theorem moduloHysteresisOut_def (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) :
    moduloHysteresisOut lam h g τ₀ t = g t - moduloResidual lam h g τ₀ t := by rfl

/-- Evaluation formula for `moduloHysteresisOut`. -/
@[grind =]
theorem moduloHysteresisOut_apply (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) :
    moduloHysteresisOut lam h g τ₀ t = g t - moduloResidual lam h g τ₀ t := by rfl

private lemma filterMap_range_eq_of_forall_some {α : Type*} {c : ℕ → Option α} {K : ℕ}
    (hc : ∀ r < K, ∃ x : α, c r = some x) :
    ((List.range K).filterMap c).length = K ∧
      ∀ (r : ℕ) (hr : r < ((List.range K).filterMap c).length),
        c r = some (((List.range K).filterMap c)[r]) := by
  induction K with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih fun r hr ↦ hc r (Nat.lt_succ_of_lt hr)
    obtain ⟨xm, hxm⟩ := hc m (Nat.lt_succ_self m)
    have hfm : (List.range (m + 1)).filterMap c = (List.range m).filterMap c ++ [xm] := by
      rw [List.range_succ, List.filterMap_append]; simp [hxm]
    refine ⟨by rw [hfm, List.length_append, hlen]; simp, ?_⟩
    intro r hr
    have hr_lt : r < m + 1 := by rw [hfm, List.length_append, hlen] at hr; simpa using hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hlt | rfl
    · have hlt' : r < ((List.range m).filterMap c).length := hlen.symm ▸ hlt
      simp only [hfm, List.getElem_append_left hlt']
      exact hget r hlt'
    · have hlen1 : r < (((List.range r).filterMap c) ++ [xm]).length := by
        rw [List.length_append, hlen]; simp
      have hfm_elem :
          ((List.range (r + 1)).filterMap c)[r] =
            (((List.range r).filterMap c) ++ [xm])[r]'hlen1 := by
        simp only [hfm]
      rw [hfm_elem]; simp [hlen, hxm]

/-- Extraction specification for `moduloFoldList lam h g τ₀` when `moduloFoldChain` terminates:
its length equals `moduloFoldCount`, the chain vanishes at that length, and every index matches.
-/
theorem moduloFoldList_spec {lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hex : ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none) :
    (moduloFoldList lam h g τ₀).length = moduloFoldCount lam h g τ₀ ∧
      moduloFoldChain lam h g τ₀ (moduloFoldCount lam h g τ₀) = none ∧
      ∀ (r : ℕ) (hr : r < (moduloFoldList lam h g τ₀).length),
        moduloFoldChain lam h g τ₀ r = some ((moduloFoldList lam h g τ₀)[r]) := by
  classical
  have hcnt : moduloFoldCount lam h g τ₀ = Nat.find hex := by
    rw [moduloFoldCount_def]; split_ifs; rfl
  have hsome : ∀ r < moduloFoldCount lam h g τ₀,
      ∃ p : ℝ × ℝ, moduloFoldChain lam h g τ₀ r = some p := fun r hr ↦
    Option.ne_none_iff_exists'.mp (Nat.find_min hex (hcnt ▸ hr))
  obtain ⟨hlen, hget⟩ := filterMap_range_eq_of_forall_some hsome
  exact ⟨hlen, hcnt ▸ Nat.find_spec hex, hget⟩

/-! ### Section 2: Ordering, Jump Structure, Range Bounds, and Zero-Sum Sign Balance -/

/-- Every fold time in `moduloFoldList lam h g τ₀` strictly exceeds `τ₀` (`0 ≤ h < lam`). -/
theorem moduloFoldList_gt_tauZero {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 ≤ h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∀ p ∈ moduloFoldList lam h g τ₀, τ₀ < p.1 := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · exact (moduloFoldChain_h_eq_zero_props hΩ hlam hg_cont hg hτ₀ (hget r hr)).1
  · exact (moduloFoldChain_sign_mem hlam hh_pos hh_lt hg_cont hτ₀ (hget r hr)).1

/-- Every fold sign in `moduloFoldList lam h g τ₀` belongs to `{1, -1}` (`0 < h < lam`). -/
theorem moduloFoldList_sign_mem {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∀ p ∈ moduloFoldList lam h g τ₀, p.2 ∈ ({1, -1} : Set ℝ) := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh.le hh_lt hg_cont hg hτ₀)
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
  exact (moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ (hget r hr)).2

/-- Fold times in `moduloFoldList lam h g τ₀` are strictly increasing (`0 ≤ h < lam`). -/
theorem moduloFoldList_pairwise_lt {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 ≤ h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    (moduloFoldList lam h g τ₀).Pairwise fun p q ↦ p.1 < q.1 := by
  set folds := moduloFoldList lam h g τ₀
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  have hstep : ∀ (r : ℕ) (hr : r + 1 < folds.length), (folds[r]).1 < (folds[r + 1]).1 := by
    intro r hr
    have hc_r := hget r (Nat.lt_of_succ_lt hr)
    have hc_r1 := hget (r + 1) hr
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · exact moduloFoldChain_h_eq_zero_step_lt hΩ hlam hg_cont hg hτ₀ hc_r hc_r1
    · classical
      rw [moduloFoldChain_succ, hc_r] at hc_r1; dsimp only at hc_r1
      split_ifs at hc_r1 with hne
      simp only [Option.some.injEq] at hc_r1
      obtain ⟨_, hs_r⟩ := moduloFoldChain_sign_mem hlam hh_pos hh_lt hg_cont hτ₀ hc_r
      have hnext_eq :
          (folds[r + 1]).1 = sInf (nextFoldSet lam h g (folds[r]).1 (folds[r]).2) := by
        rw [← hc_r1]
      rw [hnext_eq]
      exact (mem_nextFoldSet_iff.mp (sInf_nextFoldSet_mem hlam hh_pos hh_lt hg_cont hs_r hne).1).1
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  clear hij
  induction k generalizing i with
  | zero => exact hstep i hj
  | succ m ih =>
    have hm : i + m + 1 < folds.length := by omega
    exact (ih i (by omega) hm).trans (by simpa [Nat.add_assoc] using hstep (i + m + 1) hj)

/-- **Minimum Separation between Folds on `moduloFoldList`** (`lem:separation`, `eq:deltatau`):
consecutive fold times in `moduloFoldList lam h g τ₀` (`0 ≤ h < lam`) are separated by at least
`hStar lam h / (Ω * supNorm g)`. -/
theorem moduloFoldList_separation {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 ≤ h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    {r : ℕ} (hr : r + 1 < (moduloFoldList lam h g τ₀).length) :
    hStar lam h / (Ω * supNorm g) ≤
      ((moduloFoldList lam h g τ₀)[r + 1]).1 - ((moduloFoldList lam h g τ₀)[r]).1 := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  exact moduloFoldChain_separation hΩ hlam hh hh_lt hg_cont hg hτ₀
    (hget r (Nat.lt_of_succ_lt hr)) (hget (r + 1) hr)

/-- Exact amplitude-excursion and sign-transition dichotomy between consecutive folds in
`moduloFoldList lam h g τ₀`. -/
theorem moduloFoldList_jump_cases {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    {r : ℕ} (hr : r + 1 < (moduloFoldList lam h g τ₀).length) :
    let folds := moduloFoldList lam h g τ₀
    (g (folds[r + 1]).1 - g (folds[r]).1 = -(folds[r]).2 * h ∧
        (folds[r + 1]).2 = -(folds[r]).2) ∨
      (g (folds[r + 1]).1 - g (folds[r]).1 = (folds[r]).2 * (2 * lam - h) ∧
        (folds[r + 1]).2 = (folds[r]).2) := by
  intro folds
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh.le hh_lt hg_cont hg hτ₀)
  have hc_r := hget r (Nat.lt_of_succ_lt hr)
  have hc_r1 := hget (r + 1) hr
  obtain ⟨_, hs_r⟩ := moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ hc_r
  classical
  rw [moduloFoldChain_succ, hc_r] at hc_r1; dsimp only at hc_r1
  split_ifs at hc_r1 with hne
  simp only [Option.some.injEq] at hc_r1
  have h1 : (folds[r + 1]).1 = sInf (nextFoldSet lam h g (folds[r]).1 (folds[r]).2) := by
    rw [← hc_r1]
  have h2 : (folds[r + 1]).2 = realSign (g (folds[r + 1]).1 - g (folds[r]).1) := by
    conv_lhs => rw [← hc_r1]
    rw [h1]
  rw [h2, h1]
  exact (sub_sInf_nextFoldSet_cases hlam hh hh_lt hg_cont hs_r hne).1

/-- At every fold `(τ, s) ∈ moduloFoldList lam h g τ₀`, the signed derivative `s * deriv g τ` is
nonnegative (`g` crosses the active threshold in direction `s`). -/
theorem moduloFoldList_deriv_sign_nonneg {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∀ p ∈ moduloFoldList lam h g τ₀, 0 ≤ p.2 * deriv g p.1 := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh.le hh_lt hg_cont hg hτ₀)
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
  set folds := moduloFoldList lam h g τ₀
  have hleft : ∃ a < (folds[r]).1,
      ∀ t ∈ Set.Ioo a (folds[r]).1, (folds[r]).2 * (g t - g (folds[r]).1) ≤ 0 := by
    rcases r with _ | m
    · have hc0 := hget 0 hr
      classical
      rw [moduloFoldChain_zero] at hc0
      split_ifs at hc0 with hne0
      simp only [Option.some.injEq] at hc0
      have hmem0 := (sInf_firstFoldSet_mem hlam hg_cont hτ₀ hne0).1
      obtain ⟨_, hs0, hg0⟩ := apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0
      have h1 : (folds[0]).1 = sInf (firstFoldSet lam g τ₀) := by rw [← hc0]
      have h2 : (folds[0]).2 = realSign (g (sInf (firstFoldSet lam g τ₀)) - g τ₀) := by rw [← hc0]
      refine ⟨τ₀, h1 ▸ (mem_firstFoldSet_iff.mp hmem0).1, fun t ht ↦ ?_⟩
      rw [h1] at ht ⊢; rw [h2]
      have hbd := abs_lt.mp
        (abs_lt_of_mem_Ico_sInf_firstFoldSet hlam hg_cont hτ₀ hne0 ⟨ht.1.le, ht.2⟩)
      rcases hs0 with hs_pos | hs_neg
      · rw [hs_pos] at hg0 ⊢; linarith
      · rw [Set.mem_singleton_iff] at hs_neg; rw [hs_neg] at hg0 ⊢; linarith
    · have hc_m := hget m (Nat.lt_of_succ_lt hr)
      have hc_m1 := hget (m + 1) hr
      obtain ⟨_, hs_m⟩ := moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ hc_m
      classical
      rw [moduloFoldChain_succ, hc_m] at hc_m1; dsimp only at hc_m1
      split_ifs at hc_m1 with hne
      simp only [Option.some.injEq] at hc_m1
      have h1 : (folds[m + 1]).1 = sInf (nextFoldSet lam h g (folds[m]).1 (folds[m]).2) := by
        rw [← hc_m1]
      have hgt := (mem_nextFoldSet_iff.mp (sInf_nextFoldSet_mem hlam hh hh_lt hg_cont hs_m hne).1).1
      have hj := moduloFoldList_jump_cases hΩ hlam hh hh_lt hg_cont hg hτ₀ hr
      refine ⟨(folds[m]).1, h1 ▸ hgt, fun t ht ↦ ?_⟩
      have hbd := abs_lt.mp
        (abs_shifted_lt_of_mem_Ico_sInf_nextFoldSet hlam hh hh_lt hg_cont hs_m hne
          ⟨ht.1.le, h1 ▸ ht.2⟩)
      have hdiff_s : (folds[m]).2 = 1 ∨ (folds[m]).2 = -1 := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hs_m
      rcases hj with ⟨hdiff, hs_next⟩ | ⟨hdiff, hs_next⟩
      · change (folds[m + 1]).2 = -(folds[m]).2 at hs_next
        change g (folds[m + 1]).1 - g (folds[m]).1 = -(folds[m]).2 * h at hdiff
        rw [hs_next]
        rcases hdiff_s with hs1 | hs1 <;>
          [simp only [List.get_eq_getElem, hs1] at hdiff hbd;
           simp only [List.get_eq_getElem, hs1] at hdiff hbd] <;>
          (rw [hs1]; linarith [hbd.1, hbd.2, hdiff])
      · change (folds[m + 1]).2 = (folds[m]).2 at hs_next
        change g (folds[m + 1]).1 - g (folds[m]).1 = (folds[m]).2 * (2 * lam - h) at hdiff
        rw [hs_next]
        rcases hdiff_s with hs1 | hs1 <;>
          [simp only [List.get_eq_getElem, hs1] at hdiff hbd;
           simp only [List.get_eq_getElem, hs1] at hdiff hbd] <;>
          (rw [hs1]; linarith [hbd.1, hbd.2, hdiff])
  obtain ⟨a, ha_lt, ha_le⟩ := hleft
  set τ := (folds[r]).1; set s := (folds[r]).2
  have hdiff_g := (hg.contDiff_of_continuous hg_cont 1).differentiable one_ne_zero
  have hhas : HasDerivAt (fun u ↦ s * g u) (s * deriv g τ) τ :=
    hdiff_g.differentiableAt.hasDerivAt.const_mul s
  let u : ℕ → ℝ := fun n ↦ τ - (τ - a) / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo a τ := fun n ↦ by
    have hpos : 0 < τ - a := sub_pos.mpr ha_lt
    have hdiv_pos : 0 < (τ - a) / ((n : ℝ) + 2) := div_pos hpos (by positivity)
    have hdiv_lt : (τ - a) / ((n : ℝ) + 2) < τ - a :=
      div_lt_self hpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hu_tendsto : Tendsto u atTop (𝓝[{x : ℝ | x ≠ τ}] τ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ (hu_mem n).2.ne⟩
    have hzero : Tendsto (fun n : ℕ ↦ (τ - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.sub hzero
  refine ge_of_tendsto' ((hasDerivAt_iff_tendsto_slope.mp hhas).comp hu_tendsto) fun n ↦ ?_
  dsimp only [Function.comp_def]; rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [ha_le (u n) (hu_mem n)]) (sub_neg.mpr (hu_mem n).2).le

/-- Whenever at least one fold occurs (`moduloFoldList lam h g τ₀ ≠ []`, `0 ≤ h < lam`),
`lam ≤ supNorm g`. -/
theorem supNorm_ge_lam_of_moduloFoldList_ne_nil {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 ≤ h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    (hne_nil : moduloFoldList lam h g τ₀ ≠ []) :
    lam ≤ supNorm g := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  have hc0 := hget 0 (List.length_pos_iff.mpr hne_nil)
  classical
  rw [moduloFoldChain_zero] at hc0
  split_ifs at hc0 with hne0
  have hg1 := (apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0).1
  have habs : |g (sInf (firstFoldSet lam g τ₀))| = lam := by
    rcases hg1 with h1 | h1 <;> rw [h1]
    · exact abs_of_pos hlam
    · rw [abs_neg, abs_of_pos hlam]
  exact habs ▸ abs_le_supNorm hg_cont hg _

private lemma foldResidual_eq_sum_filter {lam h : ℝ} (folds : List (ℝ × ℝ)) (t : ℝ) :
    foldResidual lam h folds t =
      2 * lambdaH lam h * ((folds.filter fun p ↦ decide (p.1 ≤ t)).map Prod.snd).sum := by
  rw [foldResidual_def]; congr 1
  induction folds with
  | nil => simp
  | cons p fs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hp : p.1 ≤ t <;> simp [hp, ih]

private lemma foldResidual_take_eq {lam h : ℝ} {folds : List (ℝ × ℝ)} (k : ℕ) {t : ℝ}
    (hlt : ∀ (j : ℕ) (hj : j < folds.length), k ≤ j → t < (folds[j]).1)
    (hge : ∀ (j : ℕ) (hj : j < folds.length), j < k → (folds[j]).1 ≤ t) :
    foldResidual lam h folds t =
      2 * lambdaH lam h * ((folds.take k).map Prod.snd).sum := by
  rw [foldResidual_eq_sum_filter]; congr 2
  induction folds generalizing k with
  | nil => simp
  | cons p fs ih =>
    rcases k with _ | k'
    · have hp_lt : t < p.1 := hlt 0 (by simp) (Nat.zero_le 0)
      have hfs := ih 0
        (fun j hj _ ↦ hlt (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.zero_le _))
        (fun j _ hlt0 ↦ absurd hlt0 (Nat.not_lt_zero j))
      simp [not_le.mpr hp_lt]; simpa using hfs
    · have hp_le : p.1 ≤ t := hge 0 (by simp) (Nat.zero_lt_succ k')
      have htail_lt : ∀ (j : ℕ) (hj : j < fs.length), k' ≤ j → t < (fs[j]).1 := fun j hj hkj ↦
        hlt (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.succ_le_succ hkj)
      have htail_ge : ∀ (j : ℕ) (hj : j < fs.length), j < k' → (fs[j]).1 ≤ t := fun j hj hjk ↦
        hge (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjk)
      simp [hp_le, ih k' htail_lt htail_ge]

private lemma moduloFoldList_state_at_step {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∀ (r : ℕ) (hr : r < (moduloFoldList lam h g τ₀).length),
      let folds := moduloFoldList lam h g τ₀
      let S := ((folds.take (r + 1)).map Prod.snd).sum
      g (folds[r]).1 - 2 * lambdaH lam h * S = -(folds[r]).2 * (lam - h) := by
  set folds := moduloFoldList lam h g τ₀
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh.le hh_lt hg_cont hg hτ₀)
  intro r
  induction r with
  | zero =>
    intro hr
    have hc0 := hget 0 hr
    classical
    rw [moduloFoldChain_zero] at hc0
    split_ifs at hc0 with hne0
    simp only [Option.some.injEq] at hc0
    obtain ⟨_, _, hg0⟩ := apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0
    have hfst : (folds[0]).1 = sInf (firstFoldSet lam g τ₀) := by rw [← hc0]
    have hsnd : (folds[0]).2 = realSign (g (sInf (firstFoldSet lam g τ₀)) - g τ₀) := by rw [← hc0]
    have htake1 : folds.take 1 = [folds[0]] := by simpa using List.take_succ_eq_append_getElem hr
    dsimp only; rw [htake1, List.map_singleton, List.sum_singleton, two_mul_lambdaH, hfst, hsnd]
    conv_lhs => arg 1; rw [hg0]
    ring
  | succ m ih =>
    intro hr
    have ihm := ih (Nat.lt_of_succ_lt hr); dsimp only at ihm
    have hj := moduloFoldList_jump_cases hΩ hlam hh hh_lt hg_cont hg hτ₀ hr
    dsimp only at hj
    have htake : folds.take (m + 2) = folds.take (m + 1) ++ [folds[m + 1]] :=
      List.take_succ_eq_append_getElem hr
    dsimp only; rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hsub := two_mul_lambdaH lam h
    rcases hj with ⟨hdiff, hs_next⟩ | ⟨hdiff, hs_next⟩
    · change (folds[m + 1]).2 = -(folds[m]).2 at hs_next
      change g (folds[m + 1]).1 - g (folds[m]).1 = -(folds[m]).2 * h at hdiff
      rw [hs_next, mul_add]
      have hlhs : 2 * lambdaH lam h * -(folds[m]).2 = -(2 * lam - h) * (folds[m]).2 := by
        rw [hsub]; ring
      linarith
    · change (folds[m + 1]).2 = (folds[m]).2 at hs_next
      change g (folds[m + 1]).1 - g (folds[m]).1 = (folds[m]).2 * (2 * lam - h) at hdiff
      rw [hs_next, mul_add]
      have hlhs : 2 * lambdaH lam h * (folds[m]).2 = (2 * lam - h) * (folds[m]).2 := by
        rw [hsub]
      linarith

/-- For every `t ≥ τ₀` (`0 < h < lam`), the modulo-hysteresis output satisfies
`|moduloHysteresisOut lam h g τ₀ t| ≤ lam`. -/
theorem abs_moduloHysteresisOut_le_of_ge {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    {t : ℝ} (ht : τ₀ ≤ t) :
    |moduloHysteresisOut lam h g τ₀ t| ≤ lam := by
  classical
  set folds := moduloFoldList lam h g τ₀
  obtain ⟨hlen, hnone, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh.le hh_lt hg_cont hg hτ₀)
  have hpw := moduloFoldList_pairwise_lt hΩ hlam hh.le hh_lt hg_cont hg hτ₀
  let idxSet : Set ℕ := {j : ℕ | ∃ hj : j < folds.length, (folds[j]).1 ≤ t}
  by_cases hne_idx : idxSet.Nonempty
  · have hbdd : BddAbove idxSet := ⟨folds.length, fun _ hj ↦ hj.1.le⟩
    let r : ℕ := sSup idxSet
    obtain ⟨hr, hr_le⟩ := Nat.sSup_mem hne_idx hbdd
    have hlt_tail : ∀ (j : ℕ) (hj : j < folds.length), r + 1 ≤ j → t < (folds[j]).1 := by
      intro j hj hge; by_contra hnot; push Not at hnot
      have hle_r : j ≤ r := le_csSup hbdd ⟨hj, hnot⟩; omega
    have hge_head : ∀ (j : ℕ) (hj : j < folds.length), j < r + 1 → (folds[j]).1 ≤ t := by
      intro j hj hjk
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt_r
      · exact hr_le
      · exact ((List.pairwise_iff_getElem.mp hpw) j r hj hr hlt_r).le.trans hr_le
    have hres : moduloResidual lam h g τ₀ t =
        2 * lambdaH lam h * ((folds.take (r + 1)).map Prod.snd).sum := by
      rw [moduloResidual_def]; exact foldResidual_take_eq (r + 1) hlt_tail hge_head
    have hstate := moduloFoldList_state_at_step hΩ hlam hh hh_lt hg_cont hg hτ₀ r hr
    dsimp only at hstate
    have hc_r := hget r hr
    obtain ⟨_, hs_r⟩ := moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ hc_r
    have hno_next : ∀ u ∈ Set.Ioc (folds[r]).1 t,
        u ∉ nextFoldSet lam h g (folds[r]).1 (folds[r]).2 := by
      intro u hu hfold
      have hsInf_le : sInf (nextFoldSet lam h g (folds[r]).1 (folds[r]).2) ≤ t :=
        ((sInf_nextFoldSet_mem hlam hh hh_lt hg_cont hs_r ⟨u, hfold⟩).2 u hfold).trans hu.2
      by_cases hlast : r + 1 < folds.length
      · have hc_r1 := hget (r + 1) hlast
        rw [moduloFoldChain_succ, hc_r] at hc_r1; dsimp only at hc_r1
        split_ifs at hc_r1 with hne_next'
        simp only [Option.some.injEq] at hc_r1
        have hr1_le : (folds[r + 1]).1 ≤ t :=
          (show (folds[r + 1]).1 = sInf (nextFoldSet lam h g (folds[r]).1 (folds[r]).2) by
            rw [← hc_r1]) ▸ hsInf_le
        exact not_lt.mpr hr1_le (hlt_tail (r + 1) hlast le_rfl)
      · have hr1_eq : r + 1 = moduloFoldCount lam h g τ₀ := by
          have h1 : folds.length = moduloFoldCount lam h g τ₀ := hlen
          omega
        have hc_end := hnone; rw [← hr1_eq] at hc_end
        rw [moduloFoldChain_succ, hc_r] at hc_end; dsimp only at hc_end
        split_ifs at hc_end with hne_next'
        exact absurd ⟨u, hfold⟩ hne_next'
    have hshift := abs_shifted_lt_of_not_mem_nextFoldSet hlam hh hh_lt hg_cont hs_r hr_le hno_next
    have hout : moduloHysteresisOut lam h g τ₀ t =
        (g t - g (folds[r]).1 + h * (folds[r]).2 - (folds[r]).2 * lam) +
          (g (folds[r]).1 - 2 * lambdaH lam h * ((folds.take (r + 1)).map Prod.snd).sum +
            (folds[r]).2 * (lam - h)) := by
      rw [moduloHysteresisOut_def, hres, two_mul_lambdaH]; ring
    have hzero :
        g (folds[r]).1 - 2 * lambdaH lam h * ((folds.take (r + 1)).map Prod.snd).sum +
            (folds[r]).2 * (lam - h) = 0 := by
      change g (moduloFoldList lam h g τ₀)[r].1 - 2 * lambdaH lam h *
          ((List.map Prod.snd ((moduloFoldList lam h g τ₀).take (r + 1))).sum) +
          (moduloFoldList lam h g τ₀)[r].2 * (lam - h) = 0
      linarith [hstate]
    rw [hout, hzero, add_zero]; exact hshift.le
  · have hlt_all : ∀ (j : ℕ) (hj : j < folds.length), 0 ≤ j → t < (folds[j]).1 := fun j hj _ ↦ by
      by_contra hnot; push Not at hnot; exact hne_idx ⟨j, hj, hnot⟩
    have hres0 : moduloResidual lam h g τ₀ t = 0 := by
      rw [moduloResidual_def, foldResidual_take_eq 0 hlt_all
        (fun j _ hlt0 ↦ absurd hlt0 (Nat.not_lt_zero j))]; simp
    have hno_first : ∀ u ∈ Set.Ioc τ₀ t, u ∉ firstFoldSet lam g τ₀ := fun u hu hfold ↦ by
      have hsInf_le : sInf (firstFoldSet lam g τ₀) ≤ t :=
        ((sInf_firstFoldSet_mem hlam hg_cont hτ₀ ⟨u, hfold⟩).2 u hfold).trans hu.2
      by_cases hpos : 0 < folds.length
      · have hc0 := hget 0 hpos
        rw [moduloFoldChain_zero] at hc0; split_ifs at hc0
        simp only [Option.some.injEq] at hc0
        have h0_le : (folds[0]).1 ≤ t :=
          (show (folds[0]).1 = sInf (firstFoldSet lam g τ₀) by rw [← hc0]) ▸ hsInf_le
        exact not_lt.mpr h0_le (hlt_all 0 hpos (Nat.zero_le 0))
      · have hcnt0 : moduloFoldCount lam h g τ₀ = 0 := by
          have h1 : folds.length = moduloFoldCount lam h g τ₀ := hlen
          omega
        have hc0 := hnone; rw [hcnt0] at hc0
        rw [moduloFoldChain_zero] at hc0; split_ifs at hc0 with hne_first
        exact absurd ⟨u, hfold⟩ hne_first
    rw [moduloHysteresisOut_def, hres0, sub_zero]
    exact (abs_lt_of_not_mem_firstFoldSet hlam hg_cont hτ₀ ht hno_first).le

/-- Global uniform bound `|moduloHysteresisOut lam h g τ₀ t| ≤ lam` (`0 < h < lam`) for all
`t : ℝ`, provided `|g t| ≤ lam` for all `t ≤ τ₀`. -/
theorem abs_moduloHysteresisOut_le {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    (hpre : ∀ t ≤ τ₀, |g t| ≤ lam) (t : ℝ) :
    |moduloHysteresisOut lam h g τ₀ t| ≤ lam := by
  by_cases ht : τ₀ ≤ t
  · exact abs_moduloHysteresisOut_le_of_ge hΩ hlam hh hh_lt hg_cont hg hτ₀ ht
  · push Not at ht
    have hgt := moduloFoldList_gt_tauZero hΩ hlam hh.le hh_lt hg_cont hg hτ₀
    have hres0 : moduloResidual lam h g τ₀ t = 0 := by
      rw [moduloResidual_def, foldResidual_def]
      have hsum0 : ((moduloFoldList lam h g τ₀).map fun p ↦
          p.2 * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) t).sum = 0 := by
        apply List.sum_eq_zero
        rintro x hx; rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
        have hnot : t ∉ Set.Ici p.1 := not_le.mpr (ht.trans (hgt p hp))
        simp [Set.indicator_of_notMem hnot]
      rw [hsum0, mul_zero]
    rw [moduloHysteresisOut_def, hres0, sub_zero]; exact hpre t ht.le

/-- Any continuous `Ω`-band-limited real signal `g` satisfies `|g t| < lam` for all sufficiently
negative `t ≤ τ₀` (`τ₀ ≤ 0`). -/
theorem exists_tauZero_forall_le_abs_lt {Ω lam : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) :
    ∃ τ₀ : ℝ, τ₀ ≤ 0 ∧ ∀ t ≤ τ₀, |g t| < lam := by
  obtain ⟨K, hK, hK_lt⟩ := exists_compact_abs_lt_of_isRealBandLimited hlam hg_cont hg
  obtain ⟨m, hm⟩ := hK.bddBelow
  refine ⟨min 0 (m - 1), min_le_left 0 (m - 1), fun t ht ↦ hK_lt t fun htK ↦ ?_⟩
  have h1 : m ≤ t := hm htK
  have h2 : t ≤ m - 1 := ht.trans (min_le_right 0 (m - 1))
  linarith

/-- Backwards compatibility: if `|g t| < lam` for all `t ≥ τ₀` (`0 ≤ h < lam`), then no folds occur
(`moduloFoldList lam h g τ₀ = []`). -/
theorem moduloFoldList_eq_nil_of_abs_lt {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 ≤ h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hsub : ∀ t ≥ τ₀, |g t| < lam) :
    moduloFoldList lam h g τ₀ = [] := by
  classical
  have hτ₀ : |g τ₀| < lam := hsub τ₀ le_rfl
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  by_contra hne
  have hc0 := hget 0 (List.length_pos_iff.mpr hne)
  rw [moduloFoldChain_zero] at hc0; split_ifs at hc0 with hne0
  have hlt := hsub (sInf (firstFoldSet lam g τ₀))
    (mem_firstFoldSet_iff.mp (sInf_firstFoldSet_mem hlam hg_cont hτ₀ hne0).1).1.le
  rcases (apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0).1 with h1 | h1 <;> rw [h1] at hlt
  · rw [abs_of_pos hlam] at hlt; linarith
  · rw [abs_neg, abs_of_pos hlam] at hlt; linarith

/-- Backwards compatibility: if `|g t| < lam` for all `t ≥ τ₀` (`0 ≤ h < lam`), then
`moduloHysteresisOut lam h g τ₀ = g`. -/
theorem moduloHysteresisOut_eq_self_of_abs_lt {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 ≤ h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hsub : ∀ t ≥ τ₀, |g t| < lam) :
    moduloHysteresisOut lam h g τ₀ = g := by
  ext t; rw [moduloHysteresisOut_def, moduloResidual_def,
    moduloFoldList_eq_nil_of_abs_lt hΩ hlam hh hh_lt hg_cont hg hsub, foldResidual_nil, sub_zero]

private lemma sum_snd_int_of_sign_mem (L : List (ℝ × ℝ))
    (hL : ∀ p ∈ L, p.2 ∈ ({1, -1} : Set ℝ)) :
    ∃ k : ℤ, (L.map Prod.snd).sum = (k : ℝ) := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons p fs ih =>
    obtain ⟨k, hk⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
    have hp : p.2 = 1 ∨ p.2 = -1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hL p List.mem_cons_self
    rcases hp with h1 | h1
    · exact ⟨1 + k, by simp [h1, hk]⟩
    · exact ⟨-1 + k, by simp [h1, hk]⟩

private lemma le_foldr_max_of_mem {a τ₀ : ℝ} {L : List ℝ} (ha : a ∈ L) :
    a ≤ L.foldr max τ₀ := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

/-- On any continuous `Ω`-band-limited signal `g` with `|g τ₀| < lam` and `0 < h < lam`, the fold
signs in `moduloFoldList lam h g τ₀` sum to `0` (`(folds.map Prod.snd).sum = 0`), because
`g t → 0` as `t → +∞` while `lam < 2 * lambdaH lam h`. -/
theorem moduloFoldList_sum_snd_eq_zero {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ((moduloFoldList lam h g τ₀).map Prod.snd).sum = 0 := by
  set folds := moduloFoldList lam h g τ₀
  obtain ⟨k, hk⟩ := sum_snd_int_of_sign_mem folds
    (moduloFoldList_sign_mem hΩ hlam hh hh_lt hg_cont hg hτ₀)
  let M : ℝ := max τ₀ ((folds.map Prod.fst).foldr max τ₀)
  have hM : ∀ p ∈ folds, p.1 ≤ M := fun p hp ↦
    (le_foldr_max_of_mem (List.mem_map_of_mem hp)).trans (le_max_right _ _)
  let eps : ℝ := 2 * lambdaH lam h - lam
  have heps_pos : 0 < eps := by dsimp only [eps]; linarith [lam_lt_two_mul_lambdaH hh_lt]
  obtain ⟨K, hK, hK_lt⟩ :=
    exists_compact_abs_lt_of_isRealBandLimited (half_pos heps_pos) hg_cont hg
  obtain ⟨B, hB⟩ := hK.bddAbove
  let T : ℝ := max M (B + 1)
  have hTM : M ≤ T := le_max_left _ _
  have hTB : B + 1 ≤ T := le_max_right _ _
  have hgT : |g T| < eps / 2 := hK_lt T fun hm ↦ absurd (hB hm) (not_le.mpr (by linarith))
  have hout := abs_moduloHysteresisOut_le_of_ge hΩ hlam hh hh_lt hg_cont hg hτ₀
    ((le_max_left τ₀ _).trans hTM)
  have hresT : moduloResidual lam h g τ₀ T = 2 * lambdaH lam h * (folds.map Prod.snd).sum := by
    rw [moduloResidual_def, foldResidual_eq_sum_filter]
    have hfilt : (folds.filter fun p ↦ decide (p.1 ≤ T)) = folds :=
      List.filter_eq_self.mpr fun p hp ↦ decide_eq_true ((hM p hp).trans hTM)
    rw [hfilt]
  rw [moduloHysteresisOut_def, hresT, hk] at hout
  have h2lam_pos : 0 < 2 * lambdaH lam h := by linarith [lam_lt_two_mul_lambdaH hh_lt]
  have hk_abs : |(k : ℝ)| * (2 * lambdaH lam h) < 2 * lambdaH lam h := by
    have htri : |(k : ℝ) * (2 * lambdaH lam h)| ≤ |g T| + |g T - 2 * lambdaH lam h * (k : ℝ)| := by
      have heq : (k : ℝ) * (2 * lambdaH lam h) = g T - (g T - 2 * lambdaH lam h * (k : ℝ)) := by
        ring
      rw [heq]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos h2lam_pos] at htri; linarith [hout, hgT]
  have hk_lt1 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) h2lam_pos.le
  have hk_z : |(k : ℤ)| < (1 : ℤ) := by exact_mod_cast hk_lt1
  rw [hk, Int.abs_lt_one_iff.mp hk_z, Int.cast_zero]

private lemma strictAntiOn_sinc_Icc_zero_pi : StrictAntiOn Real.sinc (Set.Icc 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
    Real.continuous_sinc.continuousOn
    fun u hu ↦ ?_
  rw [interior_Icc] at hu
  have hu_pos : 0 < u := hu.1
  have hu_lt : u < Real.pi := hu.2
  have h_num_neg : u * Real.cos u - Real.sin u < 0 := by
    let φ : ℝ → ℝ := fun x ↦ x * Real.cos x - Real.sin x
    have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (-x * Real.sin x) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.cos y)
          (1 * Real.cos x + x * (-Real.sin x)) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
      convert h1.sub (Real.hasDerivAt_sin x) using 1
      ring
    have hφ_anti : StrictAntiOn φ (Set.Icc 0 Real.pi) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
        (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hφ_deriv x).deriv]
      have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      nlinarith [hx.1]
    have hlt := hφ_anti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu_pos.le, hu_lt.le⟩ hu_pos
    simpa [φ] using hlt
  have hsin_deriv : HasDerivAt Real.sinc ((u * Real.cos u - Real.sin u) / u ^ 2) u := by
    have hq := (Real.hasDerivAt_sin u).div (hasDerivAt_id u) hu_pos.ne'
    have heq : (fun x : ℝ ↦ Real.sin x / x) =ᶠ[𝓝 u] Real.sinc := by
      filter_upwards [eventually_ne_nhds hu_pos.ne'] with x hx
      simp [Real.sinc_of_ne_zero hx]
    refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    dsimp only [id]
    ring
  rw [hsin_deriv.deriv]
  exact div_neg_of_neg_of_pos h_num_neg (sq_pos_of_pos hu_pos)

/-- **Counterexample at `h = 0` for Definition 1 (`def:cont_modulo`, line 330)**:
At the `h = 0` endpoint of `h ∈ [0, lam)`, `g x = (3 * π / 2) * bandlimitedSinc 1 (x - 10)`
satisfies `0 < Ω`, `0 < lam`, `0 ≤ h < lam`, `Continuous g`, `IsRealBandLimited Ω g`,
`|g τ₀| < lam`, and `∀ t ≤ τ₀, |g t| ≤ lam`, yet Definition 1's recursion triggers a second fold
where `g τ₂ = g τ₁` with `s₂ = realSign 0 = 0 ∉ {1, -1}`, giving
`((moduloFoldList lam h g τ₀).map Prod.snd).sum ≠ 0` and
`lam < |moduloHysteresisOut lam h g τ₀ (10 + π)|`. -/
theorem moduloHysteresisOut_zero_hyst_counterexample :
    let Ω : ℝ := 1
    let lam : ℝ := 1
    let h : ℝ := 0
    let τ₀ : ℝ := 0
    let g : ℝ → ℝ := fun x ↦ (3 * Real.pi / 2) * bandlimitedSinc Ω (x - 10)
    Continuous g ∧ IsRealBandLimited Ω g ∧ |g τ₀| < lam ∧ (∀ t ≤ τ₀, |g t| ≤ lam) ∧
      (∃ p ∈ moduloFoldList lam h g τ₀, p.2 ∉ ({1, -1} : Set ℝ)) ∧
      ((moduloFoldList lam h g τ₀).map Prod.snd).sum ≠ 0 ∧
      ∃ t : ℝ, τ₀ ≤ t ∧ lam < |moduloHysteresisOut lam h g τ₀ t| := by
  intro Ω lam h τ₀ g
  have hΩ : 0 < Ω := zero_lt_one
  have hlam : 0 < lam := zero_lt_one
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_bandlimitedSinc 1).comp (continuous_id.sub continuous_const))
  have hg_bl : IsRealBandLimited Ω g := by
    dsimp only [g, Ω]
    exact (isRealBandLimited_bandlimitedSinc_sub zero_le_one 10).smul (3 * Real.pi / 2)
  have hg_eq : ∀ x : ℝ, g x = (3 / 2 : ℝ) * Real.sinc (x - 10) := fun x ↦ by
    dsimp only [g, Ω]
    rw [bandlimitedSinc_apply, one_mul]
    field_simp [hpi.ne']
  have hg_symm : ∀ x : ℝ, g (20 - x) = g x := fun x ↦ by
    rw [hg_eq, hg_eq, show (20 - x) - 10 = -(x - 10) by ring, Real.sinc_neg]
  have hg_le_3_2 : ∀ x : ℝ, g x ≤ 3 / 2 := fun x ↦ by
    rw [hg_eq]
    have h1 : Real.sinc (x - 10) ≤ 1 := (abs_le.mp (Real.abs_sinc_le_one _)).2
    linarith
  have hg_gt_neg1_of_out : ∀ x : ℝ, Real.pi ≤ |x - 10| → |g x| < 1 := fun x hx ↦ by
    have hne : x - 10 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hx
      linarith
    rw [hg_eq, Real.sinc_of_ne_zero hne, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_div]
    have hsin1 : |Real.sin (x - 10)| ≤ 1 := Real.abs_sin_le_one _
    have hdiv : |Real.sin (x - 10)| / |x - 10| ≤ 1 / Real.pi := by
      calc |Real.sin (x - 10)| / |x - 10|
          ≤ 1 / |x - 10| := div_le_div_of_nonneg_right hsin1 (abs_nonneg _)
        _ ≤ 1 / Real.pi := div_le_div_of_nonneg_left zero_le_one hpi hx
    have hfrac : (3 / 2 : ℝ) * (1 / Real.pi) < 1 := by
      rw [mul_one_div, div_lt_one hpi]
      linarith
    nlinarith
  have hg_pos_Ioo : ∀ x ∈ Set.Ioo (10 - Real.pi) (10 + Real.pi), 0 < g x := fun x hx ↦ by
    rw [hg_eq]
    have hu_lt : |x - 10| < Real.pi := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsinc_pos : 0 < Real.sinc (x - 10) := by
      rcases lt_trichotomy (x - 10) 0 with hneg | h0 | hpos
      · have hpos' : 0 < -(x - 10) := neg_pos.mpr hneg
        have hlt' : -(x - 10) < Real.pi := by linarith [hx.1]
        rw [← Real.sinc_neg, Real.sinc_of_ne_zero hpos'.ne']
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos' hlt') hpos'
      · rw [h0, Real.sinc_zero]; exact zero_lt_one
      · have hlt' : x - 10 < Real.pi := by linarith [hx.2]
        rw [Real.sinc_of_ne_zero hpos.ne']
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt') hpos
    nlinarith
  have hg_gt_neg1 : ∀ x : ℝ, -1 < g x := fun x ↦ by
    by_cases hx : x ∈ Set.Ioo (10 - Real.pi) (10 + Real.pi)
    · linarith [hg_pos_Ioo x hx]
    · have hge : Real.pi ≤ |x - 10| := by
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
        rcases hx with hx1 | hx2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      exact (abs_lt.mp (hg_gt_neg1_of_out x hge)).1
  have hτ₀ : |g τ₀| < lam := by
    apply hg_gt_neg1_of_out
    rw [abs_of_neg (by norm_num : (0 : ℝ) - 10 < 0)]
    linarith [Real.pi_lt_four]
  have hpre : ∀ t ≤ τ₀, |g t| ≤ lam := fun t ht ↦ by
    apply (hg_gt_neg1_of_out t _).le
    have ht0 : t ≤ 0 := ht
    rw [abs_of_neg (by linarith)]
    linarith [Real.pi_lt_four]
  have hg10 : g 10 = 3 / 2 := by rw [hg_eq, sub_self, Real.sinc_zero, mul_one]
  have hg_pi_right : g (10 + Real.pi) = 0 := by
    rw [hg_eq, add_sub_cancel_left, Real.sinc_of_ne_zero hpi.ne', Real.sin_pi, zero_div, mul_zero]
  have hne1 : (firstFoldSet lam g τ₀).Nonempty := by
    have hτ₀_lt : g τ₀ < 1 := (abs_lt.mp hτ₀).2
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc (by dsimp only [τ₀]; norm_num : τ₀ ≤ 10)
      hg_cont.continuousOn ⟨hτ₀_lt.le, by rw [hg10]; norm_num⟩
    have hu_gt : τ₀ < u := lt_of_le_of_ne hu_mem.1 fun heq ↦ by linarith [heq ▸ hu_eq]
    exact ⟨u, mem_firstFoldSet_iff.mpr ⟨hu_gt, (idealModulo_eq_zero_iff hlam _).mpr
      ⟨1, by rw [hu_eq]; dsimp only [lam]; ring⟩⟩⟩
  let τ₁ : ℝ := sInf (firstFoldSet lam g τ₀)
  have hτ₁_mem := (sInf_firstFoldSet_mem hlam hg_cont hτ₀ hne1).1
  have hτ₁_cases := apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne1
  have hgτ₁ : g τ₁ = 1 := by
    rcases hτ₁_cases.1 with h1 | h1
    · exact h1
    · exfalso; linarith [hg_gt_neg1 τ₁]
  have hs₁ : realSign (g τ₁ - g τ₀) = 1 := by
    have hlt := (abs_lt.mp hτ₀).2
    exact realSign_of_pos (by linarith)
  have hτ₁_gt_left : 10 - Real.pi < τ₁ := by
    by_contra hle
    push Not at hle
    have hge_pi : Real.pi ≤ |τ₁ - 10| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith [(abs_lt.mp (hg_gt_neg1_of_out τ₁ hge_pi)).2]
  have hτ₁_lt_10 : τ₁ < 10 := by
    have h10_mem : (10 : ℝ) ∉ firstFoldSet lam g τ₀ := by
      intro hmem
      rw [mem_firstFoldSet_iff, idealModulo_eq_zero_iff hlam] at hmem
      obtain ⟨m, hm⟩ := hmem.2
      rw [hg10] at hm
      dsimp only [lam] at hm
      have hm1 : (1 : ℤ) < m := by exact_mod_cast (by linarith : (1 : ℝ) < (m : ℝ))
      have hm2 : m < (2 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < (2 : ℝ))
      omega
    have hle10 : τ₁ ≤ 10 := by
      obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc (by dsimp only [τ₀]; norm_num : τ₀ ≤ 10)
        hg_cont.continuousOn ⟨(abs_lt.mp hτ₀).2.le, by rw [hg10]; norm_num⟩
      have hu_gt : τ₀ < u := lt_of_le_of_ne hu_mem.1 fun heq ↦ by
        rw [← heq] at hu_eq
        linarith [(abs_lt.mp hτ₀).2]
      have hu_in : u ∈ firstFoldSet lam g τ₀ :=
        mem_firstFoldSet_iff.mpr
          ⟨hu_gt, (idealModulo_eq_zero_iff hlam _).mpr ⟨1, by rw [hu_eq]; dsimp only [lam]; ring⟩⟩
      exact (csInf_le ⟨τ₀, fun _ ht ↦ (mem_firstFoldSet_iff.mp ht).1.le⟩ hu_in).trans hu_mem.2
    exact lt_of_le_of_ne hle10 fun heq ↦ by rw [heq, hg10] at hgτ₁; norm_num at hgτ₁
  have hg_strictMono_left : StrictMonoOn g (Set.Icc (10 - Real.pi) 10) := by
    intro a ha b hb hab
    have ha' : 10 - a ∈ Set.Icc 0 Real.pi := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : 10 - b ∈ Set.Icc 0 Real.pi := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have hsinc := strictAntiOn_sinc_Icc_zero_pi hb' ha' (by linarith)
    rw [hg_eq a, hg_eq b, ← Real.sinc_neg (a - 10), ← Real.sinc_neg (b - 10)]
    rw [show -(a - 10) = 10 - a by ring, show -(b - 10) = 10 - b by ring]
    nlinarith
  have hg_strictAnti_right : StrictAntiOn g (Set.Icc 10 (10 + Real.pi)) := by
    intro a ha b hb hab
    have ha' : a - 10 ∈ Set.Icc 0 Real.pi := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb' : b - 10 ∈ Set.Icc 0 Real.pi := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hsinc := strictAntiOn_sinc_Icc_zero_pi ha' hb' (by linarith)
    rw [hg_eq a, hg_eq b]
    nlinarith
  let τ₂ : ℝ := 20 - τ₁
  have hτ₁_lt_τ₂ : τ₁ < τ₂ := by dsimp only [τ₂]; linarith
  have hτ₂_lt_pi : τ₂ < 10 + Real.pi := by dsimp only [τ₂]; linarith
  have hgτ₂ : g τ₂ = 1 := by rw [hg_symm, hgτ₁]
  have hτ₂_mem : τ₂ ∈ nextFoldSet lam h g τ₁ 1 := by
    refine mem_nextFoldSet_iff.mpr ⟨hτ₁_lt_τ₂, ?_⟩
    dsimp only [h]
    rw [hgτ₂, hgτ₁, zero_mul, sub_self, add_zero, idealModulo_zero]
  have hno_between : ∀ t ∈ Set.Ioo τ₁ τ₂, t ∉ nextFoldSet lam h g τ₁ 1 := by
    intro t ht hmem
    have hgt1 : 1 < g t := by
      rcases le_or_gt t 10 with ht10 | ht10
      · rw [← hgτ₁]
        exact hg_strictMono_left ⟨hτ₁_gt_left.le, hτ₁_lt_10.le⟩ ⟨by linarith [ht.1], ht10⟩ ht.1
      · rw [← hgτ₂]
        exact hg_strictAnti_right ⟨ht10.le, by linarith [ht.2, hτ₂_lt_pi]⟩
          ⟨by dsimp only [τ₂]; linarith, hτ₂_lt_pi.le⟩ ht.2
    have hmod := (mem_nextFoldSet_iff.mp hmem).2
    dsimp only [h] at hmod
    rw [zero_mul, add_zero, hgτ₁, idealModulo_eq_zero_iff hlam] at hmod
    obtain ⟨m, hm⟩ := hmod
    have hle32 : g t ≤ 3 / 2 := hg_le_3_2 t
    dsimp only [lam] at hm
    have hm1 : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
    have hm2 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < (1 : ℝ))
    omega
  have hsInf_τ₂ : sInf (nextFoldSet lam h g τ₁ 1) = τ₂ := by
    refine le_antisymm (csInf_le ⟨τ₁, fun _ ht ↦ (mem_nextFoldSet_iff.mp ht).1.le⟩ hτ₂_mem) ?_
    refine le_csInf ⟨τ₂, hτ₂_mem⟩ fun t ht ↦ ?_
    by_contra hlt
    push Not at hlt
    exact hno_between t ⟨(mem_nextFoldSet_iff.mp ht).1, hlt⟩ ht
  have hnext_empty : nextFoldSet lam h g τ₂ 0 = ∅ := by
    ext t
    simp only [mem_nextFoldSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht_gt hmod
    have hlt1 : g t < 1 := by
      rcases lt_or_ge t (10 + Real.pi) with ht_pi | ht_pi
      · rw [← hgτ₂]
        exact hg_strictAnti_right ⟨by dsimp only [τ₂]; linarith, hτ₂_lt_pi.le⟩
          ⟨by linarith, ht_pi.le⟩ ht_gt
      · have hge_pi : Real.pi ≤ |t - 10| := by rw [abs_of_nonneg (by linarith)]; linarith
        exact (abs_lt.mp (hg_gt_neg1_of_out t hge_pi)).2
    have hgt_neg1 : -1 < g t := hg_gt_neg1 t
    dsimp only [h] at hmod
    rw [zero_mul, add_zero, hgτ₂, idealModulo_eq_zero_iff hlam] at hmod
    obtain ⟨m, hm⟩ := hmod
    dsimp only [lam] at hm
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
    have hm2 : m < (0 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < (0 : ℝ))
    omega
  have hc0 : moduloFoldChain lam h g τ₀ 0 = some (τ₁, 1) := by
    rw [moduloFoldChain_zero]
    split_ifs
    simp [τ₁, hs₁]
  have hc1 : moduloFoldChain lam h g τ₀ 1 = some (τ₂, 0) := by
    have hne2 : (nextFoldSet lam h g τ₁ 1).Nonempty := ⟨τ₂, hτ₂_mem⟩
    rw [moduloFoldChain_succ, hc0]; dsimp only
    split_ifs
    rw [hsInf_τ₂, hgτ₂, hgτ₁, sub_self, realSign_zero]
  have hc2 : moduloFoldChain lam h g τ₀ 2 = none := by
    have hne3 : ¬(nextFoldSet lam h g τ₂ 0).Nonempty :=
      Set.not_nonempty_iff_eq_empty.mpr hnext_empty
    rw [moduloFoldChain_succ, hc1]; dsimp only
    split_ifs
    rfl
  have hcnt : moduloFoldCount lam h g τ₀ = 2 := by
    classical
    have hex : ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none := ⟨2, hc2⟩
    have hdef : moduloFoldCount lam h g τ₀ = Nat.find hex := by
      rw [moduloFoldCount_def]; split_ifs; rfl
    rw [hdef]
    refine le_antisymm (Nat.find_le hc2) ?_
    by_contra hlt2
    push Not at hlt2
    have hspec := Nat.find_spec hex
    rcases (by omega : Nat.find hex = 0 ∨ Nat.find hex = 1) with h0 | h1
    · rw [h0, hc0] at hspec; contradiction
    · rw [h1, hc1] at hspec; contradiction
  have hlist : moduloFoldList lam h g τ₀ = [(τ₁, 1), (τ₂, 0)] := by
    have hrange2 : List.range 2 = [0, 1] := by decide
    rw [moduloFoldList_def, hcnt, hrange2, List.filterMap_cons, hc0,
      List.filterMap_cons, hc1, List.filterMap_nil]
  refine ⟨hg_cont, hg_bl, hτ₀, hpre, ⟨(τ₂, 0), by simp [hlist], by simp⟩, ?_,
    10 + Real.pi, by dsimp only [τ₀]; linarith, ?_⟩
  · rw [hlist]; simp
  · have hres : moduloResidual lam h g τ₀ (10 + Real.pi) = 2 := by
      rw [moduloResidual_def, hlist, foldResidual_cons, foldResidual_cons, foldResidual_nil]
      have h1 : (10 + Real.pi) ∈ Set.Ici τ₁ := Set.mem_Ici.mpr (by linarith)
      have h2 : (10 + Real.pi) ∈ Set.Ici τ₂ := Set.mem_Ici.mpr (by linarith)
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, two_mul_lambdaH]
      dsimp only [lam, h]
      norm_num
    rw [moduloHysteresisOut_def, hres, hg_pi_right]
    dsimp only [lam]
    norm_num

end Papers.arxiv_2208_10234
