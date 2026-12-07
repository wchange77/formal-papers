module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10609.InducedFilters
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Subtractive-Loss Causal Entropy Lower Bounds and Binary Hamming Curve

Formalizes the maximum-entropy-at-distortion function $\phi(D)$ and its generalized inverse
$\phi^{-1}(\alpha)$ over $\mathbb{Z}/m\mathbb{Z}$, causally conditioned discrete Shannon entropy
$H(X^n \Vert Z^{n+l})$, the information-theoretic lower bounds on Bayes-optimal discrete filtering
with arbitrary signed offset and full-block denoising under subtractive loss, and the explicit
binary Hamming maximum-entropy curve.

## Main declarations

- **Maximum entropy at distortion and generalized inverse**:
  `Papers.arxiv_2501_10609.maxDistortionAvg`, `Papers.arxiv_2501_10609.maxEntropyAtDistortion`,
  `Papers.arxiv_2501_10609.exists_pmf_achieving_maxEntropyAtDistortion`,
  `Papers.arxiv_2501_10609.le_maxEntropyAtDistortion`,
  `Papers.arxiv_2501_10609.maxEntropyAtDistortion_le_log`,
  `Papers.arxiv_2501_10609.maxEntropyAtDistortion_eq_log_of_ge`,
  `Papers.arxiv_2501_10609.concaveOn_maxEntropyAtDistortion`,
  `Papers.arxiv_2501_10609.monotoneOn_maxEntropyAtDistortion`,
  `Papers.arxiv_2501_10609.strictMonoOn_maxEntropyAtDistortion`,
  `Papers.arxiv_2501_10609.continuousOn_maxEntropyAtDistortion`,
  `Papers.arxiv_2501_10609.maxEntropyAtDistortion_zero_eq_zero`,
  `Papers.arxiv_2501_10609.invMaxEntropyAtDistortion`,
  `Papers.arxiv_2501_10609.invMaxEntropyAtDistortion_le_of_le`,
  `Papers.arxiv_2501_10609.invMaxEntropyAtDistortion_maxEntropyAtDistortion`,
  `Papers.arxiv_2501_10609.maxEntropyAtDistortion_invMaxEntropyAtDistortion`.
- **Causally conditioned entropy and subtractive-loss lower bounds**:
  `Papers.arxiv_2501_10609.causalCondEntropy`,
  `Papers.arxiv_2501_10609.subtractive_opt_offset_loss_ge`,
  `Papers.arxiv_2501_10609.optFullDenoiser`,
  `Papers.arxiv_2501_10609.subtractive_opt_full_loss_ge`.
- **Binary Hamming specialization**:
  `Papers.arxiv_2501_10609.binaryHammingDistortion`,
  `Papers.arxiv_2501_10609.maxEntropyAtDistortion_binary_hamming`,
  `Papers.arxiv_2501_10609.maxEntropyAtDistortion_binary_hamming_bits`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.10609`) Section III.C
(`\label{thm:mutual-information-lower-bounds}` and `\label{cor:mutual-information-lower-bounds}`),
Section VI.I (binary Hamming formula for $\phi(D)$), and Appendix A (proof of
`\label{thm:mutual-information-lower-bounds}`).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2501_10609

/-! ### 1. Maximum entropy at distortion $\phi(D)$ and generalized inverse $\phi^{-1}(\alpha)$ -/

section MaxEntropyAtDistortion

/-- Uniform-average distortion $D_{\max} = \frac{1}{m} \sum_{u \in \mathbb{Z}/m\mathbb{Z}} \rho(u)$
of a distortion profile `ρ` on `ZMod m`. -/
noncomputable def maxDistortionAvg {m : ℕ} [NeZero m] (ρ : ZMod m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ u : ZMod m, ρ u

lemma maxDistortionAvg_def {m : ℕ} [NeZero m] (ρ : ZMod m → ℝ) :
    maxDistortionAvg ρ = (m : ℝ)⁻¹ * ∑ u : ZMod m, ρ u := by unfold maxDistortionAvg; rfl

/-- Maximum discrete Shannon entropy $\phi(D) = \sup\{H(p) : \mathbb{E}_p[\rho] \le D\}$ over
probability mass functions on `ZMod m` with expected distortion at most `D`. -/
noncomputable def maxEntropyAtDistortion {m : ℕ} [NeZero m] (ρ : ZMod m → ℝ) (D : ℝ) : ℝ :=
  sSup { h : ℝ | ∃ p : PMF (ZMod m),
    (∑ u : ZMod m, (p u).toReal * ρ u ≤ D) ∧ h = pmfShannonEntropyReal p }

lemma maxEntropyAtDistortion_def {m : ℕ} [NeZero m] (ρ : ZMod m → ℝ) (D : ℝ) :
    maxEntropyAtDistortion ρ D = sSup { h : ℝ | ∃ p : PMF (ZMod m),
      (∑ u : ZMod m, (p u).toReal * ρ u ≤ D) ∧ h = pmfShannonEntropyReal p } := by
  unfold maxEntropyAtDistortion; rfl

private def simplexSet (m : ℕ) [NeZero m] : Set (ZMod m → ℝ) :=
  { w : ZMod m → ℝ | (∀ u, 0 ≤ w u) ∧ ∑ u : ZMod m, w u = 1 }

private lemma isCompact_simplexSet (m : ℕ) [NeZero m] : IsCompact (simplexSet m) := by
  have heq : simplexSet m = (Set.pi Set.univ fun _ : ZMod m ↦ Set.Icc (0 : ℝ) 1) ∩
      { w : ZMod m → ℝ | ∑ u : ZMod m, w u = 1 } := by
    ext w
    simp only [simplexSet, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_const, Set.mem_ofPred_eq, forall_and]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨h0, fun u ↦ h1 ▸ Finset.single_le_sum (fun v _ ↦ h0 v)
      (Finset.mem_univ u)⟩, h1⟩, fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

private noncomputable def pmfOfSimplex {m : ℕ} [NeZero m] {w : ZMod m → ℝ}
    (hw : w ∈ simplexSet m) : PMF (ZMod m) :=
  PMF.ofFintype (fun u ↦ ENNReal.ofReal (w u)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hw.1 u, hw.2, ENNReal.ofReal_one])

private lemma toReal_pmfOfSimplex {m : ℕ} [NeZero m] {w : ZMod m → ℝ}
    (hw : w ∈ simplexSet m) (u : ZMod m) : (pmfOfSimplex hw u).toReal = w u := by
  rw [pmfOfSimplex, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw.1 u)]

private lemma pmfShannonEntropyReal_pmfOfSimplex {m : ℕ} [NeZero m] {w : ZMod m → ℝ}
    (hw : w ∈ simplexSet m) :
    pmfShannonEntropyReal (pmfOfSimplex hw) = ∑ u : ZMod m, Real.negMulLog (w u) := by
  simp_rw [pmfShannonEntropyReal_def, toReal_pmfOfSimplex hw]

private lemma bddAbove_entropySet {m : ℕ} [NeZero m] (ρ : ZMod m → ℝ) (D : ℝ) :
    BddAbove { h : ℝ | ∃ p : PMF (ZMod m),
      (∑ u : ZMod m, (p u).toReal * ρ u ≤ D) ∧ h = pmfShannonEntropyReal p } :=
  ⟨Real.log m, fun _ ⟨p, _, hh⟩ ↦ hh ▸ by
    simpa [ZMod.card] using pmfShannonEntropyReal_le_log_card p⟩

/-- Any `PMF (ZMod m)` whose expected `ρ`-distortion is at most `D` has discrete Shannon entropy
at most `maxEntropyAtDistortion ρ D`. -/
theorem le_maxEntropyAtDistortion {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ} {D : ℝ}
    {p : PMF (ZMod m)} (hp : ∑ u : ZMod m, (p u).toReal * ρ u ≤ D) :
    pmfShannonEntropyReal p ≤ maxEntropyAtDistortion ρ D := by
  rw [maxEntropyAtDistortion_def]
  exact le_csSup (bddAbove_entropySet ρ D) ⟨p, hp, rfl⟩

/-- When `ρ 0 = 0` and `0 ≤ D`, the supremum in `maxEntropyAtDistortion ρ D` is attained by a
probability mass function on `ZMod m`. -/
theorem exists_pmf_achieving_maxEntropyAtDistortion {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ}
    (hρ0 : ρ 0 = 0) {D : ℝ} (hD : 0 ≤ D) :
    ∃ p : PMF (ZMod m), (∑ u : ZMod m, (p u).toReal * ρ u ≤ D) ∧
      pmfShannonEntropyReal p = maxEntropyAtDistortion ρ D := by
  classical
  let K : Set (ZMod m → ℝ) := simplexSet m ∩ { w | ∑ u : ZMod m, w u * ρ u ≤ D }
  have hK_comp : IsCompact K :=
    (isCompact_simplexSet m).inter_right (isClosed_le (by fun_prop) continuous_const)
  let w₀ : ZMod m → ℝ := fun u ↦ if u = 0 then 1 else 0
  have hw₀ : w₀ ∈ K := ⟨⟨fun u ↦ by dsimp [w₀]; split_ifs <;> norm_num, by simp [w₀]⟩, by
    change ∑ u : ZMod m, w₀ u * ρ u ≤ D; simpa [w₀, hρ0] using hD⟩
  have hH_cont : Continuous (fun w : ZMod m → ℝ ↦ ∑ u : ZMod m, Real.negMulLog (w u)) := by fun_prop
  obtain ⟨w, ⟨hw_simp, hw_dist⟩, hw_max⟩ := hK_comp.exists_isMaxOn ⟨w₀, hw₀⟩ hH_cont.continuousOn
  let p := pmfOfSimplex hw_simp
  have hp_dist : ∑ u : ZMod m, (p u).toReal * ρ u ≤ D := by
    simpa [p, toReal_pmfOfSimplex hw_simp] using hw_dist
  refine ⟨p, hp_dist, le_antisymm (le_maxEntropyAtDistortion hp_dist) ?_⟩
  rw [maxEntropyAtDistortion_def]
  refine csSup_le ⟨pmfShannonEntropyReal p, p, hp_dist, rfl⟩ fun h ⟨q, hq_dist, hq_eq⟩ ↦ ?_
  rw [hq_eq, pmfShannonEntropyReal_def, pmfShannonEntropyReal_pmfOfSimplex hw_simp]
  exact hw_max ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, q.sum_toReal_eq_one⟩, hq_dist⟩

/-- For `ρ 0 = 0` and `0 ≤ D`, `maxEntropyAtDistortion ρ D` is bounded above by `Real.log m`. -/
theorem maxEntropyAtDistortion_le_log {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ}
    (hρ0 : ρ 0 = 0) {D : ℝ} (hD : 0 ≤ D) : maxEntropyAtDistortion ρ D ≤ Real.log m := by
  obtain ⟨p, _, hp_eq⟩ := exists_pmf_achieving_maxEntropyAtDistortion hρ0 hD
  simpa [← hp_eq, ZMod.card] using pmfShannonEntropyReal_le_log_card p

private lemma uniformFintype_distortion_eq {m : ℕ} [NeZero m] (ρ : ZMod m → ℝ) :
    ∑ u : ZMod m, (PMF.uniformFintype (ZMod m) u).toReal * ρ u = maxDistortionAvg ρ := by
  simp_rw [PMF.uniformFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, maxDistortionAvg_def]

/-- Whenever `maxDistortionAvg ρ ≤ D`, `maxEntropyAtDistortion ρ D` saturates at `Real.log m`. -/
theorem maxEntropyAtDistortion_eq_log_of_ge {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ} {D : ℝ}
    (hD : maxDistortionAvg ρ ≤ D) : maxEntropyAtDistortion ρ D = Real.log m := by
  let p := PMF.uniformFintype (ZMod m)
  have hp_dist : ∑ u : ZMod m, (p u).toReal * ρ u ≤ D :=
    (uniformFintype_distortion_eq ρ).trans_le hD
  have hp_ent : pmfShannonEntropyReal p = Real.log m := by
    simpa [ZMod.card] using (pmfShannonEntropyReal_eq_log_card_iff p).mpr rfl
  refine le_antisymm ?_ (hp_ent ▸ le_maxEntropyAtDistortion hp_dist)
  rw [maxEntropyAtDistortion_def]
  exact csSup_le ⟨pmfShannonEntropyReal p, p, hp_dist, rfl⟩ fun _ ⟨q, _, hq⟩ ↦
    hq ▸ by simpa [ZMod.card] using pmfShannonEntropyReal_le_log_card q

/-- When `ρ 0 = 0`, `maxEntropyAtDistortion ρ` is concave on `[0, ∞)`. -/
theorem concaveOn_maxEntropyAtDistortion {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ}
    (hρ0 : ρ 0 = 0) : ConcaveOn ℝ (Set.Ici 0) (maxEntropyAtDistortion ρ) := by
  refine ⟨convex_Ici 0, fun D₁ hD₁ D₂ hD₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨p₁, hp₁_dist, hp₁_ent⟩ := exists_pmf_achieving_maxEntropyAtDistortion hρ0 hD₁
  obtain ⟨p₂, hp₂_dist, hp₂_ent⟩ := exists_pmf_achieving_maxEntropyAtDistortion hρ0 hD₂
  have hab' : a.toNNReal + b.toNNReal = 1 := by
    ext; simp [Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, hab]
  have hp_toReal : ∀ u : ZMod m,
      (p₁.mix hab' p₂ u).toReal = a * (p₁ u).toReal + b * (p₂ u).toReal := fun u ↦ by
    rw [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top u))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₂.apply_ne_top u)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      Real.coe_toNNReal a ha, Real.coe_toNNReal b hb]
  have hp_dist : ∑ u : ZMod m, (p₁.mix hab' p₂ u).toReal * ρ u ≤ a • D₁ + b • D₂ := by
    simp only [smul_eq_mul]
    calc ∑ u : ZMod m, (p₁.mix hab' p₂ u).toReal * ρ u
        = a * (∑ u : ZMod m, (p₁ u).toReal * ρ u) +
            b * (∑ u : ZMod m, (p₂ u).toReal * ρ u) := by
          simp_rw [hp_toReal, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a * D₁ + b * D₂ := add_le_add (mul_le_mul_of_nonneg_left hp₁_dist ha)
          (mul_le_mul_of_nonneg_left hp₂_dist hb)
  have hmix_le := (add_mul_pmfShannonEntropyReal_le_mix hab' p₁ p₂).trans
    (le_maxEntropyAtDistortion hp_dist)
  simpa only [smul_eq_mul, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, hp₁_ent, hp₂_ent]
    using hmix_le

/-- When `ρ 0 = 0`, `maxEntropyAtDistortion ρ` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_maxEntropyAtDistortion {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ}
    (hρ0 : ρ 0 = 0) : MonotoneOn (maxEntropyAtDistortion ρ) (Set.Ici 0) := fun _ hD₁ _ _ h₁₂ ↦ by
  obtain ⟨p₁, hp₁_dist, hp₁_ent⟩ := exists_pmf_achieving_maxEntropyAtDistortion hρ0 hD₁
  exact hp₁_ent ▸ le_maxEntropyAtDistortion (hp₁_dist.trans h₁₂)

/-- When `ρ 0 = 0`, `maxEntropyAtDistortion ρ` is strictly increasing on
`[0, maxDistortionAvg ρ]`. -/
theorem strictMonoOn_maxEntropyAtDistortion {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ}
    (hρ0 : ρ 0 = 0) : StrictMonoOn (maxEntropyAtDistortion ρ) (Set.Icc 0 (maxDistortionAvg ρ)) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  have hD₁_lt_max : D₁ < maxDistortionAvg ρ := hlt.trans_le hD₂.2
  obtain ⟨p₁, hp₁_dist, hp₁_ent⟩ := exists_pmf_achieving_maxEntropyAtDistortion hρ0 hD₁.1
  have hp₁_ne : p₁ ≠ PMF.uniformFintype (ZMod m) := fun heq ↦ by
    rw [heq, uniformFintype_distortion_eq] at hp₁_dist; linarith
  have hp₁_lt : maxEntropyAtDistortion ρ D₁ < Real.log m := by
    rw [← hp₁_ent]
    exact lt_of_le_of_ne (by simpa [ZMod.card] using pmfShannonEntropyReal_le_log_card p₁)
      fun heq ↦ hp₁_ne ((pmfShannonEntropyReal_eq_log_card_iff p₁).mp
        (by simpa [ZMod.card] using heq))
  let Dmax := maxDistortionAvg ρ
  let θ : ℝ := (D₂ - D₁) / (Dmax - D₁)
  have hden_pos : 0 < Dmax - D₁ := sub_pos.mpr hD₁_lt_max
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hlt) hden_pos
  have hθ_le : θ ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hD₂.2 D₁)
  have hcomb : (1 - θ) • D₁ + θ • Dmax = D₂ := by
    simp only [smul_eq_mul, θ]; have := hden_pos.ne'; field_simp; ring
  have hconc := (concaveOn_maxEntropyAtDistortion hρ0).2 hD₁.1 (hD₁.1.trans hD₁_lt_max.le)
    (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
  rw [hcomb, maxEntropyAtDistortion_eq_log_of_ge (ρ := ρ) le_rfl] at hconc
  simp only [smul_eq_mul] at hconc
  nlinarith

/-- When `ρ 0 = 0`, `maxEntropyAtDistortion ρ` is continuous on `[0, ∞)`. -/
theorem continuousOn_maxEntropyAtDistortion {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ}
    (hρ0 : ρ 0 = 0) : ContinuousOn (maxEntropyAtDistortion ρ) (Set.Ici 0) := by
  have hconc := concaveOn_maxEntropyAtDistortion hρ0
  have hmono := monotoneOn_maxEntropyAtDistortion hρ0
  intro D₀ hD₀
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hD₀) with rfl | hD₀_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hu_pos : ∀ n, 0 < u n := fun n ↦ by dsimp [u]; positivity
    have hu_lim : Tendsto u atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [u, one_div]
    choose p hp_dist hp_ent using
      fun n ↦ exists_pmf_achieving_maxEntropyAtDistortion (ρ := ρ) hρ0 (hu_pos n).le
    obtain ⟨v, hv_mem, ns, hns, hv_lim⟩ := (isCompact_simplexSet m).tendsto_subseq
      (x := fun n x ↦ (p n x).toReal) fun n ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg,
        (p n).sum_toReal_eq_one⟩
    have hc_dist : Continuous (fun z : ZMod m → ℝ ↦ ∑ x : ZMod m, z x * ρ x) := by fun_prop
    have hv_dist : ∑ x : ZMod m, v x * ρ x ≤ 0 :=
      le_of_tendsto_of_tendsto ((hc_dist.tendsto v).comp hv_lim) (hu_lim.comp hns.tendsto_atTop)
        (Eventually.of_forall fun k ↦ hp_dist (ns k))
    let pv := pmfOfSimplex hv_mem
    have hpv_le : pmfShannonEntropyReal pv ≤ maxEntropyAtDistortion ρ 0 :=
      le_maxEntropyAtDistortion (by simpa [pv, toReal_pmfOfSimplex hv_mem] using hv_dist)
    have hc_ent : Continuous (fun z : ZMod m → ℝ ↦ ∑ x : ZMod m, Real.negMulLog (z x)) := by
      fun_prop
    have hH_lim : Tendsto (fun k ↦ maxEntropyAtDistortion ρ (u (ns k))) atTop
        (𝓝 (pmfShannonEntropyReal pv)) := by
      rw [pmfShannonEntropyReal_pmfOfSimplex hv_mem]
      exact ((hc_ent.tendsto v).comp hv_lim).congr fun k ↦ by
        rw [← hp_ent (ns k), pmfShannonEntropyReal_def]; rfl
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hH_lim ε hε
    refine ⟨u (ns N), hu_pos (ns N), fun D hD hdist ↦ ?_⟩
    have hD_le : D ≤ u (ns N) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hD] at hdist; exact hdist.le
    have hφ0_le := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hD hD
    have hφD_le := hmono hD (hu_pos (ns N)).le hD_le
    have hN' := hN N le_rfl
    rw [Real.dist_eq] at hN' ⊢
    have h1 := (le_abs_self _).trans_lt hN'
    rw [abs_of_nonneg (sub_nonneg.mpr hφ0_le)]; linarith
  · have hint : ContinuousOn (maxEntropyAtDistortion ρ) (Set.Ioi 0) := by
      simpa [interior_Ici] using hconc.continuousOn_interior
    exact (hint.continuousAt (isOpen_Ioi.mem_nhds hD₀_pos)).continuousWithinAt

/-- If `ρ 0 = 0` and `0 < ρ u` for every nonzero `u : ZMod m`, then
`maxEntropyAtDistortion ρ 0 = 0`. -/
theorem maxEntropyAtDistortion_zero_eq_zero {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ}
    (hρ0 : ρ 0 = 0) (hρ_pos : ∀ u ≠ 0, 0 < ρ u) : maxEntropyAtDistortion ρ 0 = 0 := by
  obtain ⟨p, hp_dist, hp_ent⟩ := exists_pmf_achieving_maxEntropyAtDistortion hρ0 le_rfl
  have hterm_nn : ∀ u : ZMod m, 0 ≤ (p u).toReal * ρ u := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu, hρ0]
    · exact mul_nonneg ENNReal.toReal_nonneg (hρ_pos u hu).le
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hterm_nn u).mp
    (le_antisymm hp_dist (Finset.sum_nonneg fun u _ ↦ hterm_nn u))
  have hp_zero : ∀ u : ZMod m, u ≠ 0 → p u = 0 := fun u hu ↦ by
    have htr0 := (mul_eq_zero.mp (hall_zero u (Finset.mem_univ u))).resolve_right (hρ_pos u hu).ne'
    exact ((ENNReal.toReal_eq_zero_iff _).mp htr0).resolve_right (p.apply_ne_top u)
  have hp_pure : p = PMF.pure 0 := by
    ext u; by_cases hu : u = 0
    · subst hu; rw [PMF.pure_apply_self, ← ENNReal.toReal_eq_one_iff]
      have h1 := p.sum_toReal_eq_one
      rwa [Finset.sum_eq_single (0 : ZMod m) (fun v _ hv ↦ by simp [hp_zero v hv]) (by simp)] at h1
    · simp [hp_zero u hu, PMF.pure_apply, hu]
  rw [← hp_ent, hp_pure, pmfShannonEntropyReal_pure]

/-- Generalized inverse $\phi^{-1}(\alpha) = \inf\{D \ge 0 : \alpha \le \phi(D)\}$ of
`maxEntropyAtDistortion ρ`. -/
noncomputable def invMaxEntropyAtDistortion {m : ℕ} [NeZero m] (ρ : ZMod m → ℝ) (α : ℝ) : ℝ :=
  sInf { D : ℝ | 0 ≤ D ∧ α ≤ maxEntropyAtDistortion ρ D }

lemma invMaxEntropyAtDistortion_def {m : ℕ} [NeZero m] (ρ : ZMod m → ℝ) (α : ℝ) :
    invMaxEntropyAtDistortion ρ α = sInf { D : ℝ | 0 ≤ D ∧ α ≤ maxEntropyAtDistortion ρ D } := by
  unfold invMaxEntropyAtDistortion; rfl

/-- Galois lower-bound property: whenever `0 ≤ D` and `α ≤ maxEntropyAtDistortion ρ D`, one has
`invMaxEntropyAtDistortion ρ α ≤ D`. -/
theorem invMaxEntropyAtDistortion_le_of_le {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ} {D α : ℝ}
    (hD : 0 ≤ D) (hα : α ≤ maxEntropyAtDistortion ρ D) : invMaxEntropyAtDistortion ρ α ≤ D := by
  rw [invMaxEntropyAtDistortion_def]; exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hD, hα⟩

/-- Exact left-inverse identity $\phi^{-1}(\phi(D)) = D$ on `[0, maxDistortionAvg ρ]` when
`ρ 0 = 0`. -/
theorem invMaxEntropyAtDistortion_maxEntropyAtDistortion {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ}
    (hρ0 : ρ 0 = 0) {D : ℝ} (hD0 : 0 ≤ D) (hDmax : D ≤ maxDistortionAvg ρ) :
    invMaxEntropyAtDistortion ρ (maxEntropyAtDistortion ρ D) = D := by
  refine le_antisymm (invMaxEntropyAtDistortion_le_of_le hD0 le_rfl) ?_
  rw [invMaxEntropyAtDistortion_def]
  refine le_csInf ⟨D, hD0, le_rfl⟩ fun D' ⟨hD'0, hge⟩ ↦ ?_
  by_contra! hlt
  linarith [strictMonoOn_maxEntropyAtDistortion hρ0 ⟨hD'0, hlt.le.trans hDmax⟩ ⟨hD0, hDmax⟩ hlt]

/-- Exact right-inverse identity $\phi(\phi^{-1}(\alpha)) = \alpha$ for
`maxEntropyAtDistortion ρ 0 ≤ α ≤ Real.log m` when `ρ 0 = 0`. -/
theorem maxEntropyAtDistortion_invMaxEntropyAtDistortion {m : ℕ} [NeZero m] {ρ : ZMod m → ℝ}
    (hρ0 : ρ 0 = 0) {α : ℝ} (hα0 : maxEntropyAtDistortion ρ 0 ≤ α) (hα_log : α ≤ Real.log m) :
    maxEntropyAtDistortion ρ (invMaxEntropyAtDistortion ρ α) = α := by
  let B := max 0 (maxDistortionAvg ρ)
  have hφB : maxEntropyAtDistortion ρ B = Real.log m :=
    maxEntropyAtDistortion_eq_log_of_ge (le_max_right 0 _)
  obtain ⟨Dstar, hDstar_mem, hDstar_eq⟩ := intermediate_value_Icc (le_max_left 0 _)
    ((continuousOn_maxEntropyAtDistortion hρ0).mono fun _ hx ↦ hx.1) ⟨hα0, hφB ▸ hα_log⟩
  let T : Set ℝ := Set.Ici 0 ∩ maxEntropyAtDistortion ρ ⁻¹' Set.Ici α
  have hT_closed : IsClosed T :=
    (continuousOn_maxEntropyAtDistortion hρ0).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_Ici
  have hmem : invMaxEntropyAtDistortion ρ α ∈ T := by
    rw [invMaxEntropyAtDistortion_def]
    exact hT_closed.csInf_mem ⟨Dstar, hDstar_mem.1, hDstar_eq.symm.le⟩ ⟨0, fun _ h ↦ h.1⟩
  have hle_Dstar := invMaxEntropyAtDistortion_le_of_le hDstar_mem.1 hDstar_eq.symm.le
  exact le_antisymm
    ((monotoneOn_maxEntropyAtDistortion hρ0 hmem.1 hDstar_mem.1 hle_Dstar).trans_eq hDstar_eq)
    hmem.2

end MaxEntropyAtDistortion

/-! ### 2. Causally conditioned entropy and subtractive-loss lower bounds -/

section SubtractiveLowerBounds

/-- Causally conditioned discrete Shannon entropy
$H(X^n \Vert Z^{n+l}) = \sum_{t=0}^{n-1} H(X_t \mid X^{t-1}, Z^{t+l})$ of a clean process `X`
given a noisy process `Z` at horizon `n` and signed offset `l : ℤ`. -/
noncomputable def causalCondEntropy {Ω AX AZ : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [Fintype AZ] [MeasurableSpace AZ]
    (μ : Measure Ω) (X : ℕ → Ω → AX) (Z : ℕ → Ω → AZ) (n : ℕ) (l : ℤ) : ℝ :=
  ∑ t : Fin n, condEntropyRVReal (X t.1)
    (fun ω ↦ (fun i : Fin t.1 ↦ X i.1 ω, fun j : Fin (offsetWindowLen t.1 l) ↦ Z j.1 ω)) μ

lemma causalCondEntropy_def {Ω AX AZ : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [Fintype AZ] [MeasurableSpace AZ]
    (μ : Measure Ω) (X : ℕ → Ω → AX) (Z : ℕ → Ω → AZ) (n : ℕ) (l : ℤ) :
    causalCondEntropy μ X Z n l = ∑ t : Fin n, condEntropyRVReal (X t.1)
      (fun ω ↦ (fun i : Fin t.1 ↦ X i.1 ω, fun j : Fin (offsetWindowLen t.1 l) ↦ Z j.1 ω)) μ := by
  unfold causalCondEntropy; rfl

private noncomputable def condFiberPMF {Ω AX YW : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → AX} (hU : AEMeasurable U μ)
    (W : Ω → YW) {w : YW} (hw : probVec μ W w ≠ 0) : PMF AX :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (condProbVec μ U W w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ condProbVec_nonneg μ U W w x,
      sum_condProbVec_eq_one hU (by simpa [probVec_apply] using hw), ENNReal.ofReal_one])

private lemma toReal_condFiberPMF {Ω AX YW : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → AX} (hU : AEMeasurable U μ)
    (W : Ω → YW) {w : YW} (hw : probVec μ W w ≠ 0) (x : AX) :
    (condFiberPMF hU W hw x).toReal = condProbVec μ U W w x := by
  rw [condFiberPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (condProbVec_nonneg μ U W w x)]

private lemma condEntropyRVReal_eq_sum_condFiberPMF {Ω AX YW : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype YW] [MeasurableSpace YW] [MeasurableSingletonClass YW]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → AX} (hU : AEMeasurable U μ)
    {W : Ω → YW} (hW : AEMeasurable W μ) :
    condEntropyRVReal U W μ = ∑ w : YW,
      if hw : probVec μ W w ≠ 0 then
        probVec μ W w * pmfShannonEntropyReal (condFiberPMF hU W hw)
      else 0 := by
  rw [condEntropyRVReal_def, condEntropyReal_def, Measure.snd_map_prodMk₀ hU hW]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw_snd : (μ.map W).real {w} = probVec μ W w := by
    rw [probVec_apply, Measure.real,
      Measure.map_apply_of_aemeasurable hW (measurableSet_singleton w)]; rfl
  have hxw_apply : ∀ x : AX, (μ.map fun ω ↦ (U ω, W ω)).real {(x, w)} =
      μ.real {ω | U ω = x ∧ W ω = w} := fun x ↦ by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hU.prodMk hW) (measurableSet_singleton (x, w))]
    congr 2; ext ω; simp [Prod.ext_iff]
  simp_rw [hw_snd, hxw_apply]
  by_cases hw : probVec μ W w = 0
  · rw [dite_eq_right (not_not.mpr hw)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h0 : μ.real {ω | U ω = x ∧ W ω = w} = 0 := by
      simpa [probVec_apply, Prod.ext_iff] using
        probVec_pair_eq_zero_of_snd U W (by simpa [probVec_apply] using hw) x
    simp [h0]
  · rw [dite_eq_left hw, pmfShannonEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [toReal_condFiberPMF hU W hw x, condProbVec_apply, ← probVec_apply μ W w]
    set a := μ.real {ω | U ω = x ∧ W ω = w}
    by_cases ha : a = 0
    · simp [ha]
    · rw [Real.negMulLog, Real.log_div hw ha, Real.log_div ha hw]
      field_simp [hw]; ring

private lemma single_step_subtractive_entropy_le {Ω YW : Type*} {m : ℕ} [MeasurableSpace Ω]
    [NeZero m] [MeasurableSpace (ZMod m)] [MeasurableSingletonClass (ZMod m)]
    [Fintype YW] [MeasurableSpace YW] [MeasurableSingletonClass YW]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ZMod m} (hU : AEMeasurable U μ) {W : Ω → YW} (hW : AEMeasurable W μ)
    {ρ : ZMod m → ℝ} (hρ0 : ρ 0 = 0) (hρ_nonneg : ∀ u, 0 ≤ ρ u)
    {Λ : ZMod m → ZMod m → ℝ} (hSub : ∀ x xHat, Λ x xHat = ρ (x - xHat)) (f : YW → ZMod m) :
    0 ≤ ∫ ω, Λ (U ω) (f (W ω)) ∂μ ∧
      condEntropyRVReal U W μ ≤ maxEntropyAtDistortion ρ (∫ ω, Λ (U ω) (f (W ω)) ∂μ) := by
  let d : YW → ℝ := fun w ↦ ∑ x : ZMod m, condProbVec μ U W w x * ρ (x - f w)
  have hd_nonneg : ∀ w, 0 ≤ d w := fun w ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (condProbVec_nonneg μ U W w x) (hρ_nonneg _)
  have hint_eq : ∫ ω, Λ (U ω) (f (W ω)) ∂μ = ∑ w : YW, probVec μ W w * d w := by
    have h1 : (fun ω ↦ Λ (U ω) (f (W ω))) = fun ω ↦ ρ ((U ω, W ω).1 - f (U ω, W ω).2) :=
      funext fun ω ↦ hSub (U ω) (f (W ω))
    rw [h1, integral_comp_eq_sum (hU.prodMk hW) (fun p ↦ ρ (p.1 - f p.2)),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : probVec μ W w = 0
    · rw [hw, zero_mul]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [probVec_pair_eq_zero_of_snd U W (by simpa [probVec_apply] using hw) x, zero_mul]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hw' : μ.real {ω | W ω = w} ≠ 0 := by simpa [probVec_apply] using hw
      rw [probVec_apply, probVec_apply, condProbVec_apply, ← mul_assoc, mul_div_cancel₀ _ hw']
      congr 2; ext ω; simp [Prod.ext_iff]
  refine ⟨hint_eq ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (probVec_nonneg μ W w) (hd_nonneg w), ?_⟩
  have hfiber_le : ∀ (w : YW) (hw : probVec μ W w ≠ 0),
      pmfShannonEntropyReal (condFiberPMF hU W hw) ≤ maxEntropyAtDistortion ρ (d w) :=
    fun w hw ↦ by
      let p := condFiberPMF hU W hw
      let e := Equiv.subRight (f w)
      let q := p.map e
      have hq_apply : ∀ u : ZMod m, (q u).toReal = condProbVec μ U W w (e.symm u) := fun u ↦ by
        rw [show q u = p (e.symm u) by
          rw [PMF.map_apply, tsum_eq_single (e.symm u) fun x hx ↦ ?_]
          · simp [e.apply_symm_apply]
          · by_cases h : u = e x
            · exact absurd (e.symm_apply_eq.mpr h).symm hx
            · simp [h],
          toReal_condFiberPMF hU W hw]
      have hq_dist : ∑ u : ZMod m, (q u).toReal * ρ u = d w :=
        (Finset.sum_congr rfl fun u _ ↦ by
          rw [hq_apply u]; exact congrArg (condProbVec μ U W w (e.symm u) * ρ ·)
            (e.apply_symm_apply u).symm).trans
          (e.symm.sum_comp fun x ↦ condProbVec μ U W w x * ρ (e x))
      rw [← pmfShannonEntropyReal_map_of_injective p e.injective]
      exact le_maxEntropyAtDistortion hq_dist.le
  rw [condEntropyRVReal_eq_sum_condFiberPMF hU hW, hint_eq]
  calc ∑ w : YW, (if hw : probVec μ W w ≠ 0 then
          probVec μ W w * pmfShannonEntropyReal (condFiberPMF hU W hw) else 0)
      ≤ ∑ w : YW, probVec μ W w • maxEntropyAtDistortion ρ (d w) :=
        Finset.sum_le_sum fun w _ ↦ by
          simp only [smul_eq_mul]
          split_ifs with hw
          · exact mul_le_mul_of_nonneg_left (hfiber_le w hw) (probVec_nonneg μ W w)
          · push Not at hw; rw [hw, zero_mul]
    _ ≤ maxEntropyAtDistortion ρ (∑ w : YW, probVec μ W w • d w) :=
        (concaveOn_maxEntropyAtDistortion hρ0).le_map_sum
          (fun w _ ↦ probVec_nonneg μ W w) (sum_probVec_eq_one hW) (fun w _ ↦ hd_nonneg w)
    _ = maxEntropyAtDistortion ρ (∑ w : YW, probVec μ W w * d w) := by simp [smul_eq_mul]

/-- Information-theoretic lower bound on the Bayes-optimal average expected loss over `ZMod m`
with arbitrary signed integer offset `l : ℤ` under any nonnegative subtractive loss
`Λ x xHat = ρ (x - xHat)` with `ρ 0 = 0`. -/
theorem subtractive_opt_offset_loss_ge {Ω AZ : Type*} {m n : ℕ} [MeasurableSpace Ω] [NeZero m]
    [MeasurableSpace (ZMod m)] [MeasurableSingletonClass (ZMod m)] [Fintype AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ZMod m} (hX : ∀ t, AEMeasurable (X t) μ)
    {Z : ℕ → Ω → AZ} (hZ : ∀ t, AEMeasurable (Z t) μ)
    {ρ : ZMod m → ℝ} (hρ0 : ρ 0 = 0) (hρ_nonneg : ∀ u, 0 ≤ ρ u)
    {Λ : ZMod m → ZMod m → ℝ} (hSub : ∀ x xHat, Λ x xHat = ρ (x - xHat)) (hn : 0 < n) (l : ℤ) :
    invMaxEntropyAtDistortion ρ ((n : ℝ)⁻¹ * causalCondEntropy μ X Z n l) ≤
      (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω,
        Λ (X t.1 ω) (optProcessOffsetFilter μ Λ X Z t.1 l
          (fun j : Fin (offsetWindowLen t.1 l) ↦ Z j.1 ω)) ∂μ := by
  let D : Fin n → ℝ := fun t ↦ ∫ ω, Λ (X t.1 ω)
    (optProcessOffsetFilter μ Λ X Z t.1 l (fun j : Fin (offsetWindowLen t.1 l) ↦ Z j.1 ω)) ∂μ
  have hstep : ∀ t : Fin n, 0 ≤ D t ∧
      condEntropyRVReal (X t.1) (fun ω (j : Fin (offsetWindowLen t.1 l)) ↦ Z j.1 ω) μ ≤
        maxEntropyAtDistortion ρ (D t) := fun t ↦
    single_step_subtractive_entropy_le (hX t.1)
      (AEMeasurable.of_eval fun j : Fin (offsetWindowLen t.1 l) ↦ hZ j.1)
      hρ0 hρ_nonneg hSub (optProcessOffsetFilter μ Λ X Z t.1 l)
  refine invMaxEntropyAtDistortion_le_of_le
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (hstep t).1)) ?_
  have hcausal_le : causalCondEntropy μ X Z n l ≤ ∑ t : Fin n,
      condEntropyRVReal (X t.1) (fun ω (j : Fin (offsetWindowLen t.1 l)) ↦ Z j.1 ω) μ := by
    rw [causalCondEntropy_def]
    exact Finset.sum_le_sum fun t _ ↦
      condEntropyRVReal_prod_right_le (hX t.1) (AEMeasurable.of_eval fun i : Fin t.1 ↦ hX i.1)
        (AEMeasurable.of_eval fun j : Fin (offsetWindowLen t.1 l) ↦ hZ j.1)
  have hw_sum : ∑ _t : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  calc (n : ℝ)⁻¹ * causalCondEntropy μ X Z n l
      ≤ (n : ℝ)⁻¹ * ∑ t : Fin n,
          condEntropyRVReal (X t.1) (fun ω (j : Fin (offsetWindowLen t.1 l)) ↦ Z j.1 ω) μ :=
        mul_le_mul_of_nonneg_left hcausal_le (by positivity)
    _ ≤ ∑ t : Fin n, (n : ℝ)⁻¹ • maxEntropyAtDistortion ρ (D t) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ ↦ by
          simp only [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hstep t).2 (by positivity)
    _ ≤ maxEntropyAtDistortion ρ (∑ t : Fin n, (n : ℝ)⁻¹ • D t) :=
        (concaveOn_maxEntropyAtDistortion hρ0).le_map_sum
          (fun _ _ ↦ by positivity) hw_sum (fun t _ ↦ (hstep t).1)
    _ = maxEntropyAtDistortion ρ ((n : ℝ)⁻¹ * ∑ t : Fin n, D t) := by
        simp [smul_eq_mul, Finset.mul_sum]

/-- Bayes-optimal full-block denoiser $\hat{X}_t^{\mathrm{opt}}(Z^n) = \hat{X}_B(P_{X_t \mid Z^n})$
estimating `X t` from the complete observation block `Z : Fin n → Ω → AZ`. -/
noncomputable def optFullDenoiser {Ω AX AZ AHat : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat] (μ : Measure Ω) (Λ : AX → AHat → ℝ)
    (X : Fin n → Ω → AX) (Z : Fin n → Ω → AZ) (t : Fin n) (z : Fin n → AZ) : AHat :=
  bayesEstimator Λ (condProbVec μ (X t) (fun ω i ↦ Z i ω) z)

lemma optFullDenoiser_def {Ω AX AZ AHat : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat] (μ : Measure Ω) (Λ : AX → AHat → ℝ)
    (X : Fin n → Ω → AX) (Z : Fin n → Ω → AZ) (t : Fin n) (z : Fin n → AZ) :
    optFullDenoiser μ Λ X Z t z = bayesEstimator Λ (condProbVec μ (X t) (fun ω i ↦ Z i ω) z) := by
  unfold optFullDenoiser; rfl

private lemma condEntropyRVReal_pi_fin {Ω AX YW : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype YW] [MeasurableSpace YW] [MeasurableSingletonClass YW]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → AX} (hX : ∀ t, AEMeasurable (X t) μ) {W : Ω → YW} (hW : AEMeasurable W μ) :
    condEntropyRVReal (fun ω (t : Fin n) ↦ X t ω) W μ = ∑ t : Fin n, condEntropyRVReal (X t)
      (fun ω ↦ (fun i : Fin t.1 ↦ X ⟨i.1, i.2.trans t.2⟩ ω, W ω)) μ := by
  induction n with
  | zero =>
    have hconst : (fun ω (t : Fin 0) ↦ X t ω) = fun _ ↦ (default : Fin 0 → AX) :=
      funext fun _ ↦ funext fun t ↦ t.elim0
    rw [hconst, condEntropyRVReal_const_left _ hW, Finset.univ_eq_empty, Finset.sum_empty]
  | succ k ih =>
    let e : (Fin (k + 1) → AX) ≃ᵐ AX × (Fin k → AX) :=
      ⟨(Fin.snocEquiv fun _ : Fin (k + 1) ↦ AX).symm, Measurable.of_discrete,
        Measurable.of_discrete⟩
    have he : condEntropyRVReal (fun ω (t : Fin (k + 1)) ↦ X t ω) W μ =
        condEntropyRVReal (fun ω ↦ (X (Fin.last k) ω, fun j : Fin k ↦ X j.castSucc ω)) W μ := by
      rw [show (fun ω ↦ (X (Fin.last k) ω, fun j : Fin k ↦ X j.castSucc ω)) =
          e ∘ fun ω (t : Fin (k + 1)) ↦ X t ω by funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hX) hW).symm
    rw [he, condEntropyRVReal_prod_left (hX (Fin.last k))
      (AEMeasurable.of_eval fun j : Fin k ↦ hX j.castSucc) hW,
      ih (fun j ↦ hX j.castSucc), Fin.sum_univ_castSucc]
    rfl

/-- Information-theoretic lower bound on the Bayes-optimal full-block denoiser over `ZMod m`
under any nonnegative subtractive loss `Λ x xHat = ρ (x - xHat)` with `ρ 0 = 0`:
$\phi^{-1}(\frac{1}{n} H(X^n \mid Z^n)) \le \frac{1}{n} \sum_{t=0}^{n-1}
\mathbb{E}[\Lambda(X_t, \hat{X}_t^{\mathrm{opt}}(Z^n))]$. -/
theorem subtractive_opt_full_loss_ge {Ω AZ : Type*} {m n : ℕ} [MeasurableSpace Ω] [NeZero m]
    [MeasurableSpace (ZMod m)] [MeasurableSingletonClass (ZMod m)] [Fintype AZ] [Nonempty AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → ZMod m} (hX : ∀ t, AEMeasurable (X t) μ)
    {Z : Fin n → Ω → AZ} (hZ : ∀ t, AEMeasurable (Z t) μ)
    {ρ : ZMod m → ℝ} (hρ0 : ρ 0 = 0) (hρ_nonneg : ∀ u, 0 ≤ ρ u)
    {Λ : ZMod m → ZMod m → ℝ} (hSub : ∀ x xHat, Λ x xHat = ρ (x - xHat)) (hn : 0 < n) :
    invMaxEntropyAtDistortion ρ
        ((n : ℝ)⁻¹ * condEntropyRVReal (fun ω i ↦ X i ω) (fun ω i ↦ Z i ω) μ) ≤
      (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω, Λ (X t ω) (optFullDenoiser μ Λ X Z t (fun i ↦ Z i ω)) ∂μ := by
  let z₀ : AZ := Classical.arbitrary AZ
  let X' : ℕ → Ω → ZMod m := fun k ω ↦ if hk : k < n then X ⟨k, hk⟩ ω else 0
  let Z' : ℕ → Ω → AZ := fun k ω ↦ if hk : k < n then Z ⟨k, hk⟩ ω else z₀
  have hX' : ∀ k, AEMeasurable (X' k) μ := fun k ↦ by
    dsimp [X']; split_ifs with hk <;> [exact hX ⟨k, hk⟩; exact aemeasurable_const]
  have hZ' : ∀ k, AEMeasurable (Z' k) μ := fun k ↦ by
    dsimp [Z']; split_ifs with hk <;> [exact hZ ⟨k, hk⟩; exact aemeasurable_const]
  have hthm := subtractive_opt_offset_loss_ge hX' hZ' hρ0 hρ_nonneg hSub hn (n : ℤ)
  have hcausal_eq : causalCondEntropy μ X' Z' n (n : ℤ) =
      condEntropyRVReal (fun ω i ↦ X i ω) (fun ω i ↦ Z i ω) μ := by
    rw [causalCondEntropy_def, condEntropyRVReal_pi_fin hX (AEMeasurable.of_eval hZ)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hXt : X' t.1 = X t := by ext ω; simp [X', t.2]
    rw [hXt]
    let V₁ : Ω → (Fin t.1 → ZMod m) × (Fin (offsetWindowLen t.1 (n : ℤ)) → AZ) :=
      fun ω ↦ (fun i : Fin t.1 ↦ X' i.1 ω, fun j : Fin (offsetWindowLen t.1 (n : ℤ)) ↦ Z' j.1 ω)
    let V₂ : Ω → (Fin t.1 → ZMod m) × (Fin n → AZ) :=
      fun ω ↦ (fun i : Fin t.1 ↦ X ⟨i.1, i.2.trans t.2⟩ ω, fun i : Fin n ↦ Z i ω)
    have hV₁ : AEMeasurable V₁ μ := (AEMeasurable.of_eval fun i : Fin t.1 ↦ hX' i.1).prodMk
      (AEMeasurable.of_eval fun j : Fin (offsetWindowLen t.1 (n : ℤ)) ↦ hZ' j.1)
    have hV₂ : AEMeasurable V₂ μ :=
      (AEMeasurable.of_eval fun i : Fin t.1 ↦ hX ⟨i.1, i.2.trans t.2⟩).prodMk
        (AEMeasurable.of_eval hZ)
    let f₁ : (Fin t.1 → ZMod m) × (Fin (offsetWindowLen t.1 (n : ℤ)) → AZ) →
        (Fin t.1 → ZMod m) × (Fin n → AZ) :=
      fun p ↦ (p.1, fun i ↦ p.2 ⟨i.1, by rw [offsetWindowLen_natCast]; omega⟩)
    let f₂ : (Fin t.1 → ZMod m) × (Fin n → AZ) →
        (Fin t.1 → ZMod m) × (Fin (offsetWindowLen t.1 (n : ℤ)) → AZ) :=
      fun p ↦ (p.1, fun j ↦ if hj : j.1 < n then p.2 ⟨j.1, hj⟩ else z₀)
    have hf₁ : f₁ ∘ V₁ = V₂ := by
      ext ω i <;> [simp [f₁, V₁, V₂, X', i.2.trans t.2]; simp [f₁, V₁, V₂, Z']]
    have hf₂ : f₂ ∘ V₂ = V₁ := by
      ext ω i <;> [simp [f₂, V₁, V₂, X', i.2.trans t.2]; dsimp [f₂, V₁, V₂, Z']]
    change condEntropyRVReal (X t) V₁ μ = condEntropyRVReal (X t) V₂ μ
    exact le_antisymm
      (hf₁ ▸ condEntropyRVReal_le_comp_right (hX t) hV₁ Measurable.of_discrete)
      (hf₂ ▸ condEntropyRVReal_le_comp_right (hX t) hV₂ Measurable.of_discrete)
  have hloss_eq : ∀ (t : Fin n) (ω₀ : Ω),
      Λ (X' t.1 ω₀) (optProcessOffsetFilter μ Λ X' Z' t.1 (n : ℤ)
        (fun j : Fin (offsetWindowLen t.1 (n : ℤ)) ↦ Z' j.1 ω₀)) =
        Λ (X t ω₀) (optFullDenoiser μ Λ X Z t (fun i ↦ Z i ω₀)) := fun t ω₀ ↦ by
    have hXt : X' t.1 = X t := by ext ω; simp [X', t.2]
    rw [optProcessOffsetFilter_def, optFullDenoiser_def, hXt]
    congr 2; ext x; simp only [condProbVec_apply]
    have hev : ∀ ω, ((fun j : Fin (offsetWindowLen t.1 (n : ℤ)) ↦ Z' j.1 ω) =
          fun j ↦ Z' j.1 ω₀) ↔ (fun i : Fin n ↦ Z i ω) = fun i ↦ Z i ω₀ := fun ω ↦ by
      simp only [funext_iff, Z']
      refine ⟨fun h i ↦ by simpa [i.2] using h ⟨i.1, by rw [offsetWindowLen_natCast]; omega⟩,
        fun h j ↦ by split_ifs with hj <;> [exact h ⟨j.1, hj⟩; rfl]⟩
    congr 1 <;> congr 1 <;> ext ω <;> simp [hev ω]
  simpa only [hcausal_eq, hloss_eq] using hthm

end SubtractiveLowerBounds

/-! ### 3. Binary Hamming maximum-entropy curve -/

section BinaryHamming

/-- Binary Hamming distortion profile $\rho(u) = \mathbf{1}_{u \ne 0}$ on `ZMod 2`. -/
def binaryHammingDistortion : ZMod 2 → ℝ := fun u ↦ if u = 0 then 0 else 1

lemma binaryHammingDistortion_def :
    binaryHammingDistortion = fun u : ZMod 2 ↦ if u = 0 then 0 else 1 := by
  unfold binaryHammingDistortion; rfl

private lemma sum_zmod_two (f : ZMod 2 → ℝ) : ∑ u : ZMod 2, f u = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- Closed-form natural-logarithm evaluation of `maxEntropyAtDistortion` for
`binaryHammingDistortion`: for `0 ≤ D`, $\phi(D) = h_{\mathrm{bin}}(D)$ if $D \le \tfrac{1}{2}$
and $\log 2$ otherwise. -/
theorem maxEntropyAtDistortion_binary_hamming {D : ℝ} (hD : 0 ≤ D) :
    maxEntropyAtDistortion binaryHammingDistortion D =
      if D ≤ 1 / 2 then Real.binEntropy D else Real.log 2 := by
  have hρ0 : binaryHammingDistortion 0 = 0 := by simp [binaryHammingDistortion_def]
  have hρ1 : binaryHammingDistortion 1 = 1 := by
    rw [binaryHammingDistortion_def]; simp [show (1 : ZMod 2) ≠ 0 by decide]
  have havg : maxDistortionAvg binaryHammingDistortion = 1 / 2 := by
    rw [maxDistortionAvg_def, sum_zmod_two, hρ0, hρ1]; norm_num
  split_ifs with hD_half
  · refine le_antisymm ?_ ?_
    · obtain ⟨p, hp_dist, hp_ent⟩ := exists_pmf_achieving_maxEntropyAtDistortion hρ0 hD
      rw [← hp_ent, pmfShannonEntropyReal_def, sum_zmod_two]
      have hsum1 : (p 0).toReal + (p 1).toReal = 1 :=
        (sum_zmod_two fun u ↦ (p u).toReal).symm.trans p.sum_toReal_eq_one
      have hp1_le : (p 1).toReal ≤ D := by
        rwa [sum_zmod_two, hρ0, hρ1, mul_zero, zero_add, mul_one] at hp_dist
      rw [show (p 0).toReal = 1 - (p 1).toReal by linarith, add_comm,
        ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      exact Real.binEntropy_strictMonoOn.monotoneOn
        ⟨ENNReal.toReal_nonneg, hp1_le.trans (by linarith)⟩ ⟨hD, by linarith⟩ hp1_le
    · let w : ZMod 2 → ℝ := fun u ↦ if u = 0 then 1 - D else D
      have hw : w ∈ simplexSet 2 := ⟨fun u ↦ by dsimp [w]; split_ifs <;> linarith,
        by rw [sum_zmod_two]; simp [w, show (1 : ZMod 2) ≠ 0 by decide]⟩
      let p := pmfOfSimplex hw
      have hp_dist : ∑ u : ZMod 2, (p u).toReal * binaryHammingDistortion u ≤ D := by
        rw [sum_zmod_two, toReal_pmfOfSimplex hw 0, toReal_pmfOfSimplex hw 1, hρ0, hρ1]
        simp [w, show (1 : ZMod 2) ≠ 0 by decide]
      have hp_ent : pmfShannonEntropyReal p = Real.binEntropy D := by
        rw [pmfShannonEntropyReal_pmfOfSimplex hw, sum_zmod_two,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
        simp [w, show (1 : ZMod 2) ≠ 0 by decide]
      exact hp_ent ▸ le_maxEntropyAtDistortion hp_dist
  · push Not at hD_half
    simpa using maxEntropyAtDistortion_eq_log_of_ge (ρ := binaryHammingDistortion)
      (by linarith [havg])

/-- Base-2 (in bits) binary Hamming maximum-entropy formula: for `0 ≤ D`,
$\phi(D) / \log 2 = -D \log_2 D - (1 - D) \log_2 (1 - D)$ if $D \le \tfrac{1}{2}$ and `1`
otherwise. -/
theorem maxEntropyAtDistortion_binary_hamming_bits {D : ℝ} (hD : 0 ≤ D) :
    maxEntropyAtDistortion binaryHammingDistortion D / Real.log 2 =
      if D ≤ 1 / 2 then -D * Real.logb 2 D - (1 - D) * Real.logb 2 (1 - D) else 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [maxEntropyAtDistortion_binary_hamming hD]
  split_ifs with hD_half
  · rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      Real.logb, Real.logb]
    field_simp [hlog2]; ring
  · exact div_self hlog2

end BinaryHamming

end Papers.arxiv_2501_10609
