module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muthu Chidambaram, Rong Ge, "Reassessing
   How to Compare and Improve the Calibration of Machine Learning Models", arXiv:2406.04068
   (v1), https://arxiv.org/abs/2406.04068v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04068.KernelRegressionDenom
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.StrongLaw

/-!
# 1D Fractal-Support Counterexample to `theoremdevroye`

This module constructs an explicit 1-dimensional counterexample showing that the stated
hypotheses of `theoremdevroye` (`iclr2025_conference.tex:514-539`,
`arXiv:2406.04068v1`) do not imply uniform a.s. convergence of the Nadaraya–Watson estimator
without an additional support-regularity hypothesis (such as `IsAhlforsRegularDist`) or compact
kernel support.

## Main declarations

- `suppCeL`, `suppCeK`: 1D radial kernel $K(x) = (1 + \|x\|)^{-2}$ satisfying `IsRepairedKernel 1`
  and `IsPaperKernel 1`.
- `suppCeSigma`: bandwidth sequence $\sigma_n = (n + 1)^{-1/4}$ satisfying $\sigma_n > 0$,
  $\sigma_n \to 0$, and $n \sigma_n^2 / \log n \to \infty$.
- `suppCeIsland`, `suppCeRealSet`, `suppCeSet`, `suppCePX`, `suppCeP`: compact fractal-island
  support $[0, 1/2] \cup \{1\} \cup \bigcup_{k \ge 30} I_k$ with uniform density and zero noise,
  satisfying `IsPaperDist 1 suppCeP`.
- `suppCe_essSup_eventually_ge`, `suppCe_not_tendsto_zero`, `suppCe_fails_convergence`: almost
  surely under standard Lean axioms, the essential supremum of $|\hat{m}_{\sigma_n}(x) - m(x)|$
  stays at least $1/8$ for all large $n$, so it does not converge to $0$.

## Source correspondence

- `iclr2025_conference.tex:514-539` (`kernelassumpt`, `distassumpt`, `theoremdevroye`).

## Formalization Notes

Even in dimension $d = 1$ (where $u L(u) \to 0$ and $u^d L(u) \to 0$ coincide), `theoremdevroye`
requires either support regularity on $\mathrm{supp}(\pi_X)$ or compactly supported $K$;
otherwise thin islands accumulating at $1$ trap nonlocal kernel tail mass from $[0, 1/2]$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section CounterexampleDefs

/-- Radial kernel profile $L(u) = (1 + \max(u, 0))^{-2}$ (without `rpow`). -/
noncomputable def suppCeL (u : ℝ) : ℝ := ((1 + max u 0) ^ 2)⁻¹

lemma suppCeL_def (u : ℝ) : suppCeL u = ((1 + max u 0) ^ 2)⁻¹ := rfl

/-- 1D radial kernel $K(x) = L(\|x\|)$ for the support counterexample. -/
noncomputable def suppCeK (x : EuclideanSpace ℝ (Fin 1)) : ℝ := suppCeL ‖x‖

lemma suppCeK_def (x : EuclideanSpace ℝ (Fin 1)) : suppCeK x = suppCeL ‖x‖ := rfl

/-- Bandwidth schedule $\sigma_n = (n + 1)^{-1/4}$. -/
noncomputable def suppCeSigma (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))

lemma suppCeSigma_def (n : ℕ) : suppCeSigma n = ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := rfl

/-- Thin island $I_k = [1 - 2^{-k}, 1 - 2^{-k} + 2^{-k^2}]$ accumulating at $1$. -/
noncomputable def suppCeIsland (k : ℕ) : Set ℝ :=
  Set.Icc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ (k ^ 2))

lemma suppCeIsland_def (k : ℕ) :
    suppCeIsland k =
      Set.Icc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ (k ^ 2)) := rfl

/-- 1D real support set $[0, 1/2] \cup \{1\} \cup \bigcup_{k \ge 30} I_k$. -/
noncomputable def suppCeRealSet : Set ℝ :=
  Set.Icc 0 (1 / 2) ∪ {1} ∪ ⋃ (k : ℕ) (_ : 30 ≤ k), suppCeIsland k

lemma suppCeRealSet_def :
    suppCeRealSet = Set.Icc 0 (1 / 2) ∪ {1} ∪ ⋃ (k : ℕ) (_ : 30 ≤ k), suppCeIsland k := rfl

/-- Support set in `EuclideanSpace ℝ (Fin 1)` corresponding to `suppCeRealSet`. -/
noncomputable def suppCeSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  euclidean1DEquiv ⁻¹' suppCeRealSet

lemma suppCeSet_def : suppCeSet = euclidean1DEquiv ⁻¹' suppCeRealSet := rfl

/-- Uniform probability measure on `suppCeSet` with density `(volume.real suppCeRealSet)⁻¹`. -/
noncomputable def suppCePX : Measure (EuclideanSpace ℝ (Fin 1)) :=
  let _ := Classical.propDecidable
  volume.withDensity
    (fun x ↦ ENNReal.ofReal (if x ∈ suppCeSet then (volume.real suppCeRealSet)⁻¹ else 0))

lemma suppCePX_def :
    suppCePX =
      let _ := Classical.propDecidable
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (if x ∈ suppCeSet then (volume.real suppCeRealSet)⁻¹ else 0)) :=
  rfl

/-- Joint noiseless probability measure on `EuclideanSpace ℝ (Fin 1) × ℝ` with $Y = X_0$. -/
noncomputable def suppCeP : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
  suppCePX.map (fun x ↦ (x, x 0))

lemma suppCeP_def : suppCeP = suppCePX.map (fun x ↦ (x, x 0)) := rfl

end CounterexampleDefs

section SupportGeometry

private lemma inv_two_pow_anti {a b : ℕ} (h : a ≤ b) : (2 : ℝ)⁻¹ ^ b ≤ (2 : ℝ)⁻¹ ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private lemma inv_two_pow_strict {a b : ℕ} (h : a < b) : (2 : ℝ)⁻¹ ^ b < (2 : ℝ)⁻¹ ^ a :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

private lemma suppCeIsland_bounds {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ)⁻¹ ^ (k ^ 2) ≤ (2 : ℝ)⁻¹ ^ (k + 2) ∧
      (2 : ℝ)⁻¹ ^ (k ^ 2) < (2 : ℝ)⁻¹ ^ (k + 1) :=
  ⟨inv_two_pow_anti (by nlinarith), inv_two_pow_strict (by nlinarith)⟩

lemma suppCeIsland_subset_Ioo {k : ℕ} (hk : 30 ≤ k) :
    suppCeIsland k ⊆ Set.Ioo (7 / 8 : ℝ) 1 := by
  intro y hy
  rw [suppCeIsland_def, Set.mem_Icc] at hy
  have hlt1 := (suppCeIsland_bounds (by omega : 2 ≤ k)).2
  have hlt2 := inv_two_pow_strict (by omega : k < k + 1)
  have h30 := inv_two_pow_anti hk
  have h3 := inv_two_pow_strict (by omega : 3 < 30)
  have hpow3 : (2 : ℝ)⁻¹ ^ 3 = (1 / 8 : ℝ) := by norm_num
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma suppCeIsland_gap {j k : ℕ} (hj : 30 ≤ j) (hjk : j < k) {y x : ℝ}
    (hy : y ∈ suppCeIsland j) (hx : x ∈ suppCeIsland k) :
    (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ x - y := by
  rw [suppCeIsland_def, Set.mem_Icc] at hy hx
  have hjb := (suppCeIsland_bounds (by omega : 2 ≤ j)).1
  have hjk1 : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) := inv_two_pow_anti (by omega)
  have hp1 : (2 : ℝ)⁻¹ ^ (j + 1) = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ j := by rw [pow_succ']; norm_num
  have hp2 : (2 : ℝ)⁻¹ ^ (j + 2) = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ j := by
    rw [show j + 2 = j + 1 + 1 by omega, pow_succ', pow_succ']; ring
  linarith [hy.2, hx.1]

lemma pairwise_disjoint_suppCeIsland :
    Set.Pairwise (Set.Ici 30) (fun j k ↦ Disjoint (suppCeIsland j) (suppCeIsland k)) := by
  intro j hj k hk hne
  rw [Set.disjoint_left]
  intro z hzj hzk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [suppCeIsland_gap hj hlt hzj hzk,
      show (0 : ℝ) < (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ j by positivity]
  · linarith [suppCeIsland_gap hk hgt hzk hzj,
      show (0 : ℝ) < (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k by positivity]

lemma suppCeRealSet_subset_Icc : suppCeRealSet ⊆ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  rw [suppCeRealSet_def] at hy
  rcases hy with (hy0 | rfl) | hyi
  · exact ⟨hy0.1, hy0.2.trans (by norm_num)⟩
  · exact ⟨by norm_num, le_rfl⟩
  · obtain ⟨k, hk, hyk⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hyi
    have hsub := suppCeIsland_subset_Ioo hk hyk
    exact ⟨(by norm_num : (0 : ℝ) ≤ 7 / 8).trans hsub.1.le, hsub.2.le⟩

/-- `suppCeRealSet` is closed in `ℝ`. -/
theorem isClosed_suppCeRealSet : IsClosed suppCeRealSet := by
  have htail : IsClosed ({1} ∪ ⋃ (k : ℕ) (_ : 30 ≤ k), suppCeIsland k) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
      exists_prop, not_or, not_exists, not_and] at hy
    rcases hy with ⟨hy1, hyk⟩
    rcases lt_or_gt_of_ne hy1 with hlt | hgt
    · have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N0, hN0⟩ :=
        (htend.eventually (gt_mem_nhds (sub_pos.mpr hlt))).exists_forall_of_atTop
      let N : ℕ := max 30 N0
      have hN_lt : (2 : ℝ)⁻¹ ^ N < 1 - y :=
        (inv_two_pow_anti (le_max_right 30 N0)).trans_lt (hN0 N0 le_rfl)
      let S : Set ℝ := ⋃ k ∈ Finset.Ico 30 N, suppCeIsland k
      have hS_closed : IsClosed S :=
        (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦ by
          rw [suppCeIsland_def]; exact isClosed_Icc
      let U : Set ℝ := Set.Iio (1 - (2 : ℝ)⁻¹ ^ N) ∩ Sᶜ
      have hyU : y ∈ U := ⟨Set.mem_Iio.mpr (by linarith [hN_lt]), fun h ↦ by
        simp only [S, Set.mem_iUnion, Finset.mem_Ico] at h
        obtain ⟨k, hk, hzk⟩ := h
        exact hyk k hk.1 hzk⟩
      refine Filter.mem_of_superset ((isOpen_Iio.inter hS_closed.isOpen_compl).mem_nhds hyU) ?_
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
        exists_prop, not_or, not_exists, not_and]
      have hz1 : z < 1 - (2 : ℝ)⁻¹ ^ N := hz.1
      refine ⟨by linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ N by positivity], fun k hk hzk ↦ ?_⟩
      by_cases hkN : k < N
      · exact hz.2 (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hk, hkN⟩) hzk)
      · have hle := inv_two_pow_anti (le_of_not_gt hkN)
        rw [suppCeIsland_def, Set.mem_Icc] at hzk
        linarith
    · refine Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgt) fun z hz ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
        exists_prop, not_or, not_exists, not_and]
      have hz1 : 1 < z := Set.mem_Ioi.mp hz
      exact ⟨hz1.ne', fun k hk hzk ↦ by
        linarith [(suppCeIsland_subset_Ioo hk hzk).2]⟩
  rw [suppCeRealSet_def, Set.union_assoc]
  exact isClosed_Icc.union htail

/-- `suppCeRealSet` is compact in `ℝ`. -/
theorem isCompact_suppCeRealSet : IsCompact suppCeRealSet :=
  isCompact_Icc.of_isClosed_subset isClosed_suppCeRealSet suppCeRealSet_subset_Icc

lemma isClosed_suppCeSet : IsClosed suppCeSet :=
  isClosed_suppCeRealSet.preimage euclidean1DEquiv.continuous

/-- `suppCeSet` is compact in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isCompact_suppCeSet : IsCompact suppCeSet := by
  have heq : suppCeSet = euclidean1DEquiv.symm '' suppCeRealSet := by
    ext x
    simp only [suppCeSet_def, Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨euclidean1DEquiv x, hx, euclidean1DEquiv.symm_apply_apply x⟩,
      fun ⟨t, ht, htx⟩ ↦ by simpa [← htx] using ht⟩
  rw [heq]
  exact isCompact_suppCeRealSet.image euclidean1DEquiv.symm.continuous

/-- Lebesgue measure bounds `1 / 2 ≤ volume.real suppCeRealSet ≤ 1`. -/
theorem volumeReal_suppCeRealSet_bounds :
    1 / 2 ≤ volume.real suppCeRealSet ∧ volume.real suppCeRealSet ≤ 1 := by
  have hsub1 : Set.Icc (0 : ℝ) (1 / 2) ⊆ suppCeRealSet := fun y hy ↦ by
    rw [suppCeRealSet_def]; exact Or.inl (Or.inl hy)
  have hfin1 : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hfin : volume suppCeRealSet ≠ ⊤ :=
    ne_top_of_le_ne_top hfin1 (measure_mono suppCeRealSet_subset_Icc)
  have hhalf : volume.real (Set.Icc (0 : ℝ) (1 / 2)) = 1 / 2 := by
    rw [Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  have hone : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  exact ⟨hhalf ▸ measureReal_mono hsub1 hfin,
    (measureReal_mono suppCeRealSet_subset_Icc hfin1).trans_eq hone⟩

private lemma suppCePX_apply {s : Set (EuclideanSpace ℝ (Fin 1))} (hs : MeasurableSet s) :
    suppCePX s = ENNReal.ofReal (volume.real suppCeRealSet)⁻¹ * volume (s ∩ suppCeSet) := by
  classical
  rw [suppCePX_def, withDensity_apply _ hs]
  have hind :
      (fun x ↦ ENNReal.ofReal (if x ∈ suppCeSet then (volume.real suppCeRealSet)⁻¹ else 0)) =
      suppCeSet.indicator (fun _ ↦ ENNReal.ofReal (volume.real suppCeRealSet)⁻¹) := by
    ext x
    by_cases hx : x ∈ suppCeSet
    · simp only [hx, ↓reduceIte, Set.indicator_of_mem]
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_zero, Set.indicator_of_notMem, not_false_eq_true]
  rw [hind, setLIntegral_indicator isClosed_suppCeSet.measurableSet, setLIntegral_const,
    Set.inter_comm, mul_comm]

/-- `suppCePX` is a probability measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isProbabilityMeasure_suppCePX : IsProbabilityMeasure suppCePX := by
  refine ⟨?_⟩
  rw [suppCePX_apply MeasurableSet.univ, Set.univ_inter, suppCeSet_def,
    measurePreserving_euclidean1DEquiv.measure_preimage
      isClosed_suppCeRealSet.measurableSet.nullMeasurableSet]
  have hfin : volume suppCeRealSet ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono suppCeRealSet_subset_Icc)
  have hpos : 0 < volume.real suppCeRealSet :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le volumeReal_suppCeRealSet_bounds.1
  rw [← ENNReal.ofReal_toReal hfin, ← Measure.real_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- `suppCeP` is a probability measure on `EuclideanSpace ℝ (Fin 1) × ℝ`. -/
theorem isProbabilityMeasure_suppCeP : IsProbabilityMeasure suppCeP := by
  have : IsProbabilityMeasure suppCePX := isProbabilityMeasure_suppCePX
  have hpair : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x 0)) :=
    measurable_id.prodMk (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  rw [suppCeP_def]
  exact (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr inferInstance

lemma suppCeP_map_fst : suppCeP.map Prod.fst = suppCePX := by
  have hpair : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x 0)) :=
    measurable_id.prodMk (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  rw [suppCeP_def, Measure.map_map measurable_fst hpair]
  exact Measure.map_id

private lemma pos_volume_ball_inter_Icc {a b t r : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b)
    (hr : 0 < r) : 0 < volume (Metric.ball t r ∩ Set.Icc a b) := by
  let δ : ℝ := min (r / 2) ((b - a) / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos (sub_pos.mpr hab))
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hδab : δ ≤ (b - a) / 2 := min_le_right _ _
  by_cases hmid : t ≤ (a + b) / 2
  · have hsub : Set.Icc t (t + δ) ⊆ Metric.ball t r ∩ Set.Icc a b := fun u hu ↦ by
      refine ⟨?_, ht.1.trans hu.1, hu.2.trans (by linarith)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    calc (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
      _ = volume (Set.Icc t (t + δ)) := by rw [Real.volume_Icc, add_sub_cancel_left]
      _ ≤ volume (Metric.ball t r ∩ Set.Icc a b) := measure_mono hsub
  · have hmid' : (a + b) / 2 < t := lt_of_not_ge hmid
    have hsub : Set.Icc (t - δ) t ⊆ Metric.ball t r ∩ Set.Icc a b := fun u hu ↦ by
      refine ⟨?_, (by linarith : a ≤ t - δ).trans hu.1, hu.2.trans ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    calc (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
      _ = volume (Set.Icc (t - δ) t) := by rw [Real.volume_Icc, sub_sub_cancel]
      _ ≤ volume (Metric.ball t r ∩ Set.Icc a b) := measure_mono hsub

/-- Exact topological support of `suppCePX` equals `suppCeSet`. -/
theorem support_suppCePX : suppCePX.support = suppCeSet := by
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed isClosed_suppCeSet ?_
    rw [mem_ae_iff, suppCePX_apply isClosed_suppCeSet.measurableSet.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (suppCePX.mono hrU)
    change 0 < suppCePX (Metric.ball x r)
    rw [suppCePX_apply Metric.isOpen_ball.measurableSet]
    have hc₀_pos : 0 < ENNReal.ofReal (volume.real suppCeRealSet)⁻¹ :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr
        ((by norm_num : (0 : ℝ) < 1 / 2).trans_le volumeReal_suppCeRealSet_bounds.1))
    suffices hvol : 0 < volume (Metric.ball x r ∩ suppCeSet) from
      ENNReal.mul_pos hc₀_pos.ne' hvol.ne'
    have hpre : euclidean1DEquiv ⁻¹' (Metric.ball (euclidean1DEquiv x) r ∩ suppCeRealSet) =
        Metric.ball x r ∩ suppCeSet := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, suppCeSet_def, Metric.mem_ball]
      rw [euclidean1DEquiv.dist_eq]
    have hm1 : MeasurableSet (Metric.ball (euclidean1DEquiv x) r ∩ suppCeRealSet) :=
      Metric.isOpen_ball.measurableSet.inter isClosed_suppCeRealSet.measurableSet
    rw [← hpre, measurePreserving_euclidean1DEquiv.measure_preimage hm1.nullMeasurableSet]
    have hx_real : euclidean1DEquiv x ∈ suppCeRealSet := hx
    rw [suppCeRealSet_def] at hx_real
    rcases hx_real with (hx0 | hx1) | hxi
    · refine (pos_volume_ball_inter_Icc (by norm_num) hx0 hr).trans_le (measure_mono ?_)
      rw [suppCeRealSet_def]
      exact Set.inter_subset_inter_right _ fun y hy ↦ Or.inl (Or.inl hy)
    · rw [Set.mem_singleton_iff.mp hx1]
      have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hr)).exists_forall_of_atTop
      let k : ℕ := max 30 N
      have hkr := (inv_two_pow_anti (le_max_right 30 N)).trans_lt (hN N le_rfl)
      have hsub : suppCeIsland k ⊆ Metric.ball (1 : ℝ) r ∩ suppCeRealSet := fun y hy ↦ by
        refine ⟨?_, ?_⟩
        · have hy_lt : y < 1 := (suppCeIsland_subset_Ioo (le_max_left 30 N) hy).2
          rw [suppCeIsland_def, Set.mem_Icc] at hy
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1], by linarith⟩
        · rw [suppCeRealSet_def]
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, le_max_left 30 N, hy⟩)
      have hvol : 0 < volume (suppCeIsland k) := by
        rw [suppCeIsland_def, Real.volume_Icc, add_sub_cancel_left]
        exact ENNReal.ofReal_pos.mpr (by positivity)
      exact hvol.trans_le (measure_mono hsub)
    · obtain ⟨k, hk30, hxk⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hxi
      have hab : 1 - (2 : ℝ)⁻¹ ^ k < 1 - (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ (k ^ 2) := by
        linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k ^ 2) by positivity]
      refine (pos_volume_ball_inter_Icc hab hxk hr).trans_le (measure_mono ?_)
      rw [suppCeRealSet_def]
      exact Set.inter_subset_inter_right _ fun y hy ↦
        Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk30, hy⟩)

end SupportGeometry

local instance instIsProbabilityMeasureSuppCePX : IsProbabilityMeasure suppCePX :=
  isProbabilityMeasure_suppCePX

local instance instIsProbabilityMeasureSuppCeP : IsProbabilityMeasure suppCeP :=
  isProbabilityMeasure_suppCeP

section KernelDistBandwidth

/-- `suppCeK` satisfies `IsRepairedKernel 1`. -/
theorem isRepairedKernel_suppCeK : IsRepairedKernel 1 suppCeK := by
  refine ⟨suppCeL, 1, fun x ↦ ?_, fun _ ↦ rfl, ?_, ?_, 1, zero_lt_one, ?_⟩
  · rw [suppCeK_def, suppCeL_def, Set.mem_Icc]
    have hge1 : 1 ≤ 1 + max ‖x‖ 0 := by linarith [le_max_right ‖x‖ (0 : ℝ)]
    exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by nlinarith)⟩
  · intro u hu v hv huv
    rw [suppCeL_def, suppCeL_def, max_eq_left hu, max_eq_left hv]
    have hsq : (1 + u) ^ 2 ≤ (1 + v) ^ 2 := by nlinarith [Set.mem_Ici.mp hu]
    exact inv_anti₀ (by nlinarith [Set.mem_Ici.mp hu]) hsq
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [suppCeL_def]; positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_nn : 0 ≤ u := zero_le_one.trans hu
      have hsq : u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
      rw [pow_one, suppCeL_def, max_eq_left hu_nn]
      calc u * ((1 + u) ^ 2)⁻¹
          ≤ u * (u ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos (by linarith)) hsq) hu_nn
        _ = u⁻¹ := by field_simp [(by linarith : (0 : ℝ) < u).ne']
  · rw [suppCeL_def]; norm_num

/-- `suppCeK` satisfies `IsPaperKernel 1`. -/
theorem isPaperKernel_suppCeK : IsPaperKernel 1 suppCeK :=
  isRepairedKernel_suppCeK.toIsPaperKernel le_rfl

private lemma suppCeP_ae_snd_eq : ∀ᵐ z ∂suppCeP, z.2 = z.1 0 := by
  have hf_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x 0)) :=
    measurable_id.prodMk (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hm_set : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) × ℝ | z.2 = z.1 0} :=
    measurableSet_eq_fun measurable_snd
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_fst)
  rw [suppCeP_def, ae_map_iff hf_meas.aemeasurable hm_set]
  exact ae_of_all _ fun _ ↦ rfl

/-- `suppCeP` satisfies all distributional assumptions `IsPaperDist 1`. -/
theorem isPaperDist_suppCeP : IsPaperDist 1 suppCeP := by
  classical
  have hmap : suppCeP.map Prod.fst = suppCePX := suppCeP_map_fst
  have hsupp : (suppCeP.map Prod.fst).support = suppCeSet := hmap ▸ support_suppCePX
  have hcomp : IsCompact (suppCeP.map Prod.fst).support := hsupp ▸ isCompact_suppCeSet
  let c₀ : ℝ := (volume.real suppCeRealSet)⁻¹
  let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x ∈ suppCeSet then c₀ else 0
  let m : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hc₀_pos : 0 < c₀ :=
    inv_pos.mpr ((by norm_num : (0 : ℝ) < 1 / 2).trans_le volumeReal_suppCeRealSet_bounds.1)
  have hm_meas : Measurable m := (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hm_cont : ContinuousOn m (suppCeP.map Prod.fst).support :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousOn
  have hm_bdd : ∀ x ∈ (suppCeP.map Prod.fst).support, |m x| ≤ 1 := fun x hx ↦ by
    rw [hsupp, suppCeSet_def, Set.mem_preimage] at hx
    have hmem := suppCeRealSet_subset_Icc hx
    simp only [euclidean1DEquiv_apply, Set.mem_Icc] at hmem
    change |x 0| ≤ 1
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hce : suppCeP[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[suppCeP]
      fun z ↦ m z.1 := by
    have hcongr :=
      condExp_congr_ae (m := MeasurableSpace.comap Prod.fst inferInstance) suppCeP_ae_snd_eq
    have hsm : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ m z.1) :=
      (hm_meas.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    have hzm : ∀ᵐ z ∂suppCeP, |m z.1| ≤ 1 := by
      have hsub : ∀ᵐ z ∂suppCeP, z.1 ∈ (suppCeP.map Prod.fst).support := by
        rw [ae_iff]
        have hpre : {z : EuclideanSpace ℝ (Fin 1) × ℝ |
            ¬z.1 ∈ (suppCeP.map Prod.fst).support} =
            Prod.fst ⁻¹' (suppCeP.map Prod.fst).supportᶜ := rfl
        rw [hpre, ← Measure.map_apply measurable_fst Measure.isClosed_support.measurableSet.compl,
          Measure.measure_compl_support]
      filter_upwards [hsub] with z hz
      exact hm_bdd z.1 hz
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ m z.1) suppCeP :=
      Integrable.of_bound (hm_meas.comp measurable_fst).aestronglyMeasurable 1
        (by simpa [Real.norm_eq_abs] using hzm)
    exact hcongr.trans
      (condExp_of_stronglyMeasurable measurable_fst.comap_le hsm hint).eventuallyEq
  have hnoise : ∀ᵐ z ∂suppCeP, |z.2 - m z.1| ≤ 0 := by
    filter_upwards [suppCeP_ae_snd_eq] with z hz; simp [m, hz]
  refine ⟨hcomp, p, m, 1, 0, c₀, hc₀_pos, zero_le_one, le_rfl, fun x ↦ ?_, ?_, ?_, ?_,
    hm_meas, hm_cont, hm_bdd, hce, hnoise⟩
  · dsimp [p]; split_ifs <;> [exact hc₀_pos.le; exact le_rfl]
  · exact Measurable.ite isClosed_suppCeSet.measurableSet measurable_const measurable_const
  · rw [hmap, suppCePX_def]
  · intro x hx; rw [hsupp] at hx; dsimp [p]; simp only [hx, ↓reduceIte, le_rfl]

theorem suppCeSigma_pos (n : ℕ) : 0 < suppCeSigma n := by
  rw [suppCeSigma_def]; exact Real.rpow_pos_of_pos (by positivity) _

theorem suppCeSigma_le_one (n : ℕ) : suppCeSigma n ≤ 1 := by
  rw [suppCeSigma_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by norm_num)

theorem suppCeSigma_tendsto_zero : Tendsto suppCeSigma atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem suppCeSigma_bw :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (suppCeSigma n) ^ (2 * 1) / Real.log n) atTop atTop := by
  have hbase : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 4) * (n : ℝ) ^ (1 / 4 : ℝ))
      atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog_le : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hsig_sq : (suppCeSigma n) ^ (2 * 1) = ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [suppCeSigma_def, mul_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsig_lb : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (suppCeSigma n) ^ (2 * 1) := by
    rw [hsig_sq, ← Real.mul_rpow (by norm_num) hn_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hnum_lb : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (n : ℝ) * (suppCeSigma n) ^ (2 * 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hsig_lb hn_pos.le]
  have hrpow_id : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ) ^ (1 / 4 : ℝ) =
      (n : ℝ) ^ (1 / 4 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
    norm_num
  calc ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 4) * (n : ℝ) ^ (1 / 4 : ℝ)
      = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 4) *
          ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ) ^ (1 / 4 : ℝ)) := by rw [hrpow_id]
    _ = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) /
          (4 * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) / Real.log n :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
    _ ≤ (n : ℝ) * (suppCeSigma n) ^ (2 * 1) / Real.log n :=
        div_le_div_of_nonneg_right hnum_lb hlog_pos.le

end KernelDistBandwidth

section ProbabilisticEstimates

/-- Fixed $L^1$ majorant for the lower-island kernel weights:
$g(y) = \sum_{j \ge 30} 2^{2j} \mathbf{1}_{I_j}(y)$. -/
noncomputable def suppCeTailG (y : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  ∑' j : ℕ, if 30 ≤ j ∧ y ∈ suppCeIsland j then (2 : ℝ) ^ (2 * j) else 0

lemma suppCeTailG_def (y : ℝ) :
    suppCeTailG y =
      let _ := Classical.propDecidable
      ∑' j : ℕ, if 30 ≤ j ∧ y ∈ suppCeIsland j then (2 : ℝ) ^ (2 * j) else 0 := rfl

lemma suppCeTailG_nonneg (y : ℝ) : 0 ≤ suppCeTailG y := by
  classical
  rw [suppCeTailG_def]
  exact tsum_nonneg fun _ ↦ by split_ifs <;> positivity

lemma suppCeTailG_eq_of_mem {j : ℕ} (hj : 30 ≤ j) {y : ℝ} (hy : y ∈ suppCeIsland j) :
    suppCeTailG y = (2 : ℝ) ^ (2 * j) := by
  classical
  rw [suppCeTailG_def, tsum_eq_single j]
  · simp only [hj, hy, and_self, ↓reduceIte]
  · intro k hk
    have hnot : ¬ (30 ≤ k ∧ y ∈ suppCeIsland k) := fun ⟨hk30, hyk⟩ ↦
      Set.disjoint_left.mp (pairwise_disjoint_suppCeIsland hk30 hj hk) hyk hy
    simp only [hnot, ↓reduceIte]

lemma suppCeTailG_eq_zero_of_notMem {y : ℝ} (hy : ∀ j, 30 ≤ j → y ∉ suppCeIsland j) :
    suppCeTailG y = 0 := by
  classical
  rw [suppCeTailG_def]
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  have hnot : ¬ (30 ≤ j ∧ y ∈ suppCeIsland j) := fun ⟨hj, hyj⟩ ↦ hy j hj hyj
  simp only [hnot, ↓reduceIte]

lemma measurable_suppCeTailG : Measurable suppCeTailG := by
  classical
  let G : ℕ → ℝ → ℝ := fun N y ↦
    ∑ j ∈ Finset.range N, if 30 ≤ j ∧ y ∈ suppCeIsland j then (2 : ℝ) ^ (2 * j) else 0
  have hG_meas : ∀ N, Measurable (G N) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun j _ ↦ Measurable.ite (by
      by_cases hj : 30 ≤ j
      · have heq : {y : ℝ | 30 ≤ j ∧ y ∈ suppCeIsland j} = suppCeIsland j := by
          ext y; simp [hj]
        rw [heq, suppCeIsland_def]; exact measurableSet_Icc
      · have heq : {y : ℝ | 30 ≤ j ∧ y ∈ suppCeIsland j} = ∅ := by
          ext y; simp [hj]
        rw [heq]; exact MeasurableSet.empty)
      measurable_const measurable_const
  refine measurable_of_tendsto_metrizable hG_meas (tendsto_pi_nhds.mpr fun y ↦ ?_)
  by_cases hy : ∃ j, 30 ≤ j ∧ y ∈ suppCeIsland j
  · obtain ⟨j₀, hj₀, hy₀⟩ := hy
    rw [suppCeTailG_eq_of_mem hj₀ hy₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j₀] with N hN
    symm
    dsimp [G]
    rw [Finset.sum_eq_single j₀]
    · simp only [hj₀, hy₀, and_self, ↓reduceIte]
    · intro k _ hk
      have hnot : ¬ (30 ≤ k ∧ y ∈ suppCeIsland k) := fun ⟨hk30, hyk⟩ ↦
        Set.disjoint_left.mp (pairwise_disjoint_suppCeIsland hk30 hj₀ hk) hyk hy₀
      simp only [hnot, ↓reduceIte]
    · intro hmem; exact absurd (Finset.mem_range.mpr hN) hmem
  · push Not at hy
    rw [suppCeTailG_eq_zero_of_notMem hy]
    have hG_zero : ∀ N, G N y = 0 := fun N ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp only [show ¬ (30 ≤ j ∧ y ∈ suppCeIsland j) from fun ⟨hj, hyj⟩ ↦ hy j hj hyj,
        ↓reduceIte]
    simp [hG_zero]

private lemma c0_le_two : (volume.real suppCeRealSet)⁻¹ ≤ 2 := by
  have hpos : (0 : ℝ) < volume.real suppCeRealSet :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le volumeReal_suppCeRealSet_bounds.1
  exact (inv_le_comm₀ hpos (by norm_num)).mpr (by linarith [volumeReal_suppCeRealSet_bounds.1])

private lemma suppCePX_island_le (j : ℕ) :
    suppCePX (euclidean1DEquiv ⁻¹' suppCeIsland j) ≤
      ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ (j ^ 2)) := by
  have hmeas_I : MeasurableSet (suppCeIsland j) := by
    rw [suppCeIsland_def]; exact isClosed_Icc.measurableSet
  rw [suppCePX_apply (hmeas_I.preimage euclidean1DEquiv.continuous.measurable)]
  calc ENNReal.ofReal (volume.real suppCeRealSet)⁻¹ *
        volume ((euclidean1DEquiv ⁻¹' suppCeIsland j) ∩ suppCeSet)
      ≤ ENNReal.ofReal 2 * volume (euclidean1DEquiv ⁻¹' suppCeIsland j) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal c0_le_two) (measure_mono Set.inter_subset_left)
    _ = ENNReal.ofReal 2 * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j ^ 2)) := by
        rw [measurePreserving_euclidean1DEquiv.measure_preimage hmeas_I.nullMeasurableSet,
          suppCeIsland_def, Real.volume_Icc, add_sub_cancel_left]
    _ = ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ (j ^ 2)) := by rw [← ENNReal.ofReal_mul (by norm_num)]

private lemma tail_term_le (m : ℕ) :
    (2 : ℝ) ^ (2 * (m + 30)) * (2 * (2 : ℝ)⁻¹ ^ ((m + 30) ^ 2)) ≤
      2 * (2 : ℝ)⁻¹ ^ 840 * (2 : ℝ)⁻¹ ^ m := by
  have hexp : 2 * (m + 30) + (840 + m) ≤ (m + 30) ^ 2 := by nlinarith
  have hpow_le := inv_two_pow_anti hexp
  have hcancel : (2 : ℝ) ^ (2 * (m + 30)) * (2 : ℝ)⁻¹ ^ (2 * (m + 30)) = 1 := by
    rw [← mul_pow]; norm_num
  have hdecomp : (2 : ℝ)⁻¹ ^ (2 * (m + 30) + (840 + m)) =
      (2 : ℝ)⁻¹ ^ (2 * (m + 30)) * ((2 : ℝ)⁻¹ ^ 840 * (2 : ℝ)⁻¹ ^ m) := by
    rw [pow_add, pow_add]
  have halg : (2 : ℝ) ^ (2 * (m + 30)) *
      (2 * ((2 : ℝ)⁻¹ ^ (2 * (m + 30)) * ((2 : ℝ)⁻¹ ^ 840 * (2 : ℝ)⁻¹ ^ m))) =
      2 * ((2 : ℝ) ^ (2 * (m + 30)) * (2 : ℝ)⁻¹ ^ (2 * (m + 30))) *
        ((2 : ℝ)⁻¹ ^ 840 * (2 : ℝ)⁻¹ ^ m) := by
    generalize (2 : ℝ)⁻¹ ^ 840 = p840
    ring
  calc (2 : ℝ) ^ (2 * (m + 30)) * (2 * (2 : ℝ)⁻¹ ^ ((m + 30) ^ 2))
      ≤ (2 : ℝ) ^ (2 * (m + 30)) * (2 * (2 : ℝ)⁻¹ ^ (2 * (m + 30) + (840 + m))) := by gcongr
    _ = 2 * ((2 : ℝ) ^ (2 * (m + 30)) * (2 : ℝ)⁻¹ ^ (2 * (m + 30))) *
          ((2 : ℝ)⁻¹ ^ 840 * (2 : ℝ)⁻¹ ^ m) := by rw [hdecomp, halg]
    _ = 2 * (2 : ℝ)⁻¹ ^ 840 * (2 : ℝ)⁻¹ ^ m := by rw [hcancel, mul_one, mul_assoc]

private lemma integrable_and_integral_suppCeTailG :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ suppCeTailG (x 0)) suppCePX ∧
      ∫ x : EuclideanSpace ℝ (Fin 1), suppCeTailG (x 0) ∂suppCePX < (2 : ℝ)⁻¹ ^ 798 := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ suppCeTailG (x 0)) :=
    measurable_suppCeTailG.comp (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  let p840 : ℝ := (2 : ℝ)⁻¹ ^ 840
  let p838 : ℝ := (2 : ℝ)⁻¹ ^ 838
  let f : ℕ → ℝ := fun j ↦
    if 30 ≤ j then (2 : ℝ) ^ (2 * j) * (2 * (2 : ℝ)⁻¹ ^ (j ^ 2)) else 0
  have hf_le : ∀ m : ℕ, f (m + 30) ≤ 2 * p840 * (2 : ℝ)⁻¹ ^ m := fun m ↦ by
    have hm30 : 30 ≤ m + 30 := by omega
    simp only [f, hm30, ↓reduceIte]
    exact tail_term_le m
  have hsum_dom : Summable (fun m : ℕ ↦ 2 * p840 * (2 : ℝ)⁻¹ ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_shift : Summable (fun m : ℕ ↦ f (m + 30)) :=
    hsum_dom.of_nonneg_of_le (fun m ↦ by
      simp only [f, show 30 ≤ m + 30 by omega, ↓reduceIte]; positivity) hf_le
  have hsum_f : Summable f := (summable_nat_add_iff 30).mp hsum_shift
  have hsum_zero : ∑ j ∈ Finset.range 30, f j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have hj30 : ¬ 30 ≤ j := by have := Finset.mem_range.mp hj; omega
    simp only [f, hj30, ↓reduceIte]
  have h4 : (4 : ℝ) * p840 = p838 := by
    have h42 : (4 : ℝ) * (2 : ℝ)⁻¹ ^ 2 = 1 := by norm_num
    change (4 : ℝ) * (2 : ℝ)⁻¹ ^ 840 = (2 : ℝ)⁻¹ ^ 838
    rw [show (840 : ℕ) = 2 + 838 by omega, pow_add, ← mul_assoc, h42, one_mul]
  have hbound_series : ∑' j : ℕ, f j ≤ p838 := by
    calc ∑' j : ℕ, f j = ∑' m : ℕ, f (m + 30) := by
          rw [← hsum_f.sum_add_tsum_nat_add 30, hsum_zero, zero_add]
      _ ≤ ∑' m : ℕ, 2 * p840 * (2 : ℝ)⁻¹ ^ m := hsum_shift.tsum_le_tsum hf_le hsum_dom
      _ = 4 * p840 := by
          rw [tsum_mul_left, tsum_geometric_inv_two, mul_right_comm,
            show (2 : ℝ) * 2 = 4 by norm_num]
      _ = p838 := h4
  let term : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun j x ↦
    if 30 ≤ j then
      (euclidean1DEquiv ⁻¹' suppCeIsland j).indicator
        (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (2 * j))) x
    else 0
  have hterm_meas : ∀ j, Measurable (term j) := fun j ↦ by
    by_cases hj : 30 ≤ j
    · simp only [term, hj, ↓reduceIte]
      have hmeas_I : MeasurableSet (suppCeIsland j) := by
        rw [suppCeIsland_def]; exact isClosed_Icc.measurableSet
      exact measurable_const.indicator (hmeas_I.preimage euclidean1DEquiv.continuous.measurable)
    · simp only [term, hj, ↓reduceIte]; exact measurable_const
  have heq_tsum : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (suppCeTailG (x 0))) =
      fun x ↦ ∑' j : ℕ, term j x := by
    ext x
    by_cases hx : ∃ j, 30 ≤ j ∧ x 0 ∈ suppCeIsland j
    · obtain ⟨j₀, hj₀, hy₀⟩ := hx
      rw [suppCeTailG_eq_of_mem hj₀ hy₀, tsum_eq_single j₀]
      · simp only [term, hj₀, ↓reduceIte,
          Set.indicator_of_mem (show x ∈ euclidean1DEquiv ⁻¹' suppCeIsland j₀ from hy₀)]
      · intro k hk
        by_cases hk30 : 30 ≤ k
        · have hnot : x ∉ euclidean1DEquiv ⁻¹' suppCeIsland k := fun hyk ↦
            Set.disjoint_left.mp (pairwise_disjoint_suppCeIsland hk30 hj₀ hk) hyk hy₀
          simp [term, hk30, hnot]
        · simp [term, hk30]
    · push Not at hx
      rw [suppCeTailG_eq_zero_of_notMem hx, ENNReal.ofReal_zero]
      have hzero : (fun j : ℕ ↦ term j x) = fun _ ↦ 0 := funext fun j ↦ by
        by_cases hj : 30 ≤ j
        · simp [term, hj, hx j hj]
        · simp [term, hj]
      rw [hzero, tsum_zero]
  have hlint_le : ∫⁻ x, ENNReal.ofReal (suppCeTailG (x 0)) ∂suppCePX ≤ ENNReal.ofReal p838 := by
    rw [heq_tsum, lintegral_tsum (fun j ↦ (hterm_meas j).aemeasurable)]
    have hterm_int : ∀ j : ℕ, ∫⁻ x, term j x ∂suppCePX ≤ ENNReal.ofReal (f j) := fun j ↦ by
      by_cases hj : 30 ≤ j
      · have hmeas_I : MeasurableSet (suppCeIsland j) := by
          rw [suppCeIsland_def]; exact isClosed_Icc.measurableSet
        have hmeas_pre := hmeas_I.preimage euclidean1DEquiv.continuous.measurable
        simp only [term, f, hj, ↓reduceIte, lintegral_indicator hmeas_pre, setLIntegral_const]
        exact (mul_le_mul_of_nonneg_left (suppCePX_island_le j) (by simp)).trans_eq
          (ENNReal.ofReal_mul (by positivity)).symm
      · simp [term, f, hj]
    calc ∑' j : ℕ, ∫⁻ x, term j x ∂suppCePX ≤ ∑' j : ℕ, ENNReal.ofReal (f j) :=
          tsum_le_tsum hterm_int
      _ = ENNReal.ofReal (∑' j : ℕ, f j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [f]; split_ifs <;> positivity)
            hsum_f).symm
      _ ≤ ENNReal.ofReal p838 := ENNReal.ofReal_le_ofReal hbound_series
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ suppCeTailG (x 0)) suppCePX := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖suppCeTailG (x 0)‖ₑ ∂suppCePX < ⊤
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖suppCeTailG (x 0)‖ₑ) =
        fun x ↦ ENNReal.ofReal (suppCeTailG (x 0)) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (suppCeTailG_nonneg _)]
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hreal_le : ∫ x, suppCeTailG (x 0) ∂suppCePX ≤ p838 := by
    have hofReal := ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ suppCeTailG_nonneg (x 0))
    rw [← hofReal] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  exact ⟨hint, hreal_le.trans_lt (inv_two_pow_strict (by omega : 798 < 838))⟩

private lemma suppCe_infinitePi_map_fst (i : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ suppCeP).map (fun ω ↦ (ω i).1) = suppCePX := by
  have hm1 := Measure.infinitePi_map_eval (fun _ : ℕ ↦ suppCeP) i
  change (Measure.infinitePi fun _ : ℕ ↦ suppCeP).map (Prod.fst ∘ fun ω ↦ ω i) = suppCePX
  rw [← Measure.map_map measurable_fst (measurable_pi_apply i), hm1, suppCeP_map_fst]

private lemma suppCe_slln_fst (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ψ (x 0)) suppCePX) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ suppCeP),
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ψ ((ω i).1 0)) / n)
        atTop (𝓝 (∫ x, ψ (x 0) ∂suppCePX)) := by
  let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ suppCeP
  let φ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun z ↦ ψ (z.1 0)
  have hφ_meas : Measurable φ :=
    hψ.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_fst)
  let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 1) × ℝ) → ℝ := fun i ω ↦ φ (ω i)
  have hmap0 : μ.map (fun ω ↦ (ω 0).1) = suppCePX := suppCe_infinitePi_map_fst 0
  have hproj0 : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) × ℝ ↦ (ω 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  have hint_map : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ψ (x 0))
      (μ.map (fun ω ↦ (ω 0).1)) := hmap0 ▸ hint
  have hX_int : Integrable (X 0) μ :=
    (integrable_map_measure hint_map.aestronglyMeasurable hproj0.aemeasurable).mp hint_map
  have hind : Pairwise (fun i j ↦ X i ⟂ᵢ[μ] X j) :=
    fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ suppCeP) (X := fun _ ↦ φ)
      (fun _ ↦ hφ_meas)).indepFun hij
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦ by
    refine ⟨(hφ_meas.comp (measurable_pi_apply i)).aemeasurable,
      (hφ_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change μ.map (φ ∘ fun ω ↦ ω i) = μ.map (φ ∘ fun ω ↦ ω 0)
    rw [← Measure.map_map hφ_meas (measurable_pi_apply i),
      ← Measure.map_map hφ_meas (measurable_pi_apply 0),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ suppCeP) i,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ suppCeP) 0]
  have hmean : μ[X 0] = ∫ x, ψ (x 0) ∂suppCePX := by
    change ∫ ω, ψ ((ω 0).1 0) ∂μ = ∫ x, ψ (x 0) ∂suppCePX
    rw [← hmap0, integral_map hproj0.aemeasurable hint_map.aestronglyMeasurable]
  simpa only [hmean] using strong_law_ae_real X hX_int hind hident

private lemma ae_suppCe_no_high_islands :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ suppCeP), ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      (ω i).1 ∉ euclidean1DEquiv ⁻¹' (⋃ j ≥ n + 30, suppCeIsland j) := by
  let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ suppCeP
  let H : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun n ↦
    euclidean1DEquiv ⁻¹' (⋃ j ≥ n + 30, suppCeIsland j)
  let E : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin 1) × ℝ) := fun n ↦ {ω | ∃ i : Fin n, (ω i).1 ∈ H n}
  have hU_meas : ∀ n, MeasurableSet (⋃ j ≥ n + 30, suppCeIsland j) := fun n ↦
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ by
      rw [suppCeIsland_def]; exact isClosed_Icc.measurableSet
  have hH_meas : ∀ n, MeasurableSet (H n) := fun n ↦
    (hU_meas n).preimage euclidean1DEquiv.continuous.measurable
  have hPX_H : ∀ n : ℕ, suppCePX (H n) ≤ ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2)) := by
    intro n
    rw [suppCePX_apply (hH_meas n)]
    have hvol_U : volume (⋃ j ≥ n + 30, suppCeIsland j) ≤
        ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2)) := by
      have heq_shift : (⋃ (j : ℕ) (_ : n + 30 ≤ j), suppCeIsland j) =
          ⋃ m : ℕ, suppCeIsland (m + (n + 30)) := by
        ext y; simp only [Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨j, hj, hy⟩ ↦ ⟨j - (n + 30), by rwa [Nat.sub_add_cancel hj]⟩,
          fun ⟨m, hy⟩ ↦ ⟨m + (n + 30), Nat.le_add_left _ _, hy⟩⟩
      rw [heq_shift]
      have hsum_vol : volume (⋃ m : ℕ, suppCeIsland (m + (n + 30))) ≤
          ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ((m + (n + 30)) ^ 2)) := by
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun m ↦ ?_)
        rw [suppCeIsland_def, Real.volume_Icc, add_sub_cancel_left]
      have hle_m : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ ((m + (n + 30)) ^ 2) ≤
          (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2) * (2 : ℝ)⁻¹ ^ m := fun m ↦ by
        have hmul : m ≤ (2 * (n + 30) + m) * m := Nat.le_mul_of_pos_left m (by omega)
        have hexp : (n + 30) ^ 2 + m ≤ (m + (n + 30)) ^ 2 := by
          calc (n + 30) ^ 2 + m ≤ (n + 30) ^ 2 + (2 * (n + 30) + m) * m :=
                Nat.add_le_add_left hmul _
            _ = (m + (n + 30)) ^ 2 := by ring
        rw [← pow_add]; exact inv_two_pow_anti hexp
      have hsum_geom : Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2) * (2 : ℝ)⁻¹ ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hsum_m : Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ ((m + (n + 30)) ^ 2)) :=
        hsum_geom.of_nonneg_of_le (fun _ ↦ by positivity) hle_m
      calc volume (⋃ m : ℕ, suppCeIsland (m + (n + 30)))
          ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ((m + (n + 30)) ^ 2)) := hsum_vol
        _ = ENNReal.ofReal (∑' m : ℕ, (2 : ℝ)⁻¹ ^ ((m + (n + 30)) ^ 2)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_m).symm
        _ ≤ ENNReal.ofReal (∑' m : ℕ, (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2) * (2 : ℝ)⁻¹ ^ m) :=
            ENNReal.ofReal_le_ofReal (hsum_m.tsum_le_tsum hle_m hsum_geom)
        _ = ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2)) := by
            rw [tsum_mul_left, tsum_geometric_inv_two, mul_comm]
    calc ENNReal.ofReal (volume.real suppCeRealSet)⁻¹ * volume (H n ∩ suppCeSet)
        ≤ ENNReal.ofReal 2 * volume (H n) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal c0_le_two) (measure_mono Set.inter_subset_left)
      _ = ENNReal.ofReal 2 * volume (⋃ j ≥ n + 30, suppCeIsland j) := by
          rw [measurePreserving_euclidean1DEquiv.measure_preimage (hU_meas n).nullMeasurableSet]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2)) :=
          mul_le_mul_of_nonneg_left hvol_U (by simp)
      _ = ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
  have hE_le : ∀ n : ℕ, μ (E n) ≤ ENNReal.ofReal (4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2)) := by
    intro n
    have hE_eq : E n = ⋃ i : Fin n, {ω | (ω (i : ℕ)).1 ∈ H n} := by ext ω; simp [E]
    have hterm : ∀ i : Fin n, μ {ω | (ω (i : ℕ)).1 ∈ H n} = suppCePX (H n) := fun i ↦ by
      let p_i : (ℕ → EuclideanSpace ℝ (Fin 1) × ℝ) → EuclideanSpace ℝ (Fin 1) :=
        fun ω ↦ (ω (i : ℕ)).1
      have hp_i : Measurable p_i := measurable_fst.comp (measurable_pi_apply (i : ℕ))
      have hpre : {ω : ℕ → EuclideanSpace ℝ (Fin 1) × ℝ | (ω (i : ℕ)).1 ∈ H n} =
          p_i ⁻¹' H n := rfl
      rw [hpre, ← Measure.map_apply hp_i (hH_meas n)]
      exact congrFun (congrArg DFunLike.coe (suppCe_infinitePi_map_fst (i : ℕ))) (H n)
    calc μ (E n) ≤ ∑ i : Fin n, μ {ω | (ω (i : ℕ)).1 ∈ H n} := by
          rw [hE_eq]; exact measure_iUnion_fintype_le _ _
      _ = (n : ℝ≥0∞) * suppCePX (H n) := by
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2)) := by
          rw [ENNReal.ofReal_natCast]; exact mul_le_mul_of_nonneg_left (hPX_H n) (by simp)
      _ = ENNReal.ofReal (4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2)) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← mul_assoc, mul_comm (n : ℝ) 4]
  have hsum_dom : Summable (fun n : ℕ ↦ 4 * (2 : ℝ)⁻¹ ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
  have hle_n : ∀ n : ℕ, 4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2) ≤ 4 * (2 : ℝ)⁻¹ ^ n := fun n ↦ by
    have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
    have hpow := inv_two_pow_anti (by nlinarith : 2 * n ≤ (n + 30) ^ 2)
    have hcancel : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (2 * n) = (2 : ℝ)⁻¹ ^ n := by
      rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]; norm_num
    calc 4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2)
        ≤ 4 * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (2 * n)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hn_lt hpow (by positivity) (by positivity))
            (by norm_num)
      _ = 4 * (2 : ℝ)⁻¹ ^ n := by rw [hcancel]
  have hsum_real := hsum_dom.of_nonneg_of_le (fun _ ↦ by positivity) hle_n
  have hsum_ne_top : (∑' n : ℕ, μ (E n)) ≠ ⊤ := by
    have hfin : (∑' n : ℕ, ENNReal.ofReal (4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ ((n + 30) ^ 2))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin (tsum_le_tsum hE_le)
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  filter_upwards [hω] with n hn i
  exact fun hi ↦ hn ⟨i, hi⟩

private lemma ae_suppCe_sample_props :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ suppCeP),
      (∀ i : ℕ, (ω i).1 ∈ suppCeSet) ∧
      (∀ i : ℕ, (ω i).2 = (ω i).1 0) ∧
      (∀ i : ℕ, (ω i).1 0 ≠ 1) ∧
      (∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
        (ω i).1 ∉ euclidean1DEquiv ⁻¹' (⋃ j ≥ n + 30, suppCeIsland j)) ∧
      (∀ᶠ n : ℕ in atTop, (n : ℝ) / 3 ≤
        ∑ i : Fin n, if (ω i).1 0 ∈ Set.Icc (0 : ℝ) (1 / 2) then (1 : ℝ) else 0) ∧
      (∀ᶠ n : ℕ in atTop, ∑ i : Fin n, suppCeTailG ((ω i).1 0) ≤
        (n : ℝ) * (2 : ℝ)⁻¹ ^ 798) := by
  let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ suppCeP
  have hsupp_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, (ω i).1 ∈ suppCeSet := by
    simpa [suppCeP_map_fst, support_suppCePX] using ae_all_mem_support suppCeP
  have hsnd_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, (ω i).2 = (ω i).1 0 := by
    rw [ae_all_iff]
    intro i
    have hm_set : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) × ℝ | z.2 = z.1 0} :=
      measurableSet_eq_fun measurable_snd
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_fst)
    rw [ae_iff]
    have hpre : {ω : ℕ → EuclideanSpace ℝ (Fin 1) × ℝ | ¬(ω i).2 = (ω i).1 0} =
        (fun ω ↦ ω i) ⁻¹' {z : EuclideanSpace ℝ (Fin 1) × ℝ | z.2 = z.1 0}ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hm_set.compl,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ suppCeP) i]
    exact ae_iff.mp suppCeP_ae_snd_eq
  have hne1_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, (ω i).1 0 ≠ 1 := by
    rw [ae_all_iff]
    intro i
    have hm_set : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
    have hnull : suppCePX (euclidean1DEquiv ⁻¹' ({1} : Set ℝ)) = 0 := by
      rw [suppCePX_apply (hm_set.preimage euclidean1DEquiv.continuous.measurable)]
      have hvol0 : volume (euclidean1DEquiv ⁻¹' ({1} : Set ℝ)) = 0 := by
        rw [measurePreserving_euclidean1DEquiv.measure_preimage hm_set.nullMeasurableSet,
          Real.volume_singleton]
      rw [measure_mono_null Set.inter_subset_left hvol0, mul_zero]
    let p_i : (ℕ → EuclideanSpace ℝ (Fin 1) × ℝ) → EuclideanSpace ℝ (Fin 1) := fun ω ↦ (ω i).1
    have hp_i : Measurable p_i := measurable_fst.comp (measurable_pi_apply i)
    rw [ae_iff]
    have hpre : {ω : ℕ → EuclideanSpace ℝ (Fin 1) × ℝ | ¬(ω i).1 0 ≠ 1} =
        p_i ⁻¹' (euclidean1DEquiv ⁻¹' ({1} : Set ℝ)) := by ext ω; simp [p_i]
    have hmap_i : μ (p_i ⁻¹' (euclidean1DEquiv ⁻¹' ({1} : Set ℝ))) =
        suppCePX (euclidean1DEquiv ⁻¹' ({1} : Set ℝ)) := by
      rw [← Measure.map_apply hp_i (hm_set.preimage euclidean1DEquiv.continuous.measurable)]
      exact congrFun (congrArg DFunLike.coe (suppCe_infinitePi_map_fst i)) _
    rw [hpre, hmap_i, hnull]
  have hhalf : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, (n : ℝ) / 3 ≤
      ∑ i : Fin n, if (ω i).1 0 ∈ Set.Icc (0 : ℝ) (1 / 2) then (1 : ℝ) else 0 := by
    let ψ : ℝ → ℝ := fun y ↦ if y ∈ Set.Icc (0 : ℝ) (1 / 2) then 1 else 0
    have hψ_meas : Measurable ψ :=
      Measurable.ite measurableSet_Icc measurable_const measurable_const
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ψ (x 0)) suppCePX :=
      Integrable.of_bound (hψ_meas.comp
        (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by dsimp [ψ]; split_ifs <;> norm_num)
    have hmean : 1 / 2 ≤ ∫ x : EuclideanSpace ℝ (Fin 1), ψ (x 0) ∂suppCePX := by
      have hpre_sub : euclidean1DEquiv ⁻¹' Set.Icc (0 : ℝ) (1 / 2) ⊆ suppCeSet := fun x hx ↦ by
        rw [suppCeSet_def, Set.mem_preimage, suppCeRealSet_def]; exact Or.inl (Or.inl hx)
      have hmeas_half : MeasurableSet (euclidean1DEquiv ⁻¹' Set.Icc (0 : ℝ) (1 / 2)) :=
        measurableSet_Icc.preimage euclidean1DEquiv.continuous.measurable
      have hind_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ψ (x 0)) =
          (euclidean1DEquiv ⁻¹' Set.Icc (0 : ℝ) (1 / 2)).indicator
            (1 : EuclideanSpace ℝ (Fin 1) → ℝ) := by
        ext x
        by_cases hx : x 0 ∈ Set.Icc (0 : ℝ) (1 / 2)
        · simp only [ψ, hx, ↓reduceIte]
          have hmem : x ∈ euclidean1DEquiv ⁻¹' Set.Icc (0 : ℝ) (1 / 2) := hx
          rw [Set.indicator_of_mem hmem, Pi.one_apply]
        · simp only [ψ, hx, ↓reduceIte]
          rw [Set.indicator_of_notMem
            (show x ∉ euclidean1DEquiv ⁻¹' Set.Icc (0 : ℝ) (1 / 2) from hx)]
      rw [hind_eq, integral_indicator_one hmeas_half, Measure.real_def, suppCePX_apply hmeas_half,
        Set.inter_eq_left.mpr hpre_sub,
        measurePreserving_euclidean1DEquiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
        ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (by norm_num))]
      have hc₀_ge1 : 1 ≤ (volume.real suppCeRealSet)⁻¹ :=
        (one_le_inv₀ ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
          volumeReal_suppCeRealSet_bounds.1)).mpr volumeReal_suppCeRealSet_bounds.2
      linarith
    filter_upwards [suppCe_slln_fst ψ hψ_meas hint] with ω hω
    have hlt := hω.eventually
      (lt_mem_nhds (by linarith : (1 / 3 : ℝ) < ∫ x, ψ (x 0) ∂suppCePX))
    filter_upwards [hlt, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hmul := (le_div_iff₀ hn_pos).mp hn.le
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ψ ((ω i).1 0))]
    linarith
  have htail_ae : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ∑ i : Fin n, suppCeTailG ((ω i).1 0) ≤ (n : ℝ) * (2 : ℝ)⁻¹ ^ 798 := by
    obtain ⟨hint, hint_lt⟩ := integrable_and_integral_suppCeTailG
    filter_upwards [suppCe_slln_fst suppCeTailG measurable_suppCeTailG hint] with ω hω
    filter_upwards [hω.eventually (ge_mem_nhds hint_lt), eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ suppCeTailG ((ω i).1 0)), mul_comm]
    exact (div_le_iff₀ hn_pos).mp hn
  filter_upwards [hsupp_all, hsnd_all, hne1_all, ae_suppCe_no_high_islands, hhalf, htail_ae] with
    ω h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end ProbabilisticEstimates

section MainCounterexample

private lemma norm_euclidean1D (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  have h : dist z 0 = dist (euclidean1DEquiv z) (euclidean1DEquiv 0) :=
    (euclidean1DEquiv.dist_eq z 0).symm
  rw [dist_zero_right] at h
  simpa [Real.dist_eq] using h

private lemma suppCe_pointwise_error_ge {n : ℕ} (hn : 1 ≤ n)
    {ω : ℕ → EuclideanSpace ℝ (Fin 1) × ℝ}
    (hsupp : ∀ i : ℕ, (ω i).1 ∈ suppCeSet) (hsnd : ∀ i : ℕ, (ω i).2 = (ω i).1 0)
    (hne1 : ∀ i : ℕ, (ω i).1 0 ≠ 1)
    (hnohi : ∀ i : Fin n, (ω i).1 ∉ euclidean1DEquiv ⁻¹' (⋃ j ≥ n + 30, suppCeIsland j))
    (hhalf : (n : ℝ) / 3 ≤
      ∑ i : Fin n, if (ω i).1 0 ∈ Set.Icc (0 : ℝ) (1 / 2) then (1 : ℝ) else 0)
    (htail : ∑ i : Fin n, suppCeTailG ((ω i).1 0) ≤ (n : ℝ) * (2 : ℝ)⁻¹ ^ 798)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ euclidean1DEquiv ⁻¹' suppCeIsland (n + 30)) :
    (1 / 8 : ℝ) ≤
      |kernelRegEstimator suppCeK (suppCeSigma n) (fun i : Fin n ↦ (ω i).1)
        (fun i : Fin n ↦ (ω i).2) x - x 0| := by
  classical
  let X : Fin n → EuclideanSpace ℝ (Fin 1) := fun i ↦ (ω i).1
  let Y : Fin n → ℝ := fun i ↦ (ω i).2
  let σ : ℝ := suppCeSigma n
  have hσ_pos : 0 < σ := suppCeSigma_pos n
  have hσ_le : σ ≤ 1 := suppCeSigma_le_one n
  have hx_mem : x 0 ∈ Set.Ioo (7 / 8 : ℝ) 1 := suppCeIsland_subset_Ioo (by omega) hx
  let w : Fin n → ℝ := fun i ↦ suppCeK (σ⁻¹ • (x - X i))
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp [w]; rw [suppCeK_def, suppCeL_def]; positivity
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i ↦ X i 0 ∈ Set.Icc (0 : ℝ) (1 / 2))
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun i ↦ X i 0 ∉ Set.Icc (0 : ℝ) (1 / 2))
  let D_half : ℝ := ∑ i ∈ S₁, w i
  let D_rest : ℝ := ∑ i ∈ S₂, w i
  have hden_split : kernelRegDenom suppCeK σ X x = D_half + D_rest := by
    rw [kernelRegDenom_def]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ X i 0 ∈ Set.Icc (0 : ℝ) (1 / 2)) w).symm
  have hw_half : ∀ i ∈ S₁, (1 / 4 : ℝ) * σ ^ 2 ≤ w i := fun i hi ↦ by
    have hi_mem : X i 0 ∈ Set.Icc (0 : ℝ) (1 / 2) := (Finset.mem_filter.mp hi).2
    have hnorm : ‖x - X i‖ ≤ 1 := by
      rw [norm_euclidean1D, PiLp.sub_apply]
      exact abs_le.mpr ⟨by linarith [hx_mem.1, hi_mem.2], by linarith [hx_mem.2, hi_mem.1]⟩
    have hscaled : ‖σ⁻¹ • (x - X i)‖ ≤ σ⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
      exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hσ_pos.le)).trans_eq (mul_one _)
    have h1_le : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ_pos).mpr hσ_le
    have hsq_le : (1 + ‖σ⁻¹ • (x - X i)‖) ^ 2 ≤ 4 * σ⁻¹ ^ 2 := by
      have hadd_le : 1 + ‖σ⁻¹ • (x - X i)‖ ≤ 2 * σ⁻¹ := by linarith
      nlinarith [norm_nonneg (σ⁻¹ • (x - X i))]
    dsimp [w]; rw [suppCeK_def, suppCeL_def, max_eq_left (norm_nonneg _)]
    calc (1 / 4 : ℝ) * σ ^ 2 = (4 * σ⁻¹ ^ 2)⁻¹ := by rw [inv_pow, mul_inv, inv_inv]; ring
      _ ≤ ((1 + ‖σ⁻¹ • (x - X i)‖) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq_le
  have hS₁_card : (n : ℝ) / 3 ≤ (S₁.card : ℝ) := by
    have heq : (∑ i : Fin n, if X i 0 ∈ Set.Icc (0 : ℝ) (1 / 2) then (1 : ℝ) else 0) =
        (S₁.card : ℝ) := by rw [← Finset.sum_filter]; simp [S₁]
    exact heq ▸ hhalf
  have hD_half_lb : (1 / 12 : ℝ) * (n : ℝ) * σ ^ 2 ≤ D_half := by
    calc (1 / 12 : ℝ) * (n : ℝ) * σ ^ 2 = ((n : ℝ) / 3) * ((1 / 4 : ℝ) * σ ^ 2) := by ring
      _ ≤ (S₁.card : ℝ) * ((1 / 4 : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_right hS₁_card (by positivity)
      _ = ∑ _i ∈ S₁, ((1 / 4 : ℝ) * σ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D_half := Finset.sum_le_sum hw_half
  have hS₂_island : ∀ i ∈ S₂, ∃ j : ℕ, 30 ≤ j ∧ j < n + 30 ∧ X i 0 ∈ suppCeIsland j := by
    intro i hi
    have hxi_real : X i 0 ∈ suppCeRealSet := hsupp i
    rw [suppCeRealSet_def] at hxi_real
    rcases hxi_real with (h0 | h1) | hi_u
    · exact absurd h0 (Finset.mem_filter.mp hi).2
    · exact absurd (Set.mem_singleton_iff.mp h1) (hne1 i)
    · obtain ⟨j, hj30, hj⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hi_u
      have hjlt : j < n + 30 := by
        by_contra! hge; exact hnohi i (Set.mem_iUnion₂.mpr ⟨j, hge, hj⟩)
      exact ⟨j, hj30, hjlt, hj⟩
  have hw_rest : ∀ i ∈ S₂, w i ≤ 16 * σ ^ 2 * suppCeTailG (X i 0) := fun i hi ↦ by
    obtain ⟨j, hj30, hjlt, hj_mem⟩ := hS₂_island i hi
    have hnorm_lb : (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ ‖x - X i‖ := by
      rw [norm_euclidean1D, PiLp.sub_apply]
      exact (suppCeIsland_gap hj30 hjlt hj_mem hx).trans (le_abs_self _)
    have hscaled_lb : (1 / 4 : ℝ) * σ⁻¹ * (2 : ℝ)⁻¹ ^ j ≤ ‖σ⁻¹ • (x - X i)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
      exact (mul_le_mul_of_nonneg_left hnorm_lb (inv_nonneg.mpr hσ_pos.le)).trans_eq' (by ring)
    have hsq_lb : ((1 / 4 : ℝ) * σ⁻¹ * (2 : ℝ)⁻¹ ^ j) ^ 2 ≤ (1 + ‖σ⁻¹ • (x - X i)‖) ^ 2 := by
      have hpos_lhs : 0 < (1 / 4 : ℝ) * σ⁻¹ * (2 : ℝ)⁻¹ ^ j := by positivity
      nlinarith
    have hpow2 : ((2 : ℝ)⁻¹ ^ j) ^ 2 = ((2 : ℝ) ^ (2 * j))⁻¹ := by
      rw [← pow_mul, mul_comm j 2, inv_pow]
    dsimp [w]
    rw [suppCeK_def, suppCeL_def, max_eq_left (norm_nonneg _), suppCeTailG_eq_of_mem hj30 hj_mem]
    calc ((1 + ‖σ⁻¹ • (x - X i)‖) ^ 2)⁻¹
        ≤ (((1 / 4 : ℝ) * σ⁻¹ * (2 : ℝ)⁻¹ ^ j) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq_lb
      _ = 16 * σ ^ 2 * (2 : ℝ) ^ (2 * j) := by
          rw [mul_pow, mul_pow, hpow2, inv_pow, mul_inv, mul_inv, inv_inv, inv_inv]; ring
  have hD_rest_ub : D_rest ≤ (1 / 80 : ℝ) * D_half := by
    let eps : ℝ := (2 : ℝ)⁻¹ ^ 798
    have h16_bound : 16 * eps ≤ 1 / 960 := by
      have h2_14 : (15360 : ℝ) ≤ (2 : ℝ) ^ 798 :=
        (by norm_num : (15360 : ℝ) ≤ (2 : ℝ) ^ 14).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      calc 16 * eps = 16 * ((2 : ℝ) ^ 798)⁻¹ := by dsimp [eps]; rw [inv_pow]
        _ ≤ 16 * (15360 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h2_14) (by norm_num)
        _ = 1 / 960 := by norm_num
    calc D_rest ≤ ∑ i ∈ S₂, 16 * σ ^ 2 * suppCeTailG (X i 0) := Finset.sum_le_sum hw_rest
      _ = 16 * σ ^ 2 * ∑ i ∈ S₂, suppCeTailG (X i 0) := by rw [← Finset.mul_sum]
      _ ≤ 16 * σ ^ 2 * ∑ i : Fin n, suppCeTailG (X i 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₂)
            fun _ _ _ ↦ suppCeTailG_nonneg _) (by positivity)
      _ ≤ 16 * σ ^ 2 * ((n : ℝ) * eps) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (16 * eps) * ((n : ℝ) * σ ^ 2) := by
          rw [mul_comm (n : ℝ) eps, mul_mul_mul_comm, mul_comm (σ ^ 2) (n : ℝ)]
      _ ≤ (1 / 960 : ℝ) * ((n : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_right h16_bound (by positivity)
      _ = (1 / 80 : ℝ) * ((1 / 12 : ℝ) * (n : ℝ) * σ ^ 2) := by ring
      _ ≤ (1 / 80 : ℝ) * D_half := mul_le_mul_of_nonneg_left hD_half_lb (by norm_num)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD_half_pos : 0 < D_half := lt_of_lt_of_le (by positivity) hD_half_lb
  have hD_rest_nn : 0 ≤ D_rest := Finset.sum_nonneg fun i _ ↦ hw_nn i
  have hden_pos : 0 < kernelRegDenom suppCeK σ X x := by linarith [hden_split]
  have hnum_ub : ∑ i : Fin n, w i * Y i ≤ (41 / 80 : ℝ) * D_half := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ X i 0 ∈ Set.Icc (0 : ℝ) (1 / 2)) (fun i ↦ w i * Y i)]
    have h1 : ∑ i ∈ S₁, w i * Y i ≤ (1 / 2 : ℝ) * D_half := by
      calc ∑ i ∈ S₁, w i * Y i ≤ ∑ i ∈ S₁, w i * (1 / 2 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
            have hyi : Y i = X i 0 := hsnd i
            exact mul_le_mul_of_nonneg_left (hyi ▸ (Finset.mem_filter.mp hi).2.2) (hw_nn i)
        _ = (1 / 2 : ℝ) * D_half := by rw [← Finset.sum_mul, mul_comm]
    have h2 : ∑ i ∈ S₂, w i * Y i ≤ D_rest := Finset.sum_le_sum fun i _ ↦ by
      have hyi : Y i = X i 0 := hsnd i
      exact (mul_le_mul_of_nonneg_left (hyi ▸ (suppCeRealSet_subset_Icc (hsupp i)).2)
        (hw_nn i)).trans_eq (mul_one _)
    linarith [h1, h2, hD_rest_ub]
  have hest_ub : kernelRegEstimator suppCeK σ X Y x ≤ 41 / 80 := by
    rw [kernelRegEstimator_def]; simp only [hden_pos.ne', ↓reduceIte]; rw [div_le_iff₀ hden_pos]
    calc ∑ i : Fin n, w i * Y i ≤ (41 / 80 : ℝ) * D_half := hnum_ub
      _ ≤ (41 / 80 : ℝ) * (D_half + D_rest) := by linarith
      _ = (41 / 80 : ℝ) * kernelRegDenom suppCeK σ X x := by rw [hden_split]
  exact (by linarith [hx_mem.1] : (1 / 8 : ℝ) ≤ x 0 - kernelRegEstimator suppCeK σ X Y x).trans
    (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Almost surely under `(Measure.infinitePi fun _ ↦ suppCeP)`, the essential supremum of
`|kernelRegEstimator suppCeK (suppCeSigma n) ... x - x 0|` stays at least `1 / 8` for all
sufficiently large `n`. -/
theorem suppCe_essSup_eventually_ge :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ suppCeP), ∀ᶠ n : ℕ in atTop,
      (1 / 8 : ℝ) ≤ essSup (fun x ↦
        |kernelRegEstimator suppCeK (suppCeSigma n)
          (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - x 0|)
        (suppCeP.map Prod.fst) := by
  filter_upwards [ae_suppCe_sample_props] with ω ⟨hsupp, hsnd, hne1, hnohi, hhalf, htail⟩
  filter_upwards [hnohi, hhalf, htail, eventually_ge_atTop 1] with n hn_nohi hn_half hn_tail hn1
  have hY_mem : ∀ i : Fin n, (ω i).2 ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    hsnd i ▸ suppCeRealSet_subset_Icc (hsupp i)
  have hK_nn : ∀ z, 0 ≤ suppCeK z := fun z ↦ (isPaperKernel_suppCeK.choose_spec.choose_spec.1 z).1
  have hbdd : IsBoundedUnder (· ≤ ·) (ae (suppCeP.map Prod.fst)) (fun x ↦
      |kernelRegEstimator suppCeK (suppCeSigma n)
        (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - x 0|) := by
    refine ⟨1, ?_⟩
    rw [eventually_map, suppCeP_map_fst, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (support_suppCePX ▸ Measure.measure_compl_support)
    rw [Set.mem_compl_iff]
    intro hxs
    rw [Set.mem_ofPred_eq, not_le] at hx
    have hx_mem : x 0 ∈ Set.Icc (0 : ℝ) 1 := suppCeRealSet_subset_Icc hxs
    have hest_mem : kernelRegEstimator suppCeK (suppCeSigma n)
        (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x ∈ Set.Icc (0 : ℝ) 1 :=
      kernelRegEstimator_mem_Icc_of_zero_mem hK_nn (suppCeSigma n)
        (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x ⟨le_rfl, zero_le_one⟩ hY_mem
    have hle1 : |kernelRegEstimator suppCeK (suppCeSigma n)
        (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - x 0| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hest_mem.1, hx_mem.2], by linarith [hest_mem.2, hx_mem.1]⟩
    linarith
  have hmeas_I : MeasurableSet (suppCeIsland (n + 30)) := by
    rw [suppCeIsland_def]; exact isClosed_Icc.measurableSet
  have hsub_A : euclidean1DEquiv ⁻¹' suppCeIsland (n + 30) ⊆ suppCeSet := fun x hx ↦ by
    rw [suppCeSet_def, Set.mem_preimage, suppCeRealSet_def]
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨n + 30, by omega, hx⟩)
  have hpos_A : (suppCeP.map Prod.fst) (euclidean1DEquiv ⁻¹' suppCeIsland (n + 30)) ≠ 0 := by
    rw [suppCeP_map_fst, suppCePX_apply (hmeas_I.preimage euclidean1DEquiv.continuous.measurable),
      Set.inter_eq_left.mpr hsub_A]
    have hc₀_pos : 0 < ENNReal.ofReal (volume.real suppCeRealSet)⁻¹ :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr
        ((by norm_num : (0 : ℝ) < 1 / 2).trans_le volumeReal_suppCeRealSet_bounds.1))
    have hvol_pos : 0 < volume (euclidean1DEquiv ⁻¹' suppCeIsland (n + 30)) := by
      rw [measurePreserving_euclidean1DEquiv.measure_preimage hmeas_I.nullMeasurableSet,
        suppCeIsland_def, Real.volume_Icc, add_sub_cancel_left]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact (ENNReal.mul_pos hc₀_pos.ne' hvol_pos.ne').ne'
  exact le_limsup_of_frequently_le ((frequently_ae_mem_iff.mpr hpos_A).mono fun x hx ↦
    suppCe_pointwise_error_ge hn1 hsupp hsnd hne1 hn_nohi hn_half hn_tail hx) hbdd

/-- Almost surely under `(Measure.infinitePi fun _ ↦ suppCeP)`, the `L^∞(P_X)` error of the
Nadaraya–Watson estimator with kernel `suppCeK` and bandwidth `suppCeSigma n` fails to converge
to `0`. -/
theorem suppCe_not_tendsto_zero :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ suppCeP),
      ¬ Tendsto (fun n : ℕ ↦ essSup (fun x ↦
        |kernelRegEstimator suppCeK (suppCeSigma n)
          (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - x 0|)
        (suppCeP.map Prod.fst)) atTop (𝓝 0) := by
  filter_upwards [suppCe_essSup_eventually_ge] with ω hω htend
  have hlt := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨n, hge, hlt_n⟩ := (hω.and hlt).exists
  linarith

/-- Explicit 1D counterexample to `theoremdevroye`: although `suppCeK` satisfies
`IsRepairedKernel 1` (and `IsPaperKernel 1`), `suppCeP` satisfies `IsPaperDist 1`, and
`suppCeSigma` satisfies all bandwidth conditions, uniform convergence in `essSup` fails almost
surely (staying bounded below by `1 / 8` eventually a.s.). -/
theorem suppCe_fails_convergence :
    IsRepairedKernel 1 suppCeK ∧
    IsPaperKernel 1 suppCeK ∧
    IsPaperDist 1 suppCeP ∧
    (∀ n, 0 < suppCeSigma n) ∧
    Tendsto suppCeSigma atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (suppCeSigma n) ^ (2 * 1) / Real.log n) atTop atTop ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ suppCeP), ∀ᶠ n : ℕ in atTop,
      (1 / 8 : ℝ) ≤ essSup (fun x ↦
        |kernelRegEstimator suppCeK (suppCeSigma n)
          (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - x 0|)
        (suppCeP.map Prod.fst)) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ suppCeP),
      ¬ Tendsto (fun n : ℕ ↦ essSup (fun x ↦
        |kernelRegEstimator suppCeK (suppCeSigma n)
          (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - x 0|)
        (suppCeP.map Prod.fst)) atTop (𝓝 0)) :=
  ⟨isRepairedKernel_suppCeK, isPaperKernel_suppCeK, isPaperDist_suppCeP, suppCeSigma_pos,
    suppCeSigma_tendsto_zero, suppCeSigma_bw, suppCe_essSup_eventually_ge,
    suppCe_not_tendsto_zero⟩

end MainCounterexample

end Papers.arxiv_2406_04068
