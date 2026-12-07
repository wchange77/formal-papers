module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Moseley, Heather Newman, Kirk
   Pruhs, Rudy Zhou, "Robust Gittins for Stochastic Scheduling", arXiv:2504.10743 (v1),
   https://arxiv.org/abs/2504.10743v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_10743.NonanticipatoryCoupling

/-!
# Two-Job Gittins Delay Optimality via Weiss Monotonicity

This module proves that for any pair of continuous nondecreasing attained-work trajectories `(x, y)`
completing jobs `j` and `k`, the two-job interference potential `phi` dominates the recursive
Gittins cross-delay `twoJobDelay` along the restricted Gittins order (`prop: gittins_opt`).

## Main declarations

- `phi`: two-job pairwise interference expectation over `atoms μ₁ × atoms μ₂`.
- `nextStartOf` and `twoJobDelay`: next unexecuted quantum start and recursive two-job delay.
- `gippOrder_filter_pair_props` and `nextStartOf_filter_pair_eq_zero`: structural invariants of
  `(gippOrder μ).filter (fun iq ↦ decide (iq.job = j ∨ iq.job = k))`.
- `twoJobDelay_le_phi`: `twoJobDelay μ j k S ≤ phi (μ j) (μ k) x y (nextStartOf μ j S) ...`.

## Source correspondence

Supports the proof of `\label{prop: gittins_opt}` in `arxiv-main.tex`
(`arXiv:2504.10743v1`), via Weiss's rank-monotonicity property (`arxiv-main.tex:557-559`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set ENNReal

namespace Papers.arxiv_2504_10743

/-! ### Two-job curve optimality via Weiss monotonicity and Gittins ranking -/

/-- Pairwise two-job interference potential `Φ(a₁, a₂)` along continuous work trajectories `(x, y)`
starting from remaining work levels `a₁, a₂`. -/
@[expose]
def phi (μ₁ μ₂ : Measure ℝ) (x y : ℝ → ℝ) (a₁ a₂ : ℝ) : ℝ :=
  ∑ p₁ ∈ atoms μ₁, ∑ p₂ ∈ atoms μ₂, (μ₁.real {p₁} * μ₂.real {p₂}) *
    if a₁ < p₁ ∧ a₂ < p₂ then
      min (p₂ - a₂) (max 0 (y (hitTime x p₁) - a₂)) +
        min (p₁ - a₁) (max 0 (x (hitTime y p₂) - a₁))
    else 0

lemma phi_def (μ₁ μ₂ : Measure ℝ) (x y : ℝ → ℝ) (a₁ a₂ : ℝ) :
    phi μ₁ μ₂ x y a₁ a₂ =
      ∑ p₁ ∈ atoms μ₁, ∑ p₂ ∈ atoms μ₂, (μ₁.real {p₁} * μ₂.real {p₂}) *
        if a₁ < p₁ ∧ a₂ < p₂ then
          min (p₂ - a₂) (max 0 (y (hitTime x p₁) - a₂)) +
            min (p₁ - a₁) (max 0 (x (hitTime y p₂) - a₁))
        else 0 := rfl

private def phiSplit₁ (μ₁ μ₂ : Measure ℝ) (x y : ℝ → ℝ) (a₁ a₂ : ℝ) : ℝ :=
  ∑ p₁ ∈ atoms μ₁, ∑ p₂ ∈ atoms μ₂, (μ₁.real {p₁} * μ₂.real {p₂}) *
    if a₁ < p₁ ∧ a₂ < p₂ then min (p₁ - a₁) (max 0 (x (hitTime y p₂) - a₁)) else 0

private def phiSplit₂ (μ₁ μ₂ : Measure ℝ) (x y : ℝ → ℝ) (a₁ a₂ : ℝ) : ℝ :=
  ∑ p₁ ∈ atoms μ₁, ∑ p₂ ∈ atoms μ₂, (μ₁.real {p₁} * μ₂.real {p₂}) *
    if a₁ < p₁ ∧ a₂ < p₂ then min (p₂ - a₂) (max 0 (y (hitTime x p₁) - a₂)) else 0

private lemma phi_eq_add (μ₁ μ₂ : Measure ℝ) (x y : ℝ → ℝ) (a₁ a₂ : ℝ) :
    phi μ₁ μ₂ x y a₁ a₂ = phiSplit₂ μ₁ μ₂ x y a₁ a₂ + phiSplit₁ μ₁ μ₂ x y a₁ a₂ := by
  dsimp [phi, phiSplit₁, phiSplit₂]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
  split_ifs <;> ring

private lemma phi_symm (μ₁ μ₂ : Measure ℝ) (x y : ℝ → ℝ) (a₁ a₂ : ℝ) :
    phi μ₁ μ₂ x y a₁ a₂ = phi μ₂ μ₁ y x a₂ a₁ := by
  dsimp [phi]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ ?_
  by_cases h1 : a₁ < p₁
  · by_cases h2 : a₂ < p₂
    · simp [h1, h2]; ring
    · simp [h2]
  · simp [h1]

private lemma scalar_residual_identity {p₁ a₁ q₁ u : ℝ} (hp : a₁ < p₁) (hq : 0 < q₁) :
    let z := min (a₁ + q₁) (max a₁ u)
    min (p₁ - a₁) q₁ -
      (min (p₁ - a₁) (max 0 (u - a₁)) -
        if a₁ + q₁ < p₁ then min (p₁ - (a₁ + q₁)) (max 0 (u - (a₁ + q₁))) else 0) =
      if z < p₁ then min (p₁ - z) (a₁ + q₁ - z) else 0 := by
  dsimp only
  rcases le_total u a₁ with hua | hau
  · have hmax1 : max 0 (u - a₁) = 0 := max_eq_left (by linarith)
    have hmax2 : max 0 (u - (a₁ + q₁)) = 0 := max_eq_left (by linarith)
    have hz : min (a₁ + q₁) (max a₁ u) = a₁ := by
      rw [max_eq_left hua, min_eq_right (by linarith)]
    rw [hmax1, hmax2, hz]
    simp only [hp, ↓reduceIte, add_sub_cancel_left]
    rw [min_eq_right (sub_nonneg.mpr hp.le)]
    split_ifs with hlt
    · rw [min_eq_right (by linarith : 0 ≤ p₁ - (a₁ + q₁))]; ring
    · ring
  · rcases le_total u (a₁ + q₁) with huq | hqu
    · have hmax1 : max 0 (u - a₁) = u - a₁ := max_eq_right (by linarith)
      have hmax2 : max 0 (u - (a₁ + q₁)) = 0 := max_eq_left (by linarith)
      have hz : min (a₁ + q₁) (max a₁ u) = u := by
        rw [max_eq_right hau, min_eq_right huq]
      rw [hmax1, hmax2, hz]
      rcases le_or_gt p₁ (a₁ + q₁) with hpaq | haqp
      · have hnot : ¬ (a₁ + q₁ < p₁) := not_lt.mpr hpaq
        simp only [hnot, ↓reduceIte, sub_zero, min_eq_left (by linarith : p₁ - a₁ ≤ q₁)]
        rcases le_or_gt p₁ u with hpu | hup
        · have hnot' : ¬ (u < p₁) := not_lt.mpr hpu
          simp [hnot', min_eq_left (by linarith : p₁ - a₁ ≤ u - a₁)]
        · simp [hup, min_eq_right (by linarith : u - a₁ ≤ p₁ - a₁),
            min_eq_left (by linarith : p₁ - u ≤ a₁ + q₁ - u)]
      · have hup : u < p₁ := lt_of_le_of_lt huq haqp
        simp only [haqp, hup, ↓reduceIte]
        rw [min_eq_right (by linarith : 0 ≤ p₁ - (a₁ + q₁)),
          min_eq_right (by linarith : u - a₁ ≤ p₁ - a₁),
          min_eq_right (by linarith : q₁ ≤ p₁ - a₁),
          min_eq_right (by linarith : a₁ + q₁ - u ≤ p₁ - u)]
        ring
    · have hmax1 : max 0 (u - a₁) = u - a₁ := max_eq_right (by linarith)
      have hmax2 : max 0 (u - (a₁ + q₁)) = u - (a₁ + q₁) := max_eq_right (by linarith)
      have hz : min (a₁ + q₁) (max a₁ u) = a₁ + q₁ := by
        rw [max_eq_right hau, min_eq_left hqu]
      rw [hmax1, hmax2, hz]
      rcases le_or_gt p₁ (a₁ + q₁) with hpaq | haqp
      · have hnot1 : ¬ (a₁ + q₁ < p₁) := not_lt.mpr hpaq
        simp [hnot1, min_eq_left (by linarith : p₁ - a₁ ≤ q₁),
          min_eq_left (by linarith : p₁ - a₁ ≤ u - a₁)]
      · simp only [haqp, ↓reduceIte]
        have hmin_q : min (p₁ - a₁) q₁ = q₁ := min_eq_right (by linarith)
        rw [hmin_q, min_eq_right (by linarith : a₁ + q₁ - (a₁ + q₁) ≤ p₁ - (a₁ + q₁)), sub_self]
        rcases le_total p₁ u with hpu | hup
        · rw [min_eq_left (by linarith : p₁ - a₁ ≤ u - a₁),
            min_eq_left (by linarith : p₁ - (a₁ + q₁) ≤ u - (a₁ + q₁))]
          ring
        · rw [min_eq_right (by linarith : u - a₁ ≤ p₁ - a₁),
            min_eq_right (by linarith : u - (a₁ + q₁) ≤ p₁ - (a₁ + q₁))]
          ring

private lemma div_rank_mul_Ioc_le_workGain {μ : Measure ℝ} (hμ : IsFiniteSupportNonnegDist μ)
    {a d ρ : ℝ} (hρ : 0 < ρ) (hmax : maxRank μ a ≤ ρ) (hd : 0 ≤ d) :
    (1 / ρ) * μ.real (Ioc a (a + d)) ≤ workGain μ d a := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · rw [add_zero, Ioc_self, measureReal_empty, mul_zero, workGain_eq_sum_atoms hμ]
    exact Finset.sum_nonneg fun x hx ↦
      mul_nonneg measureReal_nonneg (le_min (by linarith [(Finset.mem_filter.mp hx).2]) le_rfl)
  · by_cases hy : 0 < μ.real (Ioi a)
    · have hwg : 0 < workGain μ d a := workGain_pos_of_pos hμ hd_pos hy
      have hr : rank μ d a ≤ ρ := (rank_le_maxRank hμ a hd).trans hmax
      rw [rank_eq_workGain_ratio hμ d a] at hr
      have hmul : μ.real (Ioc a (a + d)) ≤ ρ * workGain μ d a := (div_le_iff₀ hwg).mp hr
      calc
        (1 / ρ) * μ.real (Ioc a (a + d)) ≤ (1 / ρ) * (ρ * workGain μ d a) := by gcongr
        _ = workGain μ d a := by field_simp [hρ.ne']
    · push Not at hy
      have hy0 : μ.real (Ioi a) = 0 := le_antisymm hy measureReal_nonneg
      have hIoc0 : μ.real (Ioc a (a + d)) = 0 := by
        have hle := measureReal_mono (s₁ := Ioc a (a + d)) (s₂ := Ioi a)
          (fun _ hx ↦ hx.1) (measure_ne_top μ (Ioi a))
        linarith [@measureReal_nonneg ℝ _ μ (Ioc a (a + d))]
      rw [hIoc0, mul_zero, workGain_eq_sum_atoms hμ]
      exact Finset.sum_nonneg fun x hx ↦
        mul_nonneg measureReal_nonneg (le_min (by linarith [(Finset.mem_filter.mp hx).2]) hd)

private lemma workGain_weiss_le {μ : Measure ℝ} (hμ : IsFiniteSupportNonnegDist μ)
    {a qStar z : ℝ} (hq : 0 < qStar) (hmax : ∀ q ≥ 0, rank μ q a ≤ rank μ qStar a)
    (hr_pos : 0 < rank μ qStar a) (haz : a ≤ z) (hzq : z ≤ a + qStar) :
    workGain μ (a + qStar - z) z ≤ (1 / rank μ qStar a) * μ.real (Ioc z (a + qStar)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases eq_or_lt_of_le hzq with rfl | hz_lt
  · rw [Ioc_self, measureReal_empty, mul_zero, sub_self, workGain_eq_sum_atoms hμ]
    exact Finset.sum_nonpos fun x _ ↦
      mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (min_le_right _ _)
  · by_cases hy : 0 < μ.real (Ioi z)
    · have hd : 0 < a + qStar - z := by linarith
      have hwg : 0 < workGain μ (a + qStar - z) z := workGain_pos_of_pos hμ hd hy
      have hr : rank μ qStar a ≤ rank μ (a + qStar - z) z := by
        rcases eq_or_lt_of_le haz with rfl | haz_lt
        · simp
        · have hweiss := weiss_rank_monotone hμ (ζ := z - a) hq hmax (by linarith) (by linarith)
            (by simpa [add_sub_cancel] using hy)
          have h1 : qStar - (z - a) = a + qStar - z := by ring
          have h2 : a + (z - a) = z := by ring
          rwa [h1, h2] at hweiss
      rw [rank_eq_workGain_ratio hμ (a + qStar - z) z] at hr
      have hadd : z + (a + qStar - z) = a + qStar := by ring
      rw [hadd] at hr
      have hmul : rank μ qStar a * workGain μ (a + qStar - z) z ≤ μ.real (Ioc z (a + qStar)) :=
        (le_div_iff₀ hwg).mp hr
      calc
        workGain μ (a + qStar - z) z
            = (1 / rank μ qStar a) * (rank μ qStar a * workGain μ (a + qStar - z) z) := by
              field_simp [hr_pos.ne']
        _ ≤ (1 / rank μ qStar a) * μ.real (Ioc z (a + qStar)) := by gcongr
    · push Not at hy
      have hy0 : μ.real (Ioi z) = 0 := le_antisymm hy measureReal_nonneg
      have hIoc0 : μ.real (Ioc z (a + qStar)) = 0 := by
        have hle := measureReal_mono (s₁ := Ioc z (a + qStar)) (s₂ := Ioi z)
          (fun _ hx ↦ hx.1) (measure_ne_top μ (Ioi z))
        linarith [@measureReal_nonneg ℝ _ μ (Ioc z (a + qStar))]
      have hwg0 : workGain μ (a + qStar - z) z = 0 := by
        rw [workGain_eq_sum_atoms hμ]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hmem : x ∈ (atoms μ).filter (· > z) := hx
        have hxp : (atoms μ).filter (· > z) = ∅ := by
          by_contra hne
          have hne' : ((atoms μ).filter (· > z)).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr hne
          rcases hne' with ⟨x₀, hx₀⟩
          have hx₀' := Finset.mem_filter.mp hx₀
          have h0 := measureReal_Ioi_eq_sum_atoms hμ z
          have hpos : 0 < μ.real (Ioi z) := by
            rw [h0]
            exact Finset.sum_pos' (fun _ _ ↦ measureReal_nonneg)
              ⟨x₀, Finset.mem_filter.mpr hx₀', (mem_atoms_iff_real hμ).mp hx₀'.1⟩
          linarith
        rw [hxp] at hmem
        simp at hmem
      rw [hwg0, hIoc0, mul_zero]

private lemma phi_step_left {μ₁ μ₂ : Measure ℝ}
    (hμ₁ : IsFiniteSupportNonnegDist μ₁) (hμ₂ : IsFiniteSupportNonnegDist μ₂)
    {x y : ℝ → ℝ}
    (hx0 : ∀ t ≤ 0, x t = 0) (hx_mono : Monotone x) (hx_cont : Continuous x)
    (hx_reach : ∃ T ≥ 0, maxSupport μ₁ ≤ x T)
    (hy0 : ∀ t ≤ 0, y t = 0) (hy_mono : Monotone y) (hy_cont : Continuous y)
    (hy_reach : ∃ T ≥ 0, maxSupport μ₂ ≤ y T)
    {a₁ a₂ q₁ : ℝ} (hq₁ : 0 < q₁)
    (hrem₁ : 0 < μ₁.real (Ioi a₁))
    (hq₁_max : ∀ q ≥ 0, rank μ₁ q a₁ ≤ rank μ₁ q₁ a₁)
    (hrank₂ : maxRank μ₂ a₂ ≤ rank μ₁ q₁ a₁) :
    μ₂.real (Ioi a₂) * workGain μ₁ q₁ a₁ + phi μ₁ μ₂ x y (a₁ + q₁) a₂ ≤
      phi μ₁ μ₂ x y a₁ a₂ := by
  have hprob₁ : IsProbabilityMeasure μ₁ := hμ₁.isProbabilityMeasure
  have hprob₂ : IsProbabilityMeasure μ₂ := hμ₂.isProbabilityMeasure
  set ρ₁ := rank μ₁ q₁ a₁
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (maxRank_pos hμ₁ hrem₁)
    (by
      rcases optTargetAtom_mem_and_max hμ₁ hrem₁ with ⟨hmem, _, _⟩
      have hgt : a₁ < optTargetAtom μ₁ a₁ := (Finset.mem_filter.mp hmem).2
      exact hq₁_max (optTargetAtom μ₁ a₁ - a₁) (by linarith))
  have hphi₂_diff :
      phiSplit₂ μ₁ μ₂ x y a₁ a₂ - phiSplit₂ μ₁ μ₂ x y (a₁ + q₁) a₂ =
        ∑ p₁ ∈ (atoms μ₁).filter (fun p₁ ↦ a₁ < p₁ ∧ p₁ ≤ a₁ + q₁),
          μ₁.real {p₁} * workGain μ₂ (max 0 (y (hitTime x p₁) - a₂)) a₂ := by
    dsimp [phiSplit₂]
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    by_cases hp1 : a₁ < p₁
    · by_cases hpq : p₁ ≤ a₁ + q₁
      · have hnot : ¬ (a₁ + q₁ < p₁) := not_lt.mpr hpq
        simp only [hp1, hpq, true_and, hnot, false_and, ↓reduceIte, mul_zero, sub_zero]
        rw [workGain_eq_sum_atoms hμ₂, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        by_cases hp2 : a₂ < p₂
        · simp only [hp2, ↓reduceIte]
          ring
        · simp [hp2]
      · have hpq' : a₁ + q₁ < p₁ := lt_of_not_ge hpq
        simp only [hp1, hpq', true_and, hpq, and_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun p₂ _ ↦ by split_ifs <;> ring
    · have hnot : ¬ (a₁ + q₁ < p₁) := fun h ↦ hp1 (by linarith)
      simp only [hp1, hnot, false_and, ↓reduceIte, mul_zero, sub_zero, Finset.sum_const_zero]
  have hphi₁_diff :
      μ₂.real (Ioi a₂) * workGain μ₁ q₁ a₁ -
        (phiSplit₁ μ₁ μ₂ x y a₁ a₂ - phiSplit₁ μ₁ μ₂ x y (a₁ + q₁) a₂) =
        ∑ p₂ ∈ (atoms μ₂).filter (· > a₂), μ₂.real {p₂} *
          let z := min (a₁ + q₁) (max a₁ (x (hitTime y p₂)))
          workGain μ₁ (a₁ + q₁ - z) z := by
    rw [measureReal_Ioi_eq_sum_atoms hμ₂ a₂, Finset.sum_mul]
    dsimp [phiSplit₁]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    by_cases hp2 : a₂ < p₂
    · simp only [hp2, ↓reduceIte, and_true]
      set u := x (hitTime y p₂)
      set z := min (a₁ + q₁) (max a₁ u)
      rw [workGain_eq_sum_atoms hμ₁, Finset.mul_sum, Finset.sum_filter,
        ← Finset.sum_sub_distrib]
      have hrhs : workGain μ₁ (a₁ + q₁ - z) z =
          ∑ p₁ ∈ atoms μ₁,
            if z < p₁ then μ₁.real {p₁} * min (p₁ - z) (a₁ + q₁ - z) else 0 := by
        rw [workGain_eq_sum_atoms hμ₁, Finset.sum_filter]
      rw [hrhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      by_cases hp1 : a₁ < p₁
      · simp only [hp1, ↓reduceIte]
        have hstep := scalar_residual_identity (u := u) hp1 hq₁
        dsimp only at hstep
        have hsub : μ₂.real {p₂} * (μ₁.real {p₁} * min (p₁ - a₁) q₁) -
            (μ₁.real {p₁} * μ₂.real {p₂} * min (p₁ - a₁) (max 0 (u - a₁)) -
              μ₁.real {p₁} * μ₂.real {p₂} *
                if a₁ + q₁ < p₁ then min (p₁ - (a₁ + q₁)) (max 0 (u - (a₁ + q₁))) else 0) =
            μ₂.real {p₂} * μ₁.real {p₁} *
              (min (p₁ - a₁) q₁ - (min (p₁ - a₁) (max 0 (u - a₁)) -
                if a₁ + q₁ < p₁ then min (p₁ - (a₁ + q₁)) (max 0 (u - (a₁ + q₁))) else 0)) := by
          split_ifs <;> ring
        rw [hsub, hstep]
        split_ifs <;> ring
      · have hnot1 : ¬ (a₁ + q₁ < p₁) := fun h ↦ hp1 (by linarith)
        have hnot2 : ¬ (z < p₁) := by
          have haz : a₁ ≤ z := le_min (by linarith) (le_max_left _ _)
          exact fun h ↦ hp1 (lt_of_le_of_lt haz h)
        simp [hp1, hnot1, hnot2]
    · simp only [hp2, ↓reduceIte, and_false, mul_zero, sub_self, Finset.sum_const_zero]
  have hpos_ge :
      (1 / ρ₁) * ∑ p₁ ∈ (atoms μ₁).filter (fun p₁ ↦ a₁ < p₁ ∧ p₁ ≤ a₁ + q₁),
          ∑ p₂ ∈ (atoms μ₂).filter (fun p₂ ↦ a₂ < p₂ ∧ p₂ ≤ y (hitTime x p₁)),
            μ₁.real {p₁} * μ₂.real {p₂} ≤
        phiSplit₂ μ₁ μ₂ x y a₁ a₂ - phiSplit₂ μ₁ μ₂ x y (a₁ + q₁) a₂ := by
    rw [hphi₂_diff, Finset.mul_sum]
    refine Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
    have hp₁' := (Finset.mem_filter.mp hp₁).1
    have hw_nonneg : 0 ≤ max 0 (y (hitTime x p₁) - a₂) := le_max_left _ _
    have hdiv := div_rank_mul_Ioc_le_workGain hμ₂ hρ₁_pos hrank₂ hw_nonneg
    have hIoc_eq : μ₂.real (Ioc a₂ (a₂ + max 0 (y (hitTime x p₁) - a₂))) =
        ∑ p₂ ∈ (atoms μ₂).filter (fun p₂ ↦ a₂ < p₂ ∧ p₂ ≤ y (hitTime x p₁)), μ₂.real {p₂} := by
      rw [measureReal_Ioc_eq_sum_atoms hμ₂]
      refine congrArg (fun S ↦ ∑ p₂ ∈ S, μ₂.real {p₂}) ?_
      ext p₂
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        rcases le_total a₂ (y (hitTime x p₁)) with hle | hle
        · rw [max_eq_right (sub_nonneg.mpr hle)] at h3; linarith
        · rw [max_eq_left (sub_nonpos.mpr hle), add_zero] at h3; linarith
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        exact le_trans h3 (by linarith [le_max_right 0 (y (hitTime x p₁) - a₂)])
    rw [hIoc_eq] at hdiv
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hdiv measureReal_nonneg
  have hneg_le :
      μ₂.real (Ioi a₂) * workGain μ₁ q₁ a₁ -
        (phiSplit₁ μ₁ μ₂ x y a₁ a₂ - phiSplit₁ μ₁ μ₂ x y (a₁ + q₁) a₂) ≤
      (1 / ρ₁) * ∑ p₂ ∈ (atoms μ₂).filter (· > a₂),
        ∑ p₁ ∈ (atoms μ₁).filter
          (fun p₁ ↦ min (a₁ + q₁) (max a₁ (x (hitTime y p₂))) < p₁ ∧ p₁ ≤ a₁ + q₁),
          μ₂.real {p₂} * μ₁.real {p₁} := by
    rw [hphi₁_diff, Finset.mul_sum]
    refine Finset.sum_le_sum fun p₂ hp₂ ↦ ?_
    set z := min (a₁ + q₁) (max a₁ (x (hitTime y p₂)))
    have haz : a₁ ≤ z := le_min (by linarith) (le_max_left _ _)
    have hzq : z ≤ a₁ + q₁ := min_le_left _ _
    have hwg := workGain_weiss_le hμ₁ hq₁ hq₁_max hρ₁_pos haz hzq
    have hadd : z + (a₁ + q₁ - z) = a₁ + q₁ := by ring
    rw [measureReal_Ioc_eq_sum_atoms hμ₁ z (a₁ + q₁)] at hwg
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hwg measureReal_nonneg
  have hsum_pair_le :
      ∑ p₂ ∈ (atoms μ₂).filter (· > a₂),
        ∑ p₁ ∈ (atoms μ₁).filter
          (fun p₁ ↦ min (a₁ + q₁) (max a₁ (x (hitTime y p₂))) < p₁ ∧ p₁ ≤ a₁ + q₁),
          μ₂.real {p₂} * μ₁.real {p₁} ≤
      ∑ p₁ ∈ (atoms μ₁).filter (fun p₁ ↦ a₁ < p₁ ∧ p₁ ≤ a₁ + q₁),
        ∑ p₂ ∈ (atoms μ₂).filter (fun p₂ ↦ a₂ < p₂ ∧ p₂ ≤ y (hitTime x p₁)),
          μ₁.real {p₁} * μ₂.real {p₂} := by
    let F₁ := fun (p₁ : ℝ) (p₂ : ℝ) ↦
      if min (a₁ + q₁) (max a₁ (x (hitTime y p₂))) < p₁ ∧ p₁ ≤ a₁ + q₁ ∧ a₂ < p₂
      then μ₁.real {p₁} * μ₂.real {p₂} else 0
    let F₂ := fun (p₁ : ℝ) (p₂ : ℝ) ↦
      if a₁ < p₁ ∧ p₁ ≤ a₁ + q₁ ∧ a₂ < p₂ ∧ p₂ ≤ y (hitTime x p₁)
      then μ₁.real {p₁} * μ₂.real {p₂} else 0
    have hlhs_eq :
        ∑ p₂ ∈ (atoms μ₂).filter (· > a₂),
          ∑ p₁ ∈ (atoms μ₁).filter
            (fun p₁ ↦ min (a₁ + q₁) (max a₁ (x (hitTime y p₂))) < p₁ ∧ p₁ ≤ a₁ + q₁),
            μ₂.real {p₂} * μ₁.real {p₁} =
        ∑ p₁ ∈ atoms μ₁, ∑ p₂ ∈ atoms μ₂, F₁ p₁ p₂ := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      by_cases hp2 : a₂ < p₂
      · simp only [hp2, ↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        dsimp [F₁]
        simp only [hp2, and_true]
        split_ifs <;> ring
      · simp only [hp2, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun p₁ _ ↦ ?_
        dsimp [F₁]
        simp [hp2]
    have hrhs_eq :
        ∑ p₁ ∈ (atoms μ₁).filter (fun p₁ ↦ a₁ < p₁ ∧ p₁ ≤ a₁ + q₁),
          ∑ p₂ ∈ (atoms μ₂).filter (fun p₂ ↦ a₂ < p₂ ∧ p₂ ≤ y (hitTime x p₁)),
            μ₁.real {p₁} * μ₂.real {p₂} =
        ∑ p₁ ∈ atoms μ₁, ∑ p₂ ∈ atoms μ₂, F₂ p₁ p₂ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      by_cases h1 : a₁ < p₁ ∧ p₁ ≤ a₁ + q₁
      · simp only [h1.1, h1.2, and_self, ↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        dsimp [F₂]
        simp only [h1.1, h1.2, true_and]
      · simp only [h1, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun p₂ _ ↦ ?_
        dsimp [F₂]
        by_cases ha : a₁ < p₁
        · have hb : ¬ (p₁ ≤ a₁ + q₁) := fun hb ↦ h1 ⟨ha, hb⟩
          simp [hb]
        · simp [ha]
    rw [hlhs_eq, hrhs_eq]
    refine Finset.sum_le_sum fun p₁ hp₁ ↦ Finset.sum_le_sum fun p₂ hp₂ ↦ ?_
    dsimp [F₁, F₂]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      rcases h1 with ⟨hz_lt, hpq, hp2_gt⟩
      have hp₁_le : p₁ ≤ maxSupport μ₁ := le_maxSupport_of_mem_atoms hμ₁ hp₁
      have hp₂_le : p₂ ≤ maxSupport μ₂ := le_maxSupport_of_mem_atoms hμ₂ hp₂
      have hp₁_0 : 0 ≤ p₁ := nonneg_of_mem_atoms hμ₁ hp₁
      have hp₂_0 : 0 ≤ p₂ := nonneg_of_mem_atoms hμ₂ hp₂
      have hz_eq : min (a₁ + q₁) (max a₁ (x (hitTime y p₂))) = max a₁ (x (hitTime y p₂)) := by
        by_contra hne
        have hlt1 : a₁ + q₁ < max a₁ (x (hitTime y p₂)) :=
          lt_of_not_ge fun hge ↦ hne (min_eq_right hge)
        rw [min_eq_left hlt1.le] at hz_lt
        linarith
      rw [hz_eq] at hz_lt
      have ha1_lt : a₁ < p₁ := lt_of_le_of_lt (le_max_left _ _) hz_lt
      have hx_lt : x (hitTime y p₂) < p₁ := lt_of_le_of_lt (le_max_right _ _) hz_lt
      have hr₁ : ∃ T ≥ 0, p₁ ≤ x T := by
        rcases hx_reach with ⟨T, hT0, hT⟩
        exact ⟨T, hT0, hp₁_le.trans hT⟩
      have hr₂ : ∃ T ≥ 0, p₂ ≤ y T := by
        rcases hy_reach with ⟨T, hT0, hT⟩
        exact ⟨T, hT0, hp₂_le.trans hT⟩
      have hp2_y : p₂ ≤ y (hitTime x p₁) :=
        apply_mono_of_hitTime_lt hx0 hx_mono hx_cont hy0 hy_mono hy_cont hp₁_0 hp₂_0 hr₁ hr₂ hx_lt
      exact h2 ⟨ha1_lt, hpq, hp2_gt, hp2_y⟩
    · exact mul_nonneg measureReal_nonneg measureReal_nonneg
    · exact le_rfl
  have hfinal_neg :
      μ₂.real (Ioi a₂) * workGain μ₁ q₁ a₁ -
        (phiSplit₁ μ₁ μ₂ x y a₁ a₂ - phiSplit₁ μ₁ μ₂ x y (a₁ + q₁) a₂) ≤
      phiSplit₂ μ₁ μ₂ x y a₁ a₂ - phiSplit₂ μ₁ μ₂ x y (a₁ + q₁) a₂ := by
    have hmul : (1 / ρ₁) *
        ∑ p₂ ∈ (atoms μ₂).filter (· > a₂),
          ∑ p₁ ∈ (atoms μ₁).filter
            (fun p₁ ↦ min (a₁ + q₁) (max a₁ (x (hitTime y p₂))) < p₁ ∧ p₁ ≤ a₁ + q₁),
            μ₂.real {p₂} * μ₁.real {p₁} ≤
        (1 / ρ₁) * ∑ p₁ ∈ (atoms μ₁).filter (fun p₁ ↦ a₁ < p₁ ∧ p₁ ≤ a₁ + q₁),
          ∑ p₂ ∈ (atoms μ₂).filter (fun p₂ ↦ a₂ < p₂ ∧ p₂ ≤ y (hitTime x p₁)),
            μ₁.real {p₁} * μ₂.real {p₂} :=
      mul_le_mul_of_nonneg_left hsum_pair_le (by positivity)
    exact (hneg_le.trans hmul).trans hpos_ge
  rw [phi_eq_add μ₁ μ₂ x y a₁ a₂, phi_eq_add μ₁ μ₂ x y (a₁ + q₁) a₂]
  linarith

/-! ### Pairwise Gittins cross-delay and `gippCost` comparison -/

/-- Starting offset of the next unexecuted quantum for job `m` in suffix list `S`, or
`maxSupport (μ m)` if `S` contains no quantum for `m`. -/
@[expose]
def nextStartOf {J : Type*} (μ : J → Measure ℝ) (m : J) [DecidableEq J]
    (S : List (IndexedQuantum J)) : ℝ :=
  match S.find? (fun iq ↦ decide (iq.job = m)) with
  | some iq => iq.start
  | none => maxSupport (μ m)

lemma nextStartOf_def {J : Type*} (μ : J → Measure ℝ) (m : J) [DecidableEq J]
    (S : List (IndexedQuantum J)) :
    nextStartOf μ m S =
      match S.find? (fun iq ↦ decide (iq.job = m)) with
      | some iq => iq.start
      | none => maxSupport (μ m) := rfl

/-- Recursive pairwise delay accumulated between distinct jobs `j` and `k` over a quantum suffix
`S`. -/
@[expose]
def twoJobDelay {J : Type*} [DecidableEq J] (μ : J → Measure ℝ) (j k : J) :
    List (IndexedQuantum J) → ℝ
  | [] => 0
  | iq :: iqs =>
    (if iq.job = j then
      (μ k).real (Ioi (nextStartOf μ k iqs)) * workGain (μ j) iq.len iq.start
    else
      (μ j).real (Ioi (nextStartOf μ j iqs)) * workGain (μ k) iq.len iq.start) +
    twoJobDelay μ j k iqs

@[simp]
lemma twoJobDelay_nil {J : Type*} [DecidableEq J] (μ : J → Measure ℝ) (j k : J) :
    twoJobDelay μ j k [] = 0 := rfl

@[simp]
lemma twoJobDelay_cons {J : Type*} [DecidableEq J] (μ : J → Measure ℝ) (j k : J)
    (iq : IndexedQuantum J) (iqs : List (IndexedQuantum J)) :
    twoJobDelay μ j k (iq :: iqs) =
      (if iq.job = j then
        (μ k).real (Ioi (nextStartOf μ k iqs)) * workGain (μ j) iq.len iq.start
      else
        (μ j).real (Ioi (nextStartOf μ j iqs)) * workGain (μ k) iq.len iq.start) +
      twoJobDelay μ j k iqs := rfl


private lemma find?_eq_head?_filter {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.find? p = (L.filter p).head?
  | [] => rfl
  | x :: xs => by
    simp only [List.find?, List.filter_cons]
    by_cases hp : p x = true <;> simp [hp]

private lemma nextStartOf_cons_ne {J : Type*} [DecidableEq J] (μ : J → Measure ℝ)
    {m : J} {iq : IndexedQuantum J} (hne : iq.job ≠ m) (iqs : List (IndexedQuantum J)) :
    nextStartOf μ m (iq :: iqs) = nextStartOf μ m iqs := by
  simp [nextStartOf, hne]

lemma nextStartOf_filter_eq {J : Type*} [DecidableEq J] (μ : J → Measure ℝ)
    (j k m : J) (hm : m = j ∨ m = k) :
    ∀ S : List (IndexedQuantum J),
      nextStartOf μ m (S.filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) =
        nextStartOf μ m S
  | [] => rfl
  | iq :: iqs => by
    simp only [List.filter_cons]
    by_cases hjk : iq.job = j ∨ iq.job = k
    · simp only [hjk, decide_true, ↓reduceIte, nextStartOf, List.find?_cons]
      by_cases hjm : iq.job = m
      · simp [hjm]
      · simp only [hjm, decide_false]
        exact nextStartOf_filter_eq μ j k m hm iqs
    · have hne : iq.job ≠ m := by
        intro heq
        rcases hm with rfl | rfl <;> exact hjk (by simp [heq])
      simp only [hjk, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [nextStartOf_cons_ne μ hne, nextStartOf_filter_eq μ j k m hm iqs]

private lemma gippOrder_iq_props {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m)) {iq : IndexedQuantum J} (hiq : iq ∈ gippOrder μ) :
    0 ≤ iq.start ∧ 0 < iq.len ∧ 0 < (μ iq.job).real (Ioi iq.start) ∧
      (∀ q ≥ 0, rank (μ iq.job) q iq.start ≤ rank (μ iq.job) iq.len iq.start) ∧
      (iq.qRank = maxRank (μ iq.job) iq.start ∧
        maxRank (μ iq.job) iq.start = rank (μ iq.job) iq.len iq.start) := by
  have hm := (mem_gippOrder_iff μ iq).mp hiq
  simp only [jobIndexedQuanta_def, List.mem_mapIdx] at hm
  rcases hm with ⟨idx, hidx, heq⟩
  have hmem_pairs := List.getElem_mem hidx
  have hsupp := (jobQuantumPairs_support_and_complete (hμ iq.job)).1 _ hmem_pairs
  have hstart_eq : iq.start = ((jobQuantumPairs (μ iq.job))[idx]'hidx).1 :=
    (congrArg IndexedQuantum.start heq).symm
  have hlen_eq : iq.len = ((jobQuantumPairs (μ iq.job))[idx]'hidx).2 :=
    (congrArg IndexedQuantum.len heq).symm
  have hrank_eq : iq.qRank = maxRank (μ iq.job) ((jobQuantumPairs (μ iq.job))[idx]'hidx).1 :=
    (congrArg IndexedQuantum.qRank heq).symm
  have hstart_nonneg : 0 ≤ iq.start := by
    rw [hstart_eq, jobQuantumPairs_start_eq_sum (hμ iq.job) idx hidx]
    exact List.sum_nonneg fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨yq, hyq, rfl⟩
      exact ((jobQuantumPairs_support_and_complete (hμ iq.job)).1 yq
        ((List.take_sublist _ _).subset hyq)).1.le
  have hlen_pos : 0 < iq.len := hlen_eq ▸ hsupp.1
  have hy_pos : 0 < (μ iq.job).real (Ioi iq.start) := by
    have : IsProbabilityMeasure (μ iq.job) := (hμ iq.job).isProbabilityMeasure
    have hatom : iq.start + iq.len ∈ atoms (μ iq.job) := by
      rw [hstart_eq, hlen_eq]; exact hsupp.2.1
    have hlt : iq.start < iq.start + iq.len := by linarith
    have hmem_Ioi : iq.start + iq.len ∈ Ioi iq.start := hlt
    have hle := measureReal_mono (Set.singleton_subset_iff.mpr hmem_Ioi)
      (measure_ne_top (μ iq.job) (Ioi iq.start))
    linarith [(mem_atoms_iff_real (hμ iq.job)).mp hatom]
  refine ⟨hstart_nonneg, hlen_pos, hy_pos, ?_, ?_, ?_⟩
  · rw [hstart_eq, hlen_eq]
    exact hsupp.2.2.1
  · rw [hrank_eq, hstart_eq]
  · rw [hstart_eq, hlen_eq]
    exact hsupp.2.2.2.symm

private lemma suffix_cons_step {J : Type*} {μ : J → Measure ℝ}
    (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m)) {m : J} [DecidableEq J]
    {iq : IndexedQuantum J} (hiq : iq.job = m) (iqs : List (IndexedQuantum J))
    (hsuf : ((iq :: iqs).filter (fun a ↦ decide (a.job = m))).IsSuffix (jobIndexedQuanta μ m)) :
    ((iqs.filter (fun a ↦ decide (a.job = m))).IsSuffix (jobIndexedQuanta μ m)) ∧
      iq.start + iq.len = nextStartOf μ m iqs := by
  simp only [List.filter_cons, hiq, decide_true, ↓reduceIte] at hsuf
  rcases hsuf with ⟨pref, hpref⟩
  refine ⟨⟨pref ++ [iq], by simpa [List.append_assoc] using hpref⟩, ?_⟩
  rw [nextStartOf, find?_eq_head?_filter]
  have hlen_pre : pref.length < (jobIndexedQuanta μ m).length := by
    rw [← hpref, List.length_append, List.length_cons]
    omega
  have hiq_get : iq = (jobIndexedQuanta μ m)[pref.length]'hlen_pre := by
    have h1 : (pref ++ iq :: iqs.filter (fun a ↦ decide (a.job = m)))[pref.length]'(by
        rw [List.length_append, List.length_cons]; omega) = iq := by
      simp
    simpa [hpref] using h1.symm
  have hlen_pairs : pref.length < (jobQuantumPairs (μ m)).length := by
    rwa [jobIndexedQuanta_def, List.length_mapIdx] at hlen_pre
  have hstart_iq : iq.start = ((jobQuantumPairs (μ m))[pref.length]'hlen_pairs).1 := by
    simp only [hiq_get, jobIndexedQuanta_def, List.getElem_mapIdx]
  have hlen_iq : iq.len = ((jobQuantumPairs (μ m))[pref.length]'hlen_pairs).2 := by
    simp only [hiq_get, jobIndexedQuanta_def, List.getElem_mapIdx]
  cases hfilt : iqs.filter (fun a ↦ decide (a.job = m)) with
  | nil =>
    rw [hfilt] at hpref
    simp only [List.head?_nil]
    have hlen_eq : pref.length + 1 = (jobQuantumPairs (μ m)).length := by
      have h1 := congrArg List.length hpref
      simp only [List.length_append, List.length_singleton, jobIndexedQuanta_def,
        List.length_mapIdx] at h1
      exact h1
    have htake : (jobQuantumPairs (μ m)).take (pref.length + 1) = jobQuantumPairs (μ m) :=
      List.take_of_length_le hlen_eq.ge
    rw [hstart_iq, hlen_iq, jobQuantumPairs_start_eq_sum (hμ m) pref.length hlen_pairs]
    have hsum := (jobQuantumPairs_support_and_complete (hμ m)).2
    rw [← htake, List.take_add_one, List.getElem?_eq_getElem hlen_pairs,
      Option.toList_some, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton] at hsum
    linarith
  | cons iq' rest =>
    rw [hfilt] at hpref
    simp only [List.head?_cons]
    have hlen_succ : pref.length + 1 < (jobIndexedQuanta μ m).length := by
      rw [← hpref, List.length_append, List.length_cons, List.length_cons]
      omega
    have hiq'_get : iq' = (jobIndexedQuanta μ m)[pref.length + 1]'hlen_succ := by
      have h1 : (pref ++ iq :: iq' :: rest)[pref.length + 1]'(by
          rw [List.length_append, List.length_cons, List.length_cons]; omega) = iq' := by
        simp [List.getElem_append_right]
      simpa [hpref] using h1.symm
    have hlen_pairs1 : pref.length + 1 < (jobQuantumPairs (μ m)).length := by
      rwa [jobIndexedQuanta_def, List.length_mapIdx] at hlen_succ
    have hstart_iq' : iq'.start = ((jobQuantumPairs (μ m))[pref.length + 1]'hlen_pairs1).1 := by
      simp only [hiq'_get, jobIndexedQuanta_def, List.getElem_mapIdx]
    rw [hstart_iq, hlen_iq, hstart_iq',
      jobQuantumPairs_start_eq_sum (hμ m) pref.length hlen_pairs,
      jobQuantumPairs_start_eq_sum (hμ m) (pref.length + 1) hlen_pairs1,
      List.take_add_one, List.getElem?_eq_getElem hlen_pairs, Option.toList_some,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

lemma twoJobDelay_le_phi {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m))
    {j k : J} (hjk : j ≠ k) {x y : ℝ → ℝ}
    (hx0 : ∀ t ≤ 0, x t = 0) (hx_mono : Monotone x) (hx_cont : Continuous x)
    (hx_reach : ∃ T ≥ 0, maxSupport (μ j) ≤ x T)
    (hy0 : ∀ t ≤ 0, y t = 0) (hy_mono : Monotone y) (hy_cont : Continuous y)
    (hy_reach : ∃ T ≥ 0, maxSupport (μ k) ≤ y T) :
    ∀ S : List (IndexedQuantum J),
      S.Pairwise (fun a b ↦ b.qRank ≤ a.qRank ∧ (a.job = b.job → a.idx < b.idx)) →
      (∀ iq ∈ S, iq ∈ gippOrder μ ∧ (iq.job = j ∨ iq.job = k)) →
      (∀ m, m = j ∨ m = k →
        (S.filter (fun iq ↦ decide (iq.job = m))).IsSuffix (jobIndexedQuanta μ m)) →
      twoJobDelay μ j k S ≤ phi (μ j) (μ k) x y (nextStartOf μ j S) (nextStartOf μ k S) := by
  intro S
  induction S with
  | nil =>
    intro _ _ _
    simp only [twoJobDelay, nextStartOf, List.find?_nil]
    have hzero : phi (μ j) (μ k) x y (maxSupport (μ j)) (maxSupport (μ k)) = 0 := by
      dsimp [phi]
      refine Finset.sum_eq_zero fun p₁ hp₁ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
      have hle := le_maxSupport_of_mem_atoms (hμ j) hp₁
      have hnot : ¬ (maxSupport (μ j) < p₁ ∧ maxSupport (μ k) < p₂) := fun h ↦ by linarith
      simp [hnot]
    rw [hzero]
  | cons iq iqs ih =>
    intro hpw hmem hsuf
    obtain ⟨hiq_all, htail_pw⟩ := List.pairwise_cons.mp hpw
    have hmem_iq := hmem iq (List.mem_cons_self ..)
    have hmem_tail : ∀ a ∈ iqs, a ∈ gippOrder μ ∧ (a.job = j ∨ a.job = k) :=
      fun a ha ↦ hmem a (List.mem_cons_of_mem _ ha)
    have hiq_props := gippOrder_iq_props hμ hmem_iq.1
    rcases hmem_iq.2 with hjob_j | hjob_k
    · obtain ⟨hsuf_j_tail, hstart_step⟩ :=
        suffix_cons_step hμ hjob_j iqs (hsuf j (Or.inl rfl))
      have hsuf_k_tail :
          (iqs.filter (fun a ↦ decide (a.job = k))).IsSuffix (jobIndexedQuanta μ k) := by
        have hs := hsuf k (Or.inr rfl)
        simp only [List.filter_cons, hjob_j, hjk, decide_false, Bool.false_eq_true, ↓reduceIte]
          at hs
        exact hs
      have hsuf_tail : ∀ m, m = j ∨ m = k →
          (iqs.filter (fun a ↦ decide (a.job = m))).IsSuffix (jobIndexedQuanta μ m) := by
        intro m hm
        rcases hm with rfl | rfl
        · exact hsuf_j_tail
        · exact hsuf_k_tail
      have hih := ih htail_pw hmem_tail hsuf_tail
      have ha₁ : nextStartOf μ j (iq :: iqs) = iq.start := by
        simp [nextStartOf, hjob_j]
      have ha₂ : nextStartOf μ k (iq :: iqs) = nextStartOf μ k iqs :=
        nextStartOf_cons_ne μ (hjob_j ▸ hjk) iqs
      have hk_props : maxRank (μ k) (nextStartOf μ k iqs) ≤ rank (μ j) iq.len iq.start := by
        dsimp [nextStartOf]
        cases hfind : iqs.find? (fun a ↦ decide (a.job = k)) with
        | none =>
          rw [maxRank_eq_zero_of_ge_maxSupport (hμ k) le_rfl]
          exact rank_nonneg (hμ j) iq.len iq.start
        | some iq₂ =>
          have hiq₂_mem := List.mem_of_find?_eq_some hfind
          have hiq₂_job : iq₂.job = k := by
            simpa using List.find?_some hfind
          have hiq₂_in := (hmem_tail iq₂ hiq₂_mem).1
          have hiq₂_props := gippOrder_iq_props hμ hiq₂_in
          have hord := (hiq_all iq₂ hiq₂_mem).1
          rw [hiq₂_job] at hiq₂_props
          rw [hjob_j] at hiq_props
          rw [← hiq₂_props.2.2.2.2.1, ← hiq_props.2.2.2.2.2, ← hiq_props.2.2.2.2.1]
          exact hord
      rw [hjob_j] at hiq_props
      have hstep := phi_step_left (hμ j) (hμ k) hx0 hx_mono hx_cont hx_reach
        hy0 hy_mono hy_cont hy_reach hiq_props.2.1 hiq_props.2.2.1
        hiq_props.2.2.2.1 hk_props
      simp only [twoJobDelay, hjob_j, ↓reduceIte]
      rw [ha₁, ha₂]
      rw [← hstart_step] at hih
      linarith
    · obtain ⟨hsuf_k_tail, hstart_step⟩ :=
        suffix_cons_step hμ hjob_k iqs (hsuf k (Or.inr rfl))
      have hsuf_j_tail :
          (iqs.filter (fun a ↦ decide (a.job = j))).IsSuffix (jobIndexedQuanta μ j) := by
        have hs := hsuf j (Or.inl rfl)
        simp only [List.filter_cons, hjob_k, hjk.symm, decide_false, Bool.false_eq_true,
          ↓reduceIte] at hs
        exact hs
      have hsuf_tail : ∀ m, m = j ∨ m = k →
          (iqs.filter (fun a ↦ decide (a.job = m))).IsSuffix (jobIndexedQuanta μ m) := by
        intro m hm
        rcases hm with rfl | rfl
        · exact hsuf_j_tail
        · exact hsuf_k_tail
      have hih := ih htail_pw hmem_tail hsuf_tail
      have ha₂ : nextStartOf μ k (iq :: iqs) = iq.start := by
        simp [nextStartOf, hjob_k]
      have ha₁ : nextStartOf μ j (iq :: iqs) = nextStartOf μ j iqs :=
        nextStartOf_cons_ne μ (hjob_k ▸ hjk.symm) iqs
      have hj_props : maxRank (μ j) (nextStartOf μ j iqs) ≤ rank (μ k) iq.len iq.start := by
        dsimp [nextStartOf]
        cases hfind : iqs.find? (fun a ↦ decide (a.job = j)) with
        | none =>
          rw [maxRank_eq_zero_of_ge_maxSupport (hμ j) le_rfl]
          exact rank_nonneg (hμ k) iq.len iq.start
        | some iq₁ =>
          have hiq₁_mem := List.mem_of_find?_eq_some hfind
          have hiq₁_job : iq₁.job = j := by
            simpa using List.find?_some hfind
          have hiq₁_in := (hmem_tail iq₁ hiq₁_mem).1
          have hiq₁_props := gippOrder_iq_props hμ hiq₁_in
          have hord := (hiq_all iq₁ hiq₁_mem).1
          rw [hiq₁_job] at hiq₁_props
          rw [hjob_k] at hiq_props
          rw [← hiq₁_props.2.2.2.2.1, ← hiq_props.2.2.2.2.2, ← hiq_props.2.2.2.2.1]
          exact hord
      rw [hjob_k] at hiq_props
      have hstep := phi_step_left (hμ k) (hμ j) hy0 hy_mono hy_cont hy_reach
        hx0 hx_mono hx_cont hx_reach hiq_props.2.1 hiq_props.2.2.1
        hiq_props.2.2.2.1 hj_props
      rw [phi_symm (μ k) (μ j) y x, phi_symm (μ k) (μ j) y x] at hstep
      have hne_kj : iq.job ≠ j := hjob_k ▸ hjk.symm
      simp only [twoJobDelay, hne_kj, ↓reduceIte]
      rw [ha₁, ha₂]
      rw [← hstart_step] at hih
      linarith


lemma gippOrder_filter_pair_props {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m)) {j k : J} :
    let L := (gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)
    L.Pairwise (fun a b ↦ b.qRank ≤ a.qRank ∧ (a.job = b.job → a.idx < b.idx)) ∧
      (∀ iq ∈ L, iq ∈ gippOrder μ ∧ (iq.job = j ∨ iq.job = k)) ∧
      (∀ m, m = j ∨ m = k →
        (L.filter (fun iq ↦ decide (iq.job = m))).IsSuffix (jobIndexedQuanta μ m)) := by
  classical
  dsimp only
  refine ⟨(gippOrder_sorted hμ).filter _, fun iq hiq ↦ ?_, fun m hm ↦ ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hiq
    exact hiq
  · have hfilt_eq :
        (((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)).filter
          fun iq ↦ decide (iq.job = m)) = jobIndexedQuanta μ m := by
      have hcomp :
          (((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)).filter
            fun iq ↦ decide (iq.job = m)) =
          (gippOrder μ).filter fun iq ↦ decide (iq.job = m) := by
        rw [List.filter_filter]
        refine List.filter_congr fun iq _ ↦ ?_
        by_cases him : iq.job = m
        · rcases hm with rfl | rfl <;> simp [him]
        · simp [him]
      rw [hcomp]
      have hperm : ((gippOrder μ).filter fun iq ↦ decide (iq.job = m)).Perm
          (jobIndexedQuanta μ m) := by
        rw [List.perm_ext_iff_of_nodup ((gippOrder_nodup μ).filter _) _]
        · intro iq
          simp only [List.mem_filter, decide_eq_true_eq, mem_gippOrder_iff]
          refine ⟨fun ⟨h1, h2⟩ ↦ h2 ▸ h1, fun h1 ↦ ?_⟩
          have hjob : iq.job = m := by
            simp only [jobIndexedQuanta_def, List.mem_mapIdx] at h1
            rcases h1 with ⟨_, _, rfl⟩
            rfl
          exact ⟨hjob ▸ h1, hjob⟩
        · simp only [jobIndexedQuanta_def]
          rw [List.nodup_iff_injective_get]
          intro ⟨a, ha⟩ ⟨b, hb⟩ heq
          simp only [List.get_eq_getElem, List.getElem_mapIdx] at heq
          ext
          exact congrArg IndexedQuantum.idx heq
      have hsorted1 : ((gippOrder μ).filter fun iq ↦ decide (iq.job = m)).Pairwise
          (fun a b ↦ a.idx < b.idx) := by
        refine ((gippOrder_sorted hμ).filter _).imp_of_mem ?_
        intro a b ha hb hab
        simp only [List.mem_filter, decide_eq_true_eq] at ha hb
        exact hab.2 (ha.2.trans hb.2.symm)
      have hsorted2 : (jobIndexedQuanta μ m).Pairwise (fun a b ↦ a.idx < b.idx) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [jobIndexedQuanta_def, List.getElem_mapIdx]
        exact hab
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (Nat.lt_asymm h1 h2))
        hsorted1 hsorted2
    rw [hfilt_eq]


lemma nextStartOf_filter_pair_eq_zero {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ r, IsFiniteSupportNonnegDist (μ r)) {j k m : J}
    (hm : m = j ∨ m = k) :
    nextStartOf μ m ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) = 0 := by
  dsimp [nextStartOf]
  rw [find?_eq_head?_filter]
  have hcomp :
      (((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)).filter
        fun iq ↦ decide (iq.job = m)) =
      (gippOrder μ).filter fun iq ↦ decide (iq.job = m) := by
    rw [List.filter_filter]
    refine List.filter_congr fun iq _ ↦ ?_
    by_cases him : iq.job = m
    · rcases hm with rfl | rfl <;> simp [him]
    · simp [him]
  have hperm : ((gippOrder μ).filter fun iq ↦ decide (iq.job = m)).Perm
      (jobIndexedQuanta μ m) := by
    rw [List.perm_ext_iff_of_nodup ((gippOrder_nodup μ).filter _) _]
    · intro iq
      simp only [List.mem_filter, decide_eq_true_eq, mem_gippOrder_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ h2 ▸ h1, fun h1 ↦ ?_⟩
      have hjob : iq.job = m := by
        simp only [jobIndexedQuanta_def, List.mem_mapIdx] at h1
        rcases h1 with ⟨_, _, rfl⟩
        rfl
      exact ⟨hjob ▸ h1, hjob⟩
    · simp only [jobIndexedQuanta_def]
      rw [List.nodup_iff_injective_get]
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq
      simp only [List.get_eq_getElem, List.getElem_mapIdx] at heq
      ext
      exact congrArg IndexedQuantum.idx heq
  have hsorted1 : ((gippOrder μ).filter fun iq ↦ decide (iq.job = m)).Pairwise
      (fun a b ↦ a.idx < b.idx) := by
    refine ((gippOrder_sorted hμ).filter _).imp_of_mem ?_
    intro a b ha hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact hab.2 (ha.2.trans hb.2.symm)
  have hsorted2 : (jobIndexedQuanta μ m).Pairwise (fun a b ↦ a.idx < b.idx) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [jobIndexedQuanta_def, List.getElem_mapIdx]
    exact hab
  have hfilt_eq :
      (((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)).filter
        fun iq ↦ decide (iq.job = m)) = jobIndexedQuanta μ m := by
    rw [hcomp]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (Nat.lt_asymm h1 h2))
      hsorted1 hsorted2
  rw [hfilt_eq]
  cases hjq : jobIndexedQuanta μ m with
  | nil =>
    have hlen : (jobQuantumPairs (μ m)).length = 0 := by
      have h1 := congrArg List.length hjq
      simpa [jobIndexedQuanta_def] using h1
    have hnil : jobQuantumPairs (μ m) = [] := List.eq_nil_of_length_eq_zero hlen
    have hsum := (jobQuantumPairs_support_and_complete (hμ m)).2
    rw [hnil] at hsum
    simpa using hsum.symm
  | cons iq _ =>
    have hpos : 0 < (jobQuantumPairs (μ m)).length := by
      have h1 := congrArg List.length hjq
      simp only [jobIndexedQuanta_def, List.length_mapIdx, List.length_cons] at h1
      omega
    have heq0 : iq = (jobIndexedQuanta μ m)[0]'(by simp [jobIndexedQuanta_def, hpos]) := by
      simp [hjq]
    simp only [List.head?_cons]
    simp only [heq0, jobIndexedQuanta_def, List.getElem_mapIdx]
    exact jobQuantumPairs_start_eq_sum (hμ m) 0 hpos

end Papers.arxiv_2504_10743
