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

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2504_10743.NonanticipatorySchedule

/-!
# Gittins Index, Finite-Support Quanta, and Gittins Order

This module formalizes Section 3 (`Gittins Preliminaries`) of `arXiv:2504.10743v1`:
the conditional investment and rank functions of a quantum, attainment of maximum rank at
support points (`prop: gittins_support`), Weiss's prefix monotonicity lemma on maximum rank,
recursive construction of job quanta (`eq: quanta-length`), the Gittins order and reformulated
Gittins Index Priority Policy (`alg: gittins-reformulated`), equivalence with the instantaneous
maximum-rank characterization (`alg: gittins`), and the disjointified prefix blocks `H(j, i)` and
`H'(j, i)` (`eq: disjointified-quanta-prefixes`).

## Main declarations

- `investment` and `rank`: conditional investment `I_μ(q, y)` (`eq: investment-fn`) and rank
  `R_μ(q, y)`.
- `exists_atom_max_rank` and `maxRank`: support-point attainment of `sup_{q ≥ 0} R_μ(q, y)`.
- `weiss_rank_monotone` and `maxRank_le_maxRank_add`: Weiss's prefix monotonicity inequality for
  rank-maximizing quanta (`alg: gittins` ↔ `alg: gittins-reformulated`).
- `jobQuantumPairs`, `numQuanta`, and `jobQuantumPairs_support_and_complete`:
  recursive Gittins quanta (`eq: quanta-length`) and proof of Lemma `prop: gittins_support`.
- `IndexedQuantum`, `gippOrder`, `gippQuanta`, and `gippPolicy`: the Gittins order and
  reformulated Gittins policy (`alg: gittins-reformulated`), plus instantaneous argmax optimality
  `gippOrder_instantaneous_argmax` (`alg: gittins`).
- `gippPrefix`, `gippBlock`, and `mem_gippBlock_job_eq_iff` (`eq: disjointified-quanta-prefixes`):
  disjointified Gittins order prefixes `H(j, i)` and `H'(j, i)`.

## Source correspondence

Corresponds to `arxiv-main.tex` (`arXiv:2504.10743v1`), Section 3:

- `\label{eq: investment-fn}` and `R_j(q, y)`: `investment`, `rank`.
- `\label{prop: gittins_support}` and `\label{eq: quanta-length}`: `exists_atom_max_rank`,
  `jobQuantumPairs`, `jobQuantumPairs_support_and_complete`.
- `\label{alg: gittins}` and `\label{alg: gittins-reformulated}`: `gippOrder`, `gippQuanta`,
  `gippPolicy`, `weiss_rank_monotone`, `maxRank_le_maxRank_add`,
  `gippOrder_instantaneous_argmax`.
- `\label{eq: disjointified-quanta-prefixes}`: `gippPrefix`, `gippBlock`,
  `flatMap_gippBlock_eq_gippPrefix`, `mem_gippBlock_job_eq_iff`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set ENNReal

namespace Papers.arxiv_2504_10743

/-! ### Investment and rank functions (`eq: investment-fn`) -/

/-- Unconditional numerator `𝔼[min(P - y, q) · 1_{P > y}]` of the investment function. -/
@[expose]
def workGain (μ : Measure ℝ) (q y : ℝ) : ℝ :=
  ∫ x in Ioi y, min (x - y) q ∂μ

/-- Conditional investment `I_μ(q, y) := 𝔼[min(P - y, q) | P > y]` (`eq: investment-fn`), defined
via `ProbabilityTheory.cond μ (Ioi y)`. Equals `0` when `ℙ(P > y) = 0`. -/
@[expose]
def investment (μ : Measure ℝ) (q y : ℝ) : ℝ :=
  ∫ x, min (x - y) q ∂(μ[|Ioi y])

lemma investment_def (μ : Measure ℝ) (q y : ℝ) :
    investment μ q y = ∫ x, min (x - y) q ∂(μ[|Ioi y]) := rfl

/-- Conditional completion probability `ℙ(P - y ≤ q | P > y)` during quantum `q` at attained
processing time `y`. -/
@[expose]
def condFinishProb (μ : Measure ℝ) (q y : ℝ) : ℝ :=
  (μ[|Ioi y]).real {x : ℝ | x - y ≤ q}

/-- Rank `R_μ(q, y) := ℙ(P - y ≤ q | P > y) / I_μ(q, y)` of a quantum of length `q` at attained
processing time `y`. -/
@[expose]
def rank (μ : Measure ℝ) (q y : ℝ) : ℝ :=
  condFinishProb μ q y / investment μ q y

lemma rank_def (μ : Measure ℝ) (q y : ℝ) :
    rank μ q y = condFinishProb μ q y / investment μ q y := rfl

lemma investment_eq_div {μ : Measure ℝ} (q y : ℝ) :
    investment μ q y = workGain μ q y / μ.real (Ioi y) := by
  rw [investment, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, workGain,
    measureReal_def, ENNReal.toReal_inv, div_eq_inv_mul]

lemma mul_investment_eq_workGain {μ : Measure ℝ} [IsFiniteMeasure μ] (q y : ℝ) :
    μ.real (Ioi y) * investment μ q y = workGain μ q y := by
  rw [investment_eq_div]
  by_cases h0 : μ.real (Ioi y) = 0
  · have hμ0 : μ (Ioi y) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top μ (Ioi y))
    simp [h0, workGain, Measure.restrict_eq_zero.mpr hμ0]
  · exact mul_div_cancel₀ _ h0

lemma condFinishProb_eq_div {μ : Measure ℝ} (q y : ℝ) :
    condFinishProb μ q y = μ.real (Ioc y (y + q)) / μ.real (Ioi y) := by
  have hinter : Ioi y ∩ {x : ℝ | x - y ≤ q} = Ioc y (y + q) := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [condFinishProb, measureReal_def, ProbabilityTheory.cond_apply measurableSet_Ioi, hinter,
    ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def, measureReal_def, div_eq_inv_mul]

lemma workGain_eq_sum_atoms {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) (q y : ℝ) :
    workGain μ q y = ∑ x ∈ (atoms μ).filter (· > y), μ.real {x} * min (x - y) q := by
  have heq : workGain μ q y = ∫ x, (Ioi y).indicator (fun x ↦ min (x - y) q) x ∂μ :=
    (integral_indicator measurableSet_Ioi).symm
  rw [heq, integral_eq_sum_atoms h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxy : y < x
  · have hmem : x ∈ Ioi y := hxy
    rw [Set.indicator_of_mem hmem]
    simp [hxy]
  · have hnot : x ∉ Ioi y := hxy
    rw [Set.indicator_of_notMem hnot, mul_zero]
    simp [hxy]

lemma measureReal_Ioc_eq_sum_atoms {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) (a b : ℝ) :
    μ.real (Ioc a b) = ∑ x ∈ (atoms μ).filter (fun x ↦ a < x ∧ x ≤ b), μ.real {x} := by
  rw [measureReal_eq_sum_atoms h (Ioc a b), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : a < x ∧ x ≤ b
  · have hmem : x ∈ Ioc a b := hx
    rw [Set.indicator_of_mem hmem]
    simp [hx]
  · have hnot : x ∉ Ioc a b := hx
    rw [Set.indicator_of_notMem hnot]
    simp [hx]

lemma measureReal_Ioi_eq_sum_atoms {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) (y : ℝ) :
    μ.real (Ioi y) = ∑ x ∈ (atoms μ).filter (· > y), μ.real {x} := by
  rw [measureReal_eq_sum_atoms h (Ioi y), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : y < x
  · have hmem : x ∈ Ioi y := hx
    rw [Set.indicator_of_mem hmem]
    simp [hx]
  · have hnot : x ∉ Ioi y := hx
    rw [Set.indicator_of_notMem hnot]
    simp [hx]

lemma workGain_pos_of_pos {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {q y : ℝ}
    (hq : 0 < q) (hy : 0 < μ.real (Ioi y)) : 0 < workGain μ q y := by
  rw [measureReal_Ioi_eq_sum_atoms h] at hy
  have hne : ((atoms μ).filter (· > y)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hy
  rcases hne with ⟨x₀, hx₀⟩
  rw [Finset.mem_filter] at hx₀
  rw [workGain_eq_sum_atoms h]
  refine Finset.sum_pos' (fun x hx ↦ ?_) ⟨x₀, Finset.mem_filter.mpr hx₀, ?_⟩
  · have hxy : y < x := (Finset.mem_filter.mp hx).2
    exact mul_nonneg measureReal_nonneg (le_min (by linarith) hq.le)
  · exact mul_pos ((mem_atoms_iff_real h).mp hx₀.1) (lt_min (by linarith [hx₀.2]) hq)

lemma investment_nonneg {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {q : ℝ} (hq : 0 ≤ q)
    (y : ℝ) : 0 ≤ investment μ q y := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rw [investment_eq_div]
  refine div_nonneg ?_ measureReal_nonneg
  rw [workGain_eq_sum_atoms h]
  exact Finset.sum_nonneg fun x hx ↦
    mul_nonneg measureReal_nonneg (le_min (by linarith [(Finset.mem_filter.mp hx).2]) hq)

lemma investment_pos {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {q y : ℝ}
    (hq : 0 < q) (hy : 0 < μ.real (Ioi y)) : 0 < investment μ q y := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rw [investment_eq_div]
  exact div_pos (workGain_pos_of_pos h hq hy) hy

lemma rank_eq_workGain_ratio {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) (q y : ℝ) :
    rank μ q y = μ.real (Ioc y (y + q)) / workGain μ q y := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rw [rank, condFinishProb_eq_div, investment_eq_div]
  by_cases hy : μ.real (Ioi y) = 0
  · have hμ0 : μ (Ioi y) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hy
      exact hy.resolve_right (measure_ne_top μ (Ioi y))
    have hIoc0 : μ.real (Ioc y (y + q)) = 0 := by
      rw [measureReal_def, measure_mono_null Ioc_subset_Ioi_self hμ0, ENNReal.toReal_zero]
    have hwg0 : workGain μ q y = 0 := by
      simp [workGain, Measure.restrict_eq_zero.mpr hμ0]
    simp [hy, hIoc0, hwg0]
  · exact div_div_div_cancel_right₀ hy _ _

lemma rank_nonpos_of_nonpos {μ : Measure ℝ} {q : ℝ} (hq : q ≤ 0) (y : ℝ) :
    rank μ q y = 0 := by
  have hempty : Ioc y (y + q) = ∅ := Ioc_eq_empty (by linarith)
  rw [rank, condFinishProb_eq_div, hempty, measureReal_empty, zero_div, zero_div]

lemma rank_nonneg {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) (q y : ℝ) :
    0 ≤ rank μ q y := by
  by_cases hq : q ≤ 0
  · rw [rank_nonpos_of_nonpos hq]
  · push Not at hq
    rw [rank_eq_workGain_ratio h]
    refine div_nonneg measureReal_nonneg ?_
    rw [workGain_eq_sum_atoms h]
    exact Finset.sum_nonneg fun x hx ↦
      mul_nonneg measureReal_nonneg (le_min (by linarith [(Finset.mem_filter.mp hx).2]) hq.le)

lemma rank_eq_zero_of_measureReal_Ioi_eq_zero {μ : Measure ℝ} {y : ℝ}
    (hy : μ.real (Ioi y) = 0) (q : ℝ) : rank μ q y = 0 := by
  rw [rank, condFinishProb_eq_div, hy]
  simp

/-! ### Support-point attainment (`prop: gittins_support`) and Weiss monotonicity -/

/-- Rounding any quantum `q ≥ 0` down to the largest atom `p ∈ atoms μ` in `(y, y + q]` does not
decrease `rank μ · y` (core step in the proof of Lemma `prop: gittins_support`). -/
lemma exists_atom_ge_rank {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {y q : ℝ}
    (hpos : 0 < rank μ q y) :
    ∃ p ∈ (atoms μ).filter (· > y), p ≤ y + q ∧ rank μ q y ≤ rank μ (p - y) y := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hIoc_pos : 0 < μ.real (Ioc y (y + q)) := by
    by_contra hle
    push Not at hle
    have h0 : μ.real (Ioc y (y + q)) = 0 := le_antisymm hle measureReal_nonneg
    rw [rank_eq_workGain_ratio h, h0, zero_div] at hpos
    exact lt_irrefl 0 hpos
  let S := (atoms μ).filter (fun x ↦ y < x ∧ x ≤ y + q)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := measureReal_Ioc_eq_sum_atoms h y (y + q)
    change μ.real (Ioc y (y + q)) = ∑ x ∈ S, μ.real {x} at h0
    rw [hemp, Finset.sum_empty] at h0
    linarith
  let p := S.max' hS_ne
  have hp_mem : p ∈ S := Finset.max'_mem S hS_ne
  have hp_atoms : p ∈ atoms μ := (Finset.mem_filter.mp hp_mem).1
  have hp_gt : y < p := (Finset.mem_filter.mp hp_mem).2.1
  have hp_le : p ≤ y + q := (Finset.mem_filter.mp hp_mem).2.2
  refine ⟨p, Finset.mem_filter.mpr ⟨hp_atoms, hp_gt⟩, hp_le, ?_⟩
  have hnum_eq : μ.real (Ioc y (y + (p - y))) = μ.real (Ioc y (y + q)) := by
    have hpy : y + (p - y) = p := by ring
    rw [hpy, measureReal_Ioc_eq_sum_atoms h y p, measureReal_Ioc_eq_sum_atoms h y (y + q)]
    refine congrArg (fun T ↦ ∑ x ∈ T, μ.real {x}) ?_
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx1, hx2, hx3⟩
      exact ⟨hx1, hx2, hx3.trans hp_le⟩
    · rintro ⟨hx1, hx2, hx3⟩
      exact ⟨hx1, hx2, Finset.le_max' S x (Finset.mem_filter.mpr ⟨hx1, hx2, hx3⟩)⟩
  have hwg_le : workGain μ (p - y) y ≤ workGain μ q y := by
    rw [workGain_eq_sum_atoms h, workGain_eq_sum_atoms h]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    exact min_le_min_left _ (by linarith)
  have hy_pos : 0 < μ.real (Ioi y) := by
    have hsub : Ioc y (y + q) ⊆ Ioi y := Ioc_subset_Ioi_self
    have hle := measureReal_mono hsub (measure_ne_top μ (Ioi y))
    linarith
  have hwg_p_pos : 0 < workGain μ (p - y) y := workGain_pos_of_pos h (by linarith) hy_pos
  rw [rank_eq_workGain_ratio h, rank_eq_workGain_ratio h, hnum_eq]
  exact div_le_div_of_nonneg_left measureReal_nonneg hwg_p_pos hwg_le

/-- When `ℙ(P > y) > 0`, there exists a support atom `p > y` such that `q* = p - y > 0` maximizes
`rank μ q y` over all `q ≥ 0`. -/
theorem exists_atom_max_rank {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {y : ℝ}
    (hy : 0 < μ.real (Ioi y)) :
    ∃ p ∈ (atoms μ).filter (· > y),
      0 < rank μ (p - y) y ∧ ∀ q ≥ 0, rank μ q y ≤ rank μ (p - y) y := by
  let A := (atoms μ).filter (· > y)
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := measureReal_Ioi_eq_sum_atoms h y
    change μ.real (Ioi y) = ∑ x ∈ A, μ.real {x} at h0
    rw [hemp, Finset.sum_empty] at h0
    linarith
  obtain ⟨p, hpA, hp_max⟩ := A.exists_max_image (fun p ↦ rank μ (p - y) y) hA_ne
  have hp_pos : 0 < rank μ (p - y) y := by
    have hp0 := A.min'_mem hA_ne
    have hp0_atoms : A.min' hA_ne ∈ atoms μ := (Finset.mem_filter.mp hp0).1
    have hp0_gt : y < A.min' hA_ne := (Finset.mem_filter.mp hp0).2
    have hr0_pos : 0 < rank μ (A.min' hA_ne - y) y := by
      rw [rank_eq_workGain_ratio h]
      refine div_pos ?_ (workGain_pos_of_pos h (by linarith) hy)
      have hpy : y + (A.min' hA_ne - y) = A.min' hA_ne := by ring
      rw [hpy, measureReal_Ioc_eq_sum_atoms h]
      refine Finset.sum_pos' (fun _ _ ↦ measureReal_nonneg)
        ⟨A.min' hA_ne, Finset.mem_filter.mpr ⟨hp0_atoms, hp0_gt, le_rfl⟩,
          (mem_atoms_iff_real h).mp hp0_atoms⟩
    exact lt_of_lt_of_le hr0_pos (hp_max (A.min' hA_ne) hp0)
  refine ⟨p, hpA, hp_pos, fun q _ ↦ ?_⟩
  by_cases hq_pos : 0 < rank μ q y
  · obtain ⟨p', hp'A, _, hle⟩ := exists_atom_ge_rank h hq_pos
    exact hle.trans (hp_max p' hp'A)
  · linarith

private lemma filter_max_rank_nonempty {μ : Measure ℝ} {y : ℝ}
    (hA : ((atoms μ).filter (· > y)).Nonempty) :
    let A := (atoms μ).filter (· > y)
    let rmax := (A.image (fun p ↦ rank μ (p - y) y)).max' (hA.image _)
    (A.filter (fun p ↦ rank μ (p - y) y = rmax)).Nonempty := by
  dsimp only
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp
    (Finset.max'_mem (((atoms μ).filter (· > y)).image (fun p ↦ rank μ (p - y) y)) (hA.image _))
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, heq⟩⟩

/-- Canonical support-point target `p ∈ atoms μ` with `p > y` maximizing `rank μ (p - y) y`, chosen
largest among rank-maximizing atoms so that ties advance as far as possible. -/
def optTargetAtom (μ : Measure ℝ) (y : ℝ) : ℝ :=
  if hA : ((atoms μ).filter (· > y)).Nonempty then
    let A := (atoms μ).filter (· > y)
    let rmax := (A.image (fun p ↦ rank μ (p - y) y)).max' (hA.image _)
    (A.filter (fun p ↦ rank μ (p - y) y = rmax)).max' (filter_max_rank_nonempty hA)
  else y

lemma optTargetAtom_mem_and_max {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {y : ℝ}
    (hy : 0 < μ.real (Ioi y)) :
    optTargetAtom μ y ∈ (atoms μ).filter (· > y) ∧
      (∀ q ≥ 0, rank μ q y ≤ rank μ (optTargetAtom μ y - y) y) ∧
      (∀ p ∈ (atoms μ).filter (· > y),
        rank μ (p - y) y = rank μ (optTargetAtom μ y - y) y → p ≤ optTargetAtom μ y) := by
  have hA : ((atoms μ).filter (· > y)).Nonempty := by
    obtain ⟨p, hp, _⟩ := exists_atom_max_rank h hy
    exact ⟨p, hp⟩
  have hdef : optTargetAtom μ y =
      (((atoms μ).filter (· > y)).filter
        (fun p ↦ rank μ (p - y) y =
          (((atoms μ).filter (· > y)).image (fun p ↦ rank μ (p - y) y)).max'
            (hA.image _))).max' (filter_max_rank_nonempty hA) := by
    rw [optTargetAtom]
    simp only [hA, ↓reduceDIte]
  rw [hdef]
  set A := (atoms μ).filter (· > y)
  set f : ℝ → ℝ := fun p ↦ rank μ (p - y) y
  set rmax := (A.image f).max' (hA.image f)
  set M := A.filter (fun p ↦ f p = rmax)
  have hM : M.Nonempty := filter_max_rank_nonempty hA
  have hmemM : M.max' hM ∈ M := Finset.max'_mem M hM
  have hmemA : M.max' hM ∈ A := (Finset.mem_filter.mp hmemM).1
  have hrank_eq : rank μ (M.max' hM - y) y = rmax := (Finset.mem_filter.mp hmemM).2
  refine ⟨hmemA, ?_, ?_⟩
  · intro q hq
    obtain ⟨p₀, hp₀A, _, hp₀_max⟩ := exists_atom_max_rank h hy
    have hp₀_le : f p₀ ≤ rmax :=
      Finset.le_max' (A.image f) (f p₀) (Finset.mem_image_of_mem f hp₀A)
    rw [hrank_eq]
    exact (hp₀_max q hq).trans hp₀_le
  · intro p hpA hpeq
    rw [hrank_eq] at hpeq
    exact Finset.le_max' M p (Finset.mem_filter.mpr ⟨hpA, hpeq⟩)

/-- Canonical Gittins index (maximum rank) `max_{q ≥ 0} R_μ(q, y)` at attained processing time `y`
(`0` when `ℙ(P > y) = 0`). -/
@[expose]
def maxRank (μ : Measure ℝ) (y : ℝ) : ℝ :=
  rank μ (optTargetAtom μ y - y) y

lemma rank_le_maxRank {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) (y : ℝ)
    {q : ℝ} (hq : 0 ≤ q) :
    rank μ q y ≤ maxRank μ y := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  by_cases hy : 0 < μ.real (Ioi y)
  · exact (optTargetAtom_mem_and_max h hy).2.1 q hq
  · have hy0 : μ.real (Ioi y) = 0 := le_antisymm (not_lt.mp hy) measureReal_nonneg
    simp [maxRank, rank_eq_zero_of_measureReal_Ioi_eq_zero hy0]

lemma maxRank_nonneg {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) (y : ℝ) :
    0 ≤ maxRank μ y :=
  (rank_nonneg h 0 y).trans (rank_le_maxRank h y le_rfl)

lemma maxRank_pos {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {y : ℝ}
    (hy : 0 < μ.real (Ioi y)) : 0 < maxRank μ y := by
  obtain ⟨p, hp, hp_pos, _⟩ := exists_atom_max_rank h hy
  have hp_gt : y < p := (Finset.mem_filter.mp hp).2
  exact lt_of_lt_of_le hp_pos (rank_le_maxRank h y (by linarith))

lemma maxRank_eq_zero_of_ge_maxSupport {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {y : ℝ}
    (hy : maxSupport μ ≤ y) : maxRank μ y = 0 := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hy0 : μ.real (Ioi y) = 0 := by
    have hsub : Ioi y ⊆ Ioi (maxSupport μ) := Ioi_subset_Ioi hy
    have hle := measureReal_mono hsub (measure_ne_top μ (Ioi (maxSupport μ)))
    linarith [measureReal_Ioi_maxSupport h, @measureReal_nonneg ℝ _ μ (Ioi y)]
  exact rank_eq_zero_of_measureReal_Ioi_eq_zero hy0 _

/-- Decomposition identity for `workGain` across an intermediate processing amount `0 ≤ ζ ≤ q`. -/
lemma workGain_split {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) (y : ℝ) {ζ q : ℝ}
    (hζ0 : 0 ≤ ζ) (hζq : ζ ≤ q) :
    workGain μ q y = workGain μ ζ y + workGain μ (q - ζ) (y + ζ) := by
  rw [workGain_eq_sum_atoms h q y, workGain_eq_sum_atoms h ζ y,
    workGain_eq_sum_atoms h (q - ζ) (y + ζ)]
  have hrew : ∑ x ∈ (atoms μ).filter (· > y + ζ), μ.real {x} * min (x - (y + ζ)) (q - ζ) =
      ∑ x ∈ (atoms μ).filter (· > y),
        if y + ζ < x then μ.real {x} * min (x - (y + ζ)) (q - ζ) else 0 := by
    rw [← Finset.sum_filter]
    refine congrArg (fun S ↦ ∑ x ∈ S, μ.real {x} * min (x - (y + ζ)) (q - ζ)) ?_
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨hx1, by linarith⟩, hx2⟩
    · rintro ⟨⟨hx1, _⟩, hx2⟩
      exact ⟨hx1, hx2⟩
  rw [hrew, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hgt : y + ζ < x
  · simp only [hgt, ↓reduceIte, min_eq_right (by linarith : ζ ≤ x - y)]
    rcases le_total (x - y) q with h1 | h1
    · rw [min_eq_left h1, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h1, min_eq_right (by linarith)]
      ring
  · simp only [hgt, ↓reduceIte, add_zero]
    push Not at hgt
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]

/-- Weiss's monotonicity property inside a rank-maximizing quantum (`arxiv-main.tex:557-559`):
if `q*` maximizes `R_μ(q, y)` and `0 < ζ < q*`, then `R_μ(q* - ζ, y + ζ) ≥ R_μ(q*, y)`
(assuming `ℙ(P > y + ζ) > 0`). -/
theorem weiss_rank_monotone {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {y qStar ζ : ℝ}
    (hqStar : 0 < qStar) (hmax : ∀ q ≥ 0, rank μ q y ≤ rank μ qStar y)
    (hζ0 : 0 < ζ) (hζq : ζ < qStar) (hrem : 0 < μ.real (Ioi (y + ζ))) :
    rank μ qStar y ≤ rank μ (qStar - ζ) (y + ζ) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hy_pos : 0 < μ.real (Ioi y) := by
    have hsub : Ioi (y + ζ) ⊆ Ioi y := Ioi_subset_Ioi (by linarith)
    have hle := measureReal_mono hsub (measure_ne_top μ (Ioi y))
    linarith
  have hwg_star : 0 < workGain μ qStar y := workGain_pos_of_pos h hqStar hy_pos
  have hwg_zeta : 0 < workGain μ ζ y := workGain_pos_of_pos h hζ0 hy_pos
  have hwg_rem : 0 < workGain μ (qStar - ζ) (y + ζ) :=
    workGain_pos_of_pos h (by linarith) hrem
  have hIoc_split : μ.real (Ioc y (y + qStar)) =
      μ.real (Ioc y (y + ζ)) + μ.real (Ioc (y + ζ) (y + ζ + (qStar - ζ))) := by
    have heq : y + ζ + (qStar - ζ) = y + qStar := by ring
    rw [heq]
    have hunion : Ioc y (y + ζ) ∪ Ioc (y + ζ) (y + qStar) = Ioc y (y + qStar) :=
      Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
    have hdisj : Disjoint (Ioc y (y + ζ)) (Ioc (y + ζ) (y + qStar)) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    rw [← hunion, measureReal_union hdisj measurableSet_Ioc]
  have hwg_eq : workGain μ qStar y = workGain μ ζ y + workGain μ (qStar - ζ) (y + ζ) :=
    workGain_split h y hζ0.le hζq.le
  have hzeta_le : rank μ ζ y ≤ rank μ qStar y := hmax ζ hζ0.le
  rw [rank_eq_workGain_ratio h ζ y, rank_eq_workGain_ratio h qStar y] at hzeta_le
  have hcross1 : μ.real (Ioc y (y + ζ)) * workGain μ qStar y ≤
      μ.real (Ioc y (y + qStar)) * workGain μ ζ y :=
    (div_le_div_iff₀ hwg_zeta hwg_star).mp hzeta_le
  rw [rank_eq_workGain_ratio h qStar y, rank_eq_workGain_ratio h (qStar - ζ) (y + ζ),
    div_le_div_iff₀ hwg_star hwg_rem]
  calc
    μ.real (Ioc y (y + qStar)) * workGain μ (qStar - ζ) (y + ζ)
      = μ.real (Ioc y (y + qStar)) * (workGain μ qStar y - workGain μ ζ y) := by
        rw [hwg_eq]; ring
    _ = μ.real (Ioc y (y + qStar)) * workGain μ qStar y -
          μ.real (Ioc y (y + qStar)) * workGain μ ζ y := by ring
    _ ≤ μ.real (Ioc y (y + qStar)) * workGain μ qStar y -
          μ.real (Ioc y (y + ζ)) * workGain μ qStar y := by linarith
    _ = μ.real (Ioc (y + ζ) (y + ζ + (qStar - ζ))) * workGain μ qStar y := by
        rw [hIoc_split]; ring

/-- Inside the canonical rank-maximizing quantum `q* = optTargetAtom μ y - y`, the prevailing
Gittins index `maxRank μ (y + ζ)` is at least `maxRank μ y` (`arxiv-main.tex:558`). -/
theorem maxRank_le_maxRank_add {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {y ζ : ℝ}
    (hy : 0 < μ.real (Ioi y)) (hζ0 : 0 < ζ) (hζq : ζ < optTargetAtom μ y - y) :
    maxRank μ y ≤ maxRank μ (y + ζ) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  obtain ⟨hmem, hmax, _⟩ := optTargetAtom_mem_and_max h hy
  have hp_atoms : optTargetAtom μ y ∈ atoms μ := (Finset.mem_filter.mp hmem).1
  have hp_gt : y < optTargetAtom μ y := (Finset.mem_filter.mp hmem).2
  have hrem : 0 < μ.real (Ioi (y + ζ)) := by
    have hmem_Ioi : optTargetAtom μ y ∈ Ioi (y + ζ) := by
      simp only [mem_Ioi]; linarith
    have hle := measureReal_mono (Set.singleton_subset_iff.mpr hmem_Ioi)
      (measure_ne_top μ (Ioi (y + ζ)))
    linarith [(mem_atoms_iff_real h).mp hp_atoms]
  exact (weiss_rank_monotone h (by linarith) hmax hζ0 hζq hrem).trans
    (rank_le_maxRank h (y + ζ) (by linarith))

/-- Across successive canonical Gittins quanta (`y' = optTargetAtom μ y`), the Gittins index
strictly decreases (`maxRank μ (optTargetAtom μ y) < maxRank μ y`) whenever `ℙ(P > y') > 0`. -/
theorem maxRank_optTargetAtom_lt {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) {y : ℝ}
    (hy : 0 < μ.real (Ioi y)) (hy' : 0 < μ.real (Ioi (optTargetAtom μ y))) :
    maxRank μ (optTargetAtom μ y) < maxRank μ y := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  set p := optTargetAtom μ y
  set p' := optTargetAtom μ p
  obtain ⟨hp_mem, hp_max, hp_tie⟩ := optTargetAtom_mem_and_max h hy
  obtain ⟨hp'_mem, _, _⟩ := optTargetAtom_mem_and_max h hy'
  have hp_gt : y < p := (Finset.mem_filter.mp hp_mem).2
  have hp'_atoms : p' ∈ atoms μ := (Finset.mem_filter.mp hp'_mem).1
  have hp'_gt : p < p' := (Finset.mem_filter.mp hp'_mem).2
  have hwg_p : 0 < workGain μ (p - y) y := workGain_pos_of_pos h (by linarith) hy
  have hwg_p' : 0 < workGain μ (p' - p) p := workGain_pos_of_pos h (by linarith) hy'
  have hwg_tot : 0 < workGain μ (p' - y) y := workGain_pos_of_pos h (by linarith) hy
  have hsplit_wg : workGain μ (p' - y) y = workGain μ (p - y) y + workGain μ (p' - p) p := by
    have h0 : 0 ≤ p - y := by linarith
    have hle : p - y ≤ p' - y := by linarith
    have heq := workGain_split h y h0 hle
    have h1 : (p' - y) - (p - y) = p' - p := by ring
    have h2 : y + (p - y) = p := by ring
    rwa [h1, h2] at heq
  have hsplit_Ioc : μ.real (Ioc y (y + (p' - y))) =
      μ.real (Ioc y (y + (p - y))) + μ.real (Ioc p (p + (p' - p))) := by
    have h1 : y + (p' - y) = p' := by ring
    have h2 : y + (p - y) = p := by ring
    have h3 : p + (p' - p) = p' := by ring
    rw [h1, h2, h3]
    have hunion : Ioc y p ∪ Ioc p p' = Ioc y p' :=
      Ioc_union_Ioc_eq_Ioc hp_gt.le hp'_gt.le
    have hdisj : Disjoint (Ioc y p) (Ioc p p') := Ioc_disjoint_Ioc_of_le le_rfl
    rw [← hunion, measureReal_union hdisj measurableSet_Ioc]
  have hp'_le_p : rank μ (p' - y) y ≤ rank μ (p - y) y := hp_max (p' - y) (by linarith)
  have hp'_ne_p : rank μ (p' - y) y ≠ rank μ (p - y) y := by
    intro heq
    have hle := hp_tie p' (Finset.mem_filter.mpr ⟨hp'_atoms, hp_gt.trans hp'_gt⟩) heq
    linarith
  have hp'_lt_p : rank μ (p' - y) y < rank μ (p - y) y := lt_of_le_of_ne hp'_le_p hp'_ne_p
  rw [rank_eq_workGain_ratio h (p' - y) y, rank_eq_workGain_ratio h (p - y) y,
    div_lt_div_iff₀ hwg_tot hwg_p] at hp'_lt_p
  change rank μ (p' - p) p < rank μ (p - y) y
  rw [rank_eq_workGain_ratio h (p' - p) p, rank_eq_workGain_ratio h (p - y) y,
    div_lt_div_iff₀ hwg_p' hwg_p]
  calc
    μ.real (Ioc p (p + (p' - p))) * workGain μ (p - y) y
      = (μ.real (Ioc y (y + (p' - y))) - μ.real (Ioc y (y + (p - y)))) *
          workGain μ (p - y) y := by rw [hsplit_Ioc]; ring
    _ = μ.real (Ioc y (y + (p' - y))) * workGain μ (p - y) y -
          μ.real (Ioc y (y + (p - y))) * workGain μ (p - y) y := by ring
    _ < μ.real (Ioc y (y + (p - y))) * workGain μ (p' - y) y -
          μ.real (Ioc y (y + (p - y))) * workGain μ (p - y) y := by linarith
    _ = μ.real (Ioc y (y + (p - y))) * workGain μ (p' - p) p := by
        rw [hsplit_wg]; ring

/-! ### Recursive finite-support job quanta (`eq: quanta-length`, `prop: gittins_support`) -/

/-- Fuel-bounded recursive generation of `(y_{j,i}, q_{j,i})` pairs (`eq: quanta-length`), stopping
as soon as `((atoms μ).filter (· > y)).Nonempty` fails. -/
def jobQuantumPairsAux (μ : Measure ℝ) : ℕ → ℝ → List (ℝ × ℝ)
  | 0, _ => []
  | k + 1, y =>
    if ((atoms μ).filter (· > y)).Nonempty then
      let p := optTargetAtom μ y
      (y, p - y) :: jobQuantumPairsAux μ k p
    else []

/-- Canonical finite list of `(y_{j,i}, q_{j,i})` start-and-length pairs for a finitely-supported
distribution `μ` (`eq: quanta-length`). -/
@[expose]
def jobQuantumPairs (μ : Measure ℝ) : List (ℝ × ℝ) :=
  jobQuantumPairsAux μ (atoms μ).card 0

/-- Number of quanta `n_j` generated for distribution `μ`. -/
@[expose]
def numQuanta (μ : Measure ℝ) : ℕ :=
  (jobQuantumPairs μ).length

lemma numQuanta_def (μ : Measure ℝ) : numQuanta μ = (jobQuantumPairs μ).length := rfl

private lemma jobQuantumPairsAux_props {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) :
    ∀ (k : ℕ) (y : ℝ), ((atoms μ).filter (· > y)).card ≤ k →
      (∀ yq ∈ jobQuantumPairsAux μ k y,
        0 < yq.2 ∧ yq.1 + yq.2 ∈ atoms μ ∧ yq.2 = optTargetAtom μ yq.1 - yq.1 ∧
        0 < μ.real (Ioi yq.1)) ∧
      y + ((jobQuantumPairsAux μ k y).map Prod.snd).sum = max y (maxSupport μ) := by
  intro k
  induction k with
  | zero =>
    intro y hcard
    have hemp : (atoms μ).filter (· > y) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hmax : maxSupport μ ≤ y := by
      by_contra hlt
      push Not at hlt
      have hmem : maxSupport μ ∈ (atoms μ).filter (· > y) :=
        Finset.mem_filter.mpr ⟨mem_atoms_maxSupport h, hlt⟩
      rw [hemp] at hmem
      simp at hmem
    simp [jobQuantumPairsAux, max_eq_left hmax]
  | succ k ih =>
    intro y hcard
    simp only [jobQuantumPairsAux]
    by_cases hne : ((atoms μ).filter (· > y)).Nonempty
    · simp only [hne, ↓reduceIte]
      rcases hne with ⟨x₀, hx₀⟩
      have hx₀_atoms : x₀ ∈ atoms μ := (Finset.mem_filter.mp hx₀).1
      have hx₀_gt : y < x₀ := (Finset.mem_filter.mp hx₀).2
      have : IsProbabilityMeasure μ := h.isProbabilityMeasure
      have hy_pos : 0 < μ.real (Ioi y) := by
        have hmem_Ioi : x₀ ∈ Ioi y := hx₀_gt
        have hle := measureReal_mono (Set.singleton_subset_iff.mpr hmem_Ioi)
          (measure_ne_top μ (Ioi y))
        linarith [(mem_atoms_iff_real h).mp hx₀_atoms]
      set p := optTargetAtom μ y
      obtain ⟨hp_mem, _, _⟩ := optTargetAtom_mem_and_max h hy_pos
      have hp_atoms : p ∈ atoms μ := (Finset.mem_filter.mp hp_mem).1
      have hp_gt : y < p := (Finset.mem_filter.mp hp_mem).2
      have hssub : (atoms μ).filter (· > p) ⊂ (atoms μ).filter (· > y) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, hp_mem, by simp⟩
        · intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hp_gt.trans hz.2⟩
      have hcard' : ((atoms μ).filter (· > p)).card ≤ k :=
        Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard)
      obtain ⟨ih_mem, ih_sum⟩ := ih p hcard'
      refine ⟨?_, ?_⟩
      · intro yq hyq
        rcases List.mem_cons.mp hyq with rfl | htail
        · exact ⟨by linarith, by simpa using hp_atoms, rfl, hy_pos⟩
        · exact ih_mem yq htail
      · simp only [List.map_cons, List.sum_cons]
        have hp_le_max : p ≤ maxSupport μ := le_maxSupport_of_mem_atoms h hp_atoms
        have hy_le_max : y ≤ maxSupport μ := hp_gt.le.trans hp_le_max
        have hmax_p : max p (maxSupport μ) = maxSupport μ := max_eq_right hp_le_max
        have hmax_y : max y (maxSupport μ) = maxSupport μ := max_eq_right hy_le_max
        linarith [ih_sum]
    · simp only [hne, ↓reduceIte, List.not_mem_nil, false_implies, implies_true,
        List.map_nil, List.sum_nil, add_zero, true_and]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hmax : maxSupport μ ≤ y := by
        by_contra hlt
        push Not at hlt
        have hmem : maxSupport μ ∈ (atoms μ).filter (· > y) :=
          Finset.mem_filter.mpr ⟨mem_atoms_maxSupport h, hlt⟩
        rw [hne] at hmem
        simp at hmem
      rw [max_eq_left hmax]

/-- **Lemma (`prop: gittins_support`)**: For any finitely-supported nonnegative distribution `μ`,
the recursive Gittins quanta `(y_{j,i}, q_{j,i})` in `jobQuantumPairs μ` are finitely many, have
strictly positive lengths maximizing rank at each `y_{j,i}`, align every boundary
`y_{j,i} + q_{j,i}` (hence every `y_{j,i}` for `i ≥ 2`) with a support point in `atoms μ`, and have
total length equal to `maxSupport μ`. -/
theorem jobQuantumPairs_support_and_complete {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) :
    (∀ yq ∈ jobQuantumPairs μ,
      0 < yq.2 ∧ yq.1 + yq.2 ∈ atoms μ ∧
      (∀ q ≥ 0, rank μ q yq.1 ≤ rank μ yq.2 yq.1) ∧
      rank μ yq.2 yq.1 = maxRank μ yq.1) ∧
    ((jobQuantumPairs μ).map Prod.snd).sum = maxSupport μ := by
  have hcard : ((atoms μ).filter (· > (0 : ℝ))).card ≤ (atoms μ).card :=
    Finset.card_filter_le _ _
  obtain ⟨hmem, hsum⟩ := jobQuantumPairsAux_props h (atoms μ).card 0 hcard
  refine ⟨fun yq hyq ↦ ?_, ?_⟩
  · obtain ⟨hq_pos, hatom, hq_eq, hy_pos⟩ := hmem yq hyq
    refine ⟨hq_pos, hatom, ?_, ?_⟩
    · intro q hq
      rw [hq_eq]
      exact (optTargetAtom_mem_and_max h hy_pos).2.1 q hq
    · rw [hq_eq, maxRank]
  · rw [zero_add, max_eq_right (nonneg_maxSupport h)] at hsum
    exact hsum

/-- Prefix-sum alignment of `jobQuantumPairsAux`: the `i`-th start `yq.1` equals the sum of the
preceding quantum lengths, and consecutive ranks strictly decrease. -/
private lemma jobQuantumPairsAux_chain {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) :
    ∀ (k : ℕ) (y : ℝ), ((atoms μ).filter (· > y)).card ≤ k →
      ((jobQuantumPairsAux μ k y).Pairwise fun a b ↦
        a.1 + a.2 ≤ b.1 ∧ maxRank μ b.1 < maxRank μ a.1) ∧
      ∀ idx (hidx : idx < (jobQuantumPairsAux μ k y).length),
        ((jobQuantumPairsAux μ k y)[idx]'hidx).1 =
          y + (((jobQuantumPairsAux μ k y).take idx).map Prod.snd).sum := by
  intro k
  induction k with
  | zero =>
    intro y _
    simp [jobQuantumPairsAux]
  | succ k ih =>
    intro y hcard
    simp only [jobQuantumPairsAux]
    by_cases hne : ((atoms μ).filter (· > y)).Nonempty
    · simp only [hne, ↓reduceIte]
      rcases hne with ⟨x₀, hx₀⟩
      have hx₀_atoms : x₀ ∈ atoms μ := (Finset.mem_filter.mp hx₀).1
      have hx₀_gt : y < x₀ := (Finset.mem_filter.mp hx₀).2
      have : IsProbabilityMeasure μ := h.isProbabilityMeasure
      have hy_pos : 0 < μ.real (Ioi y) := by
        have hmem_Ioi : x₀ ∈ Ioi y := hx₀_gt
        have hle := measureReal_mono (Set.singleton_subset_iff.mpr hmem_Ioi)
          (measure_ne_top μ (Ioi y))
        linarith [(mem_atoms_iff_real h).mp hx₀_atoms]
      set p := optTargetAtom μ y
      obtain ⟨hp_mem, _, _⟩ := optTargetAtom_mem_and_max h hy_pos
      have hp_gt : y < p := (Finset.mem_filter.mp hp_mem).2
      have hssub : (atoms μ).filter (· > p) ⊂ (atoms μ).filter (· > y) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, hp_mem, by simp⟩
        · intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hp_gt.trans hz.2⟩
      have hcard' : ((atoms μ).filter (· > p)).card ≤ k :=
        Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard)
      obtain ⟨ih_pw, ih_take⟩ := ih p hcard'
      obtain ⟨ih_props, _⟩ := jobQuantumPairsAux_props h k p hcard'
      refine ⟨List.pairwise_cons.mpr ⟨?_, ih_pw⟩, ?_⟩
      · intro b hb
        cases hcons : jobQuantumPairsAux μ k p with
        | nil =>
          rw [hcons] at hb
          simp at hb
        | cons b₀ bs =>
          rw [hcons] at hb ih_pw ih_take ih_props
          have hb₀_fst : b₀.1 = p := by
            have h0 := ih_take 0 (by simp)
            simpa using h0
          have hp_pos : 0 < μ.real (Ioi p) := by
            have h0 := (ih_props b₀ (List.mem_cons_self ..)).2.2.2
            rwa [hb₀_fst] at h0
          have hlt₀ : maxRank μ p < maxRank μ y := maxRank_optTargetAtom_lt h hy_pos hp_pos
          rcases List.mem_cons.mp hb with rfl | hbs
          · refine ⟨by linarith [hb₀_fst], ?_⟩
            rwa [hb₀_fst]
          · obtain ⟨hle_b, hlt_b⟩ := (List.pairwise_cons.mp ih_pw).1 b hbs
            have hb₀_pos : 0 < b₀.2 := (ih_props b₀ (List.mem_cons_self ..)).1
            refine ⟨by linarith [hb₀_fst], ?_⟩
            rw [hb₀_fst] at hlt_b
            exact hlt_b.trans hlt₀
      · intro idx hidx
        cases idx with
        | zero => simp
        | succ idx' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
          simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
          have heq := ih_take idx' hidx
          linarith
    · simp [hne]

lemma jobQuantumPairs_pairwise {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ) :
    (jobQuantumPairs μ).Pairwise fun a b ↦
      a.1 + a.2 ≤ b.1 ∧ maxRank μ b.1 < maxRank μ a.1 :=
  (jobQuantumPairsAux_chain h (atoms μ).card 0 (Finset.card_filter_le _ _)).1

lemma jobQuantumPairs_start_eq_sum {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ)
    (idx : ℕ) (hidx : idx < (jobQuantumPairs μ).length) :
    ((jobQuantumPairs μ)[idx]'hidx).1 =
      (((jobQuantumPairs μ).take idx).map Prod.snd).sum := by
  dsimp [jobQuantumPairs]
  simpa using (jobQuantumPairsAux_chain h (atoms μ).card 0 (Finset.card_filter_le _ _)).2 idx hidx

/-! ### Indexed quanta, Gittins order (`alg: gittins-reformulated`), and `H'(j, i)` -/

/-- A job quantum annotated with its job index `j`, within-job 0-based index `idx`, start `y_{j,i}`,
length `q_{j,i}`, and Gittins rank `R_j(q_{j,i}, y_{j,i})`. -/
@[ext]
structure IndexedQuantum (J : Type*) where
  /-- Job identifier `j`. -/
  job : J
  /-- Zero-based index `i - 1` within `jobQuantumPairs (μ j)`. -/
  idx : ℕ
  /-- Attained processing time `y_{j,i}` before this quantum. -/
  start : ℝ
  /-- Unscaled quantum length `q_{j,i}`. -/
  len : ℝ
  /-- Rank `R_j(q_{j,i}, y_{j,i})` in the input instance. -/
  qRank : ℝ

/-- Convert an `IndexedQuantum` to a `Quantum` scaled by `α` (`α = 1` for `GIPP`, general `α ≥ 1`
for Robust Gittins `RG`). -/
@[expose]
def IndexedQuantum.toScaledQuantum {J : Type*} (α : ℝ) (iq : IndexedQuantum J) : Quantum J :=
  ⟨iq.job, α * iq.len⟩

lemma IndexedQuantum.toScaledQuantum_def {J : Type*} (α : ℝ) (iq : IndexedQuantum J) :
    iq.toScaledQuantum α = ⟨iq.job, α * iq.len⟩ := rfl

@[simp]
lemma IndexedQuantum.toScaledQuantum_job {J : Type*} (α : ℝ) (iq : IndexedQuantum J) :
    (iq.toScaledQuantum α).job = iq.job := rfl

@[simp]
lemma IndexedQuantum.toScaledQuantum_len {J : Type*} (α : ℝ) (iq : IndexedQuantum J) :
    (iq.toScaledQuantum α).len = α * iq.len := rfl

/-- The list of indexed quanta for a single job `j` on distribution `μ j`. -/
@[expose]
def jobIndexedQuanta {J : Type*} (μ : J → Measure ℝ) (j : J) : List (IndexedQuantum J) :=
  (jobQuantumPairs (μ j)).mapIdx fun idx yq ↦
    { job := j, idx := idx, start := yq.1, len := yq.2, qRank := maxRank (μ j) yq.1 }

lemma jobIndexedQuanta_def {J : Type*} (μ : J → Measure ℝ) (j : J) :
    jobIndexedQuanta μ j = (jobQuantumPairs (μ j)).mapIdx fun idx yq ↦
      { job := j, idx := idx, start := yq.1, len := yq.2, qRank := maxRank (μ j) yq.1 } := rfl

@[simp]
lemma jobIndexedQuanta_length {J : Type*} (μ : J → Measure ℝ) (j : J) :
    (jobIndexedQuanta μ j).length = numQuanta (μ j) := by
  simp [jobIndexedQuanta, numQuanta]

/-- Ordered insertion into a sorted list of `IndexedQuantum`s. -/
private def insertByRel {α : Type*} (r : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if r x y then x :: y :: ys else y :: insertByRel r x ys

/-- Simple insertion sort (used to sort the finite list of quanta cleanly). -/
private def insertionSortByRel {α : Type*} (r : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertByRel r x (insertionSortByRel r xs)

private lemma perm_insertByRel {α : Type*} (r : α → α → Bool) (x : α) (L : List α) :
    (insertByRel r x L).Perm (x :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertByRel]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma perm_insertionSortByRel {α : Type*} (r : α → α → Bool) (L : List α) :
    (insertionSortByRel r L).Perm L := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (perm_insertByRel r x _).trans (ih.cons x)

private lemma pairwise_insertByRel {α : Type*} (r : α → α → Bool)
    (htotal : ∀ a b, r a b = true ∨ r b a = true)
    (htrans : ∀ a b c, r a b = true → r b c = true → r a c = true)
    (x : α) {L : List α} (hL : L.Pairwise fun a b ↦ r a b = true) :
    (insertByRel r x L).Pairwise fun a b ↦ r a b = true := by
  induction L with
  | nil => simp [insertByRel]
  | cons y ys ih =>
    obtain ⟨hy_all, hys⟩ := List.pairwise_cons.mp hL
    simp only [insertByRel]
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨?_, hL⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact hxy
      · exact htrans x y z hxy (hy_all z hzys)
    · have hyx : r y x = true := (htotal x y).resolve_left hxy
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      have hmem := (perm_insertByRel r x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzys
      · exact hyx
      · exact hy_all z hzys

private lemma pairwise_insertionSortByRel {α : Type*} (r : α → α → Bool)
    (htotal : ∀ a b, r a b = true ∨ r b a = true)
    (htrans : ∀ a b c, r a b = true → r b c = true → r a c = true) (L : List α) :
    (insertionSortByRel r L).Pairwise fun a b ↦ r a b = true := by
  induction L with
  | nil => simp [insertionSortByRel]
  | cons x xs ih => exact pairwise_insertByRel r htotal htrans x ih

/-- Canonical Gittins order over all jobs (`alg: gittins-reformulated`), sorting all quanta across
all jobs in decreasing order of rank `qRank`, breaking ties by job index under
`Fintype.equivFin J` (`arxiv-main.tex:543`) and within-job quantum index `idx`. -/
def gippOrder {J : Type*} [Fintype J] (μ : J → Measure ℝ) : List (IndexedQuantum J) := by
  classical
  let equiv := Fintype.equivFin J
  let finList : List J := (List.finRange (Fintype.card J)).map equiv.symm
  let raw : List (IndexedQuantum J) := finList.flatMap (jobIndexedQuanta μ)
  exact insertionSortByRel (fun a b ↦
    decide (b.qRank < a.qRank ∨ (a.qRank = b.qRank ∧
      ((equiv a.job).val < (equiv b.job).val ∨ (a.job = b.job ∧ a.idx ≤ b.idx))))) raw

/-- Scaled Gittins quantum list executing each quantum `(j, q_{j,i})` in `gippOrder μ` for length
`α * q_{j,i}` (`α = 1` for `GIPP`, general `α ≥ 1` for `RG`). -/
@[expose]
def scaledGippQuanta {J : Type*} [Fintype J] (α : ℝ) (μ : J → Measure ℝ) : List (Quantum J) :=
  (gippOrder μ).map (IndexedQuantum.toScaledQuantum α)

lemma scaledGippQuanta_def {J : Type*} [Fintype J] (α : ℝ) (μ : J → Measure ℝ) :
    scaledGippQuanta α μ = (gippOrder μ).map (IndexedQuantum.toScaledQuantum α) := rfl

/-- Concrete quantum list for `GIPP` (`alg: gittins-reformulated`) on predicted instance `μ`. -/
@[expose]
def gippQuanta {J : Type*} [Fintype J] (μ : J → Measure ℝ) : List (Quantum J) :=
  scaledGippQuanta 1 μ

lemma gippQuanta_def {J : Type*} [Fintype J] (μ : J → Measure ℝ) :
    gippQuanta μ = scaledGippQuanta 1 μ := rfl

/-- Reformulated Gittins Index Priority Policy (`alg: gittins-reformulated`) using predicted
distributions `μ_pred`. -/
@[expose]
def gippPolicy {J : Type*} [Fintype J] (μ_pred : J → Measure ℝ) : NonanticipatoryPolicy J :=
  quantumPolicy (gippQuanta μ_pred)

lemma gippPolicy_def {J : Type*} [Fintype J] (μ_pred : J → Measure ℝ) :
    gippPolicy μ_pred = quantumPolicy (gippQuanta μ_pred) := rfl

/-- Expected cost `GIPP(I*, Ihat)` (`def: alg-cost`) when running `GIPP` configured with `μ_pred`
on true job distributions `μ_true`. -/
@[expose]
def gippCost {J : Type*} [Fintype J] (μ_true μ_pred : J → Measure ℝ) : ℝ≥0∞ :=
  expectedCost μ_true (gippPolicy μ_pred)

lemma gippCost_def {J : Type*} [Fintype J] (μ_true μ_pred : J → Measure ℝ) :
    gippCost μ_true μ_pred = expectedCost μ_true (gippPolicy μ_pred) := rfl

lemma gippOrder_perm_raw {J : Type*} [Fintype J] (μ : J → Measure ℝ) :
    (gippOrder μ).Perm
      (((List.finRange (Fintype.card J)).map (Fintype.equivFin J).symm).flatMap
        (jobIndexedQuanta μ)) := by
  classical
  exact perm_insertionSortByRel _ _

lemma mem_gippOrder_iff {J : Type*} [Fintype J] (μ : J → Measure ℝ)
    (iq : IndexedQuantum J) :
    iq ∈ gippOrder μ ↔ iq ∈ jobIndexedQuanta μ iq.job := by
  classical
  rw [(gippOrder_perm_raw μ).mem_iff, List.mem_flatMap]
  constructor
  · rintro ⟨j, _, hj⟩
    have hjob : iq.job = j := by
      simp only [jobIndexedQuanta, List.mem_mapIdx] at hj
      rcases hj with ⟨idx, _, heq⟩
      exact (congrArg IndexedQuantum.job heq).symm
    rwa [hjob]
  · intro hi
    refine ⟨iq.job, ?_, hi⟩
    rw [List.mem_map]
    exact ⟨Fintype.equivFin J iq.job, List.mem_finRange _, by simp⟩

lemma gippOrder_nodup {J : Type*} [Fintype J] (μ : J → Measure ℝ) :
    (gippOrder μ).Nodup := by
  classical
  refine (gippOrder_perm_raw μ).nodup_iff.mpr ?_
  let equiv := Fintype.equivFin J
  have hfin_nodup : ((List.finRange (Fintype.card J)).map equiv.symm).Nodup :=
    (List.nodup_finRange _).map equiv.symm.injective
  rw [List.nodup_flatMap]
  refine ⟨fun j _ ↦ ?_, ?_⟩
  · simp only [jobIndexedQuanta]
    rw [List.nodup_iff_injective_get]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only [List.get_eq_getElem, List.getElem_mapIdx] at heq
    have hidx : a = b := congrArg IndexedQuantum.idx heq
    ext
    exact hidx
  · refine hfin_nodup.pairwise_of_forall_ne fun j₁ _ j₂ _ hne ↦ ?_
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro iq h1 h2
    simp only [jobIndexedQuanta, List.mem_mapIdx] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, heq⟩
    exact hne (congrArg IndexedQuantum.job heq).symm

lemma jobIndexedQuanta_getElem {J : Type*} (μ : J → Measure ℝ) (j : J)
    (idx : ℕ) (hidx : idx < (jobQuantumPairs (μ j)).length) :
    (jobIndexedQuanta μ j)[idx]'(by simp [jobIndexedQuanta, hidx]) =
      { job := j
        idx := idx
        start := ((jobQuantumPairs (μ j))[idx]'hidx).1
        len := ((jobQuantumPairs (μ j))[idx]'hidx).2
        qRank := maxRank (μ j) ((jobQuantumPairs (μ j))[idx]'hidx).1 } := by
  simp [jobIndexedQuanta]

/-- In `gippOrder μ`, ranks are nonincreasing (`a.qRank ≥ b.qRank`), and quanta of the same job
appear in strictly increasing order of within-job index `idx`. -/
theorem gippOrder_sorted {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ j, IsFiniteSupportNonnegDist (μ j)) :
    (gippOrder μ).Pairwise fun a b ↦
      b.qRank ≤ a.qRank ∧ (a.job = b.job → a.idx < b.idx) := by
  classical
  let equiv := Fintype.equivFin J
  let rel : IndexedQuantum J → IndexedQuantum J → Bool := fun a b ↦
    decide (b.qRank < a.qRank ∨ (a.qRank = b.qRank ∧
      ((equiv a.job).val < (equiv b.job).val ∨ (a.job = b.job ∧ a.idx ≤ b.idx))))
  have htotal : ∀ a b, rel a b = true ∨ rel b a = true := by
    intro a b
    simp only [rel, decide_eq_true_eq]
    rcases lt_trichotomy a.qRank b.qRank with hlt | heq | hgt
    · right; left; exact hlt
    · rcases lt_trichotomy (equiv a.job).val (equiv b.job).val with hjlt | hjeq | hjgt
      · left; right; exact ⟨heq, Or.inl hjlt⟩
      · have hj : a.job = b.job := equiv.injective (Fin.ext hjeq)
        rcases le_total a.idx b.idx with hile | hige
        · left; right; exact ⟨heq, Or.inr ⟨hj, hile⟩⟩
        · right; right; exact ⟨heq.symm, Or.inr ⟨hj.symm, hige⟩⟩
      · right; right; exact ⟨heq.symm, Or.inl hjgt⟩
    · left; left; exact hgt
  have htrans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true := by
    intro a b c hab hbc
    simp only [rel, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with h1 | ⟨h1eq, h1tie⟩ <;> rcases hbc with h2 | ⟨h2eq, h2tie⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · right
      refine ⟨h1eq.trans h2eq, ?_⟩
      rcases h1tie with h1lt | ⟨h1j, h1i⟩ <;> rcases h2tie with h2lt | ⟨h2j, h2i⟩
      · left; omega
      · rw [← h2j] at *; left; exact h1lt
      · rw [h1j] at *; left; exact h2lt
      · right; exact ⟨h1j.trans h2j, h1i.trans h2i⟩
  have hp_rel : (gippOrder μ).Pairwise fun a b ↦ rel a b = true :=
    pairwise_insertionSortByRel rel htotal htrans _
  have hnd : (gippOrder μ).Pairwise (· ≠ ·) := gippOrder_nodup μ
  rw [List.pairwise_iff_getElem] at hp_rel hnd ⊢
  intro m n hm hn hmn
  have hab_rel := hp_rel m n hm hn hmn
  have hab_ne : (gippOrder μ)[m] ≠ (gippOrder μ)[n] := hnd m n hm hn hmn
  set a := (gippOrder μ)[m]
  set b := (gippOrder μ)[n]
  have ha_mem : a ∈ jobIndexedQuanta μ a.job :=
    (mem_gippOrder_iff μ a).mp (List.getElem_mem hm)
  have hb_mem : b ∈ jobIndexedQuanta μ b.job :=
    (mem_gippOrder_iff μ b).mp (List.getElem_mem hn)
  simp only [rel, decide_eq_true_eq] at hab_rel
  have hrank_le : b.qRank ≤ a.qRank := by
    rcases hab_rel with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.ge
  refine ⟨hrank_le, fun hjob ↦ ?_⟩
  rw [← hjob] at hb_mem
  simp only [jobIndexedQuanta, List.mem_mapIdx] at ha_mem hb_mem
  rcases ha_mem with ⟨ia, hia, ha_eq⟩
  rcases hb_mem with ⟨ib, hib, hb_eq⟩
  have hia_idx : a.idx = ia := (congrArg IndexedQuantum.idx ha_eq).symm
  have hib_idx : b.idx = ib := (congrArg IndexedQuantum.idx hb_eq).symm
  rw [hia_idx, hib_idx]
  rcases lt_trichotomy ia ib with hlt_i | heq_i | hgt_i
  · exact hlt_i
  · subst heq_i
    exact absurd (ha_eq.symm.trans hb_eq) hab_ne
  · have hpw := List.pairwise_iff_getElem.mp (jobQuantumPairs_pairwise (hμ a.job))
      ib ia hib hia hgt_i
    have ha_rank : a.qRank = maxRank (μ a.job) ((jobQuantumPairs (μ a.job))[ia]'hia).1 :=
      (congrArg IndexedQuantum.qRank ha_eq).symm
    have hb_rank : b.qRank = maxRank (μ a.job) ((jobQuantumPairs (μ a.job))[ib]'hib).1 :=
      (congrArg IndexedQuantum.qRank hb_eq).symm
    linarith [hpw.2]

/-- Total quantum length allocated to job `j` by `scaledGippQuanta α μ` equals
`α * maxSupport (μ j)` when `0 ≤ α`. -/
lemma totalQuantumLen_scaledGippQuanta {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ j, IsFiniteSupportNonnegDist (μ j)) {α : ℝ} (hα : 0 ≤ α) (j : J) :
    totalQuantumLen (scaledGippQuanta α μ) j = α * maxSupport (μ j) := by
  classical
  have htot_eq : ∀ L : List (Quantum J),
      totalQuantumLen L j = ((L.filter (fun q ↦ decide (q.job = j))).map
        (fun q ↦ max 0 q.len)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons q qs ih =>
      by_cases hqj : q.job = j
      · rw [totalQuantumLen_cons_eq qs hqj, ih]
        simp [hqj]
      · rw [totalQuantumLen_cons_ne qs hqj, ih]
        simp [hqj]
  rw [htot_eq, scaledGippQuanta]
  have hperm := (gippOrder_perm_raw μ).map (IndexedQuantum.toScaledQuantum α)
  have hperm_filt := hperm.filter (fun q ↦ decide (q.job = j))
  rw [(hperm_filt.map (fun q ↦ max 0 q.len)).sum_eq]
  have hraw_filt :
      ((((List.finRange (Fintype.card J)).map (Fintype.equivFin J).symm).flatMap
        (jobIndexedQuanta μ)).map (IndexedQuantum.toScaledQuantum α)).filter
          (fun q ↦ decide (q.job = j)) =
      (jobIndexedQuanta μ j).map (IndexedQuantum.toScaledQuantum α) := by
    rw [List.map_flatMap, List.filter_flatMap]
    have hsingle : ∀ k : J,
        ((jobIndexedQuanta μ k).map (IndexedQuantum.toScaledQuantum α)).filter
          (fun q ↦ decide (q.job = j)) =
        if k = j then (jobIndexedQuanta μ j).map (IndexedQuantum.toScaledQuantum α) else [] := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, List.filter_eq_self]
        intro q hq
        simp only [jobIndexedQuanta, List.mem_map, List.mem_mapIdx] at hq
        rcases hq with ⟨iq, ⟨_, _, rfl⟩, rfl⟩
        simp [IndexedQuantum.toScaledQuantum]
      · simp only [hkj, ↓reduceIte, List.filter_eq_nil_iff]
        intro q hq
        simp only [jobIndexedQuanta, List.mem_map, List.mem_mapIdx] at hq
        rcases hq with ⟨iq, ⟨_, _, rfl⟩, rfl⟩
        simp [IndexedQuantum.toScaledQuantum, hkj]
    have hind : ∀ L : List J, L.Nodup →
        (L.flatMap fun k ↦
          ((jobIndexedQuanta μ k).map (IndexedQuantum.toScaledQuantum α)).filter
            (fun q ↦ decide (q.job = j))) =
        if j ∈ L then (jobIndexedQuanta μ j).map (IndexedQuantum.toScaledQuantum α) else [] := by
      intro L hnd
      induction L with
      | nil => simp
      | cons k ks ih =>
        obtain ⟨hk_not, hks_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, hsingle k, ih hks_nd]
        by_cases hkj : k = j
        · subst hkj
          simp [hk_not]
        · simp [hkj, Ne.symm hkj]
    have hfin_nd : ((List.finRange (Fintype.card J)).map (Fintype.equivFin J).symm).Nodup :=
      (List.nodup_finRange _).map (Fintype.equivFin J).symm.injective
    have hj_mem : j ∈ (List.finRange (Fintype.card J)).map (Fintype.equivFin J).symm := by
      rw [List.mem_map]
      exact ⟨Fintype.equivFin J j, List.mem_finRange _, by simp⟩
    rw [hind _ hfin_nd]
    simp only [hj_mem, ↓reduceIte]
  rw [hraw_filt]
  obtain ⟨hprops, hsum⟩ := jobQuantumPairs_support_and_complete (hμ j)
  have hlist_eq :
      ((jobIndexedQuanta μ j).map (IndexedQuantum.toScaledQuantum α)).map
        (fun q ↦ max 0 q.len) =
      (jobQuantumPairs (μ j)).map (fun yq ↦ α * yq.2) := by
    rw [List.ext_getElem_iff]
    refine ⟨by simp [jobIndexedQuanta], fun i hi1 hi2 ↦ ?_⟩
    simp only [jobIndexedQuanta, List.getElem_map, List.getElem_mapIdx,
      IndexedQuantum.toScaledQuantum]
    have hi : i < (jobQuantumPairs (μ j)).length := by simpa using hi2
    have hpos : 0 < ((jobQuantumPairs (μ j))[i]'hi).2 := hprops _ (List.getElem_mem hi) |>.1
    exact max_eq_right (mul_nonneg hα hpos.le)
  rw [hlist_eq]
  have hmul_sum : ((jobQuantumPairs (μ j)).map (fun yq ↦ α * yq.2)).sum =
      α * ((jobQuantumPairs (μ j)).map Prod.snd).sum := by
    induction (jobQuantumPairs (μ j)) with
    | nil => simp
    | cons a as ih => simp [ih, mul_add]
  rw [hmul_sum, hsum]

/-! ### Prefix blocks `H(j, i)` and `H'(j, i)` (`eq: disjointified-quanta-prefixes`) -/

/-- Position (`0`-based index in `gippOrder μ`) of quantum `(j, idx)` in the Gittins order. -/
@[expose]
def gippPos {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J) (idx : ℕ) : ℕ := by
  classical
  exact (gippOrder μ).findIdx fun iq ↦ decide (iq.job = j ∧ iq.idx = idx)

/-- Prefix `H(j, i)` (`arxiv-main.tex:545`, with `0`-based quantum index `idx = i - 1`): the list
of all quanta in `gippOrder μ` occurring no later than quantum `(j, idx)`. -/
@[expose]
def gippPrefix {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J) (idx : ℕ) :
    List (IndexedQuantum J) :=
  (gippOrder μ).take (gippPos μ j idx + 1)

lemma gippPrefix_def {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J) (idx : ℕ) :
    gippPrefix μ j idx = (gippOrder μ).take (gippPos μ j idx + 1) := rfl

/-- Disjointified prefix block `H'(j, i) = H(j, i) \ H(j, i - 1)`
(`eq: disjointified-quanta-prefixes`, with `0`-based index `idx = i - 1`). -/
@[expose]
def gippBlock {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J) :
    ℕ → List (IndexedQuantum J)
  | 0 => gippPrefix μ j 0
  | idx + 1 => (gippOrder μ).drop (gippPos μ j idx + 1) |>.take
      (gippPos μ j (idx + 1) - gippPos μ j idx)

lemma gippBlock_zero {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J) :
    gippBlock μ j 0 = gippPrefix μ j 0 := rfl

lemma gippBlock_succ {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J) (idx : ℕ) :
    gippBlock μ j (idx + 1) =
      ((gippOrder μ).drop (gippPos μ j idx + 1)).take
        (gippPos μ j (idx + 1) - gippPos μ j idx) := rfl

/-- Starting processing time `y_{j,i}` of the `idx`-th quantum of job `j`. -/
@[expose]
def jobStart (μ : Measure ℝ) (idx : ℕ) : ℝ :=
  if h : idx < (jobQuantumPairs μ).length then ((jobQuantumPairs μ)[idx]'h).1 else maxSupport μ

lemma jobStart_def (μ : Measure ℝ) (idx : ℕ) :
    jobStart μ idx =
      if h : idx < (jobQuantumPairs μ).length then ((jobQuantumPairs μ)[idx]'h).1
      else maxSupport μ := rfl

/-- Length `q_{j,i}` of the `idx`-th quantum of job `j`. -/
@[expose]
def jobLen (μ : Measure ℝ) (idx : ℕ) : ℝ :=
  if h : idx < (jobQuantumPairs μ).length then ((jobQuantumPairs μ)[idx]'h).2 else 0

lemma jobLen_def (μ : Measure ℝ) (idx : ℕ) :
    jobLen μ idx =
      if h : idx < (jobQuantumPairs μ).length then ((jobQuantumPairs μ)[idx]'h).2 else 0 := rfl

lemma gippPos_lt {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J)
    {idx : ℕ} (hidx : idx < numQuanta (μ j)) :
    gippPos μ j idx < (gippOrder μ).length := by
  classical
  have hlen_j : idx < (jobIndexedQuanta μ j).length := by
    simpa [jobIndexedQuanta, numQuanta] using hidx
  set target := (jobIndexedQuanta μ j)[idx]'hlen_j
  have htarget_job : target.job = j := by simp [target, jobIndexedQuanta]
  have htarget_idx : target.idx = idx := by simp [target, jobIndexedQuanta]
  have hmem : target ∈ gippOrder μ := by
    rw [mem_gippOrder_iff, htarget_job]
    exact List.getElem_mem hlen_j
  dsimp [gippPos]
  exact List.findIdx_lt_length_of_exists ⟨target, hmem, by simp [htarget_job, htarget_idx]⟩

lemma gippPos_getElem {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J)
    {idx : ℕ} (hidx : idx < numQuanta (μ j)) :
    (gippOrder μ)[gippPos μ j idx]'(gippPos_lt μ j hidx) =
      (jobIndexedQuanta μ j)[idx]'(by simpa [jobIndexedQuanta, numQuanta] using hidx) := by
  classical
  have hp_lt := gippPos_lt μ j hidx
  have hsat : decide (((gippOrder μ)[gippPos μ j idx]'hp_lt).job = j ∧
      ((gippOrder μ)[gippPos μ j idx]'hp_lt).idx = idx) = true := by
    dsimp [gippPos]
    exact List.findIdx_getElem (w := hp_lt)
  simp only [decide_eq_true_eq] at hsat
  have hfound_mem : (gippOrder μ)[gippPos μ j idx]'hp_lt ∈ jobIndexedQuanta μ j := by
    have hm := (mem_gippOrder_iff μ _).mp (List.getElem_mem hp_lt)
    rwa [hsat.1] at hm
  simp only [jobIndexedQuanta, List.mem_mapIdx] at hfound_mem
  rcases hfound_mem with ⟨i', hi', heq⟩
  have hi'_eq : i' = idx := by
    have h1 := congrArg IndexedQuantum.idx heq
    simpa [hsat.2] using h1
  subst hi'_eq
  simpa [jobIndexedQuanta] using heq.symm

lemma gippPos_strictMono {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ j, IsFiniteSupportNonnegDist (μ j)) (j : J)
    {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < numQuanta (μ j)) :
    gippPos μ j i₁ < gippPos μ j i₂ := by
  have hi₁ : i₁ < numQuanta (μ j) := hi₁₂.trans hi₂
  have hp₁ := gippPos_lt μ j hi₁
  have heq₁ := gippPos_getElem μ j hi₁
  have hp₂ := gippPos_lt μ j hi₂
  have heq₂ := gippPos_getElem μ j hi₂
  have hpw := List.pairwise_iff_getElem.mp (gippOrder_sorted hμ)
  rcases lt_trichotomy (gippPos μ j i₁) (gippPos μ j i₂) with hlt | heq | hgt
  · exact hlt
  · have hsame : (gippOrder μ)[gippPos μ j i₁]'hp₁ = (gippOrder μ)[gippPos μ j i₂]'hp₂ := by
      congr 1
    rw [heq₁, heq₂] at hsame
    have hidx_eq := congrArg IndexedQuantum.idx hsame
    simp only [jobIndexedQuanta, List.getElem_mapIdx] at hidx_eq
    omega
  · have hord := (hpw _ _ hp₂ hp₁ hgt).2 (by
      rw [heq₁, heq₂]; simp [jobIndexedQuanta])
    rw [heq₁, heq₂] at hord
    simp only [jobIndexedQuanta, List.getElem_mapIdx] at hord
    omega

/-- Concatenating `gippBlock μ j 0 ++ ... ++ gippBlock μ j idx` recovers `gippPrefix μ j idx`. -/
lemma flatMap_gippBlock_eq_gippPrefix {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ j, IsFiniteSupportNonnegDist (μ j)) (j : J) :
    ∀ idx < numQuanta (μ j),
      (List.range (idx + 1)).flatMap (gippBlock μ j) = gippPrefix μ j idx := by
  intro idx hidx
  induction idx with
  | zero =>
    simp [List.range_succ, gippBlock]
  | succ k ih =>
    have hk : k < numQuanta (μ j) := Nat.lt_of_succ_lt hidx
    have hpos_lt : gippPos μ j k < gippPos μ j (k + 1) := gippPos_strictMono hμ j (by omega) hidx
    rw [List.range_succ, List.flatMap_append, ih hk, List.flatMap_singleton]
    dsimp [gippPrefix, gippBlock]
    rw [← List.take_append_drop (gippPos μ j k + 1)
      ((gippOrder μ).take (gippPos μ j (k + 1) + 1))]
    congr 1
    · rw [List.take_take, Nat.min_eq_left (by omega)]
    · rw [List.drop_take]
      congr 1
      omega

/-- The only quantum of job `j` inside `gippBlock μ j idx` is `(j, idx)` itself
(`general-error-arxiv.tex:105-106`). -/
lemma mem_gippBlock_job_eq_iff {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ j, IsFiniteSupportNonnegDist (μ j)) (j : J) {idx : ℕ} (hidx : idx < numQuanta (μ j)) :
    ((jobIndexedQuanta μ j)[idx]'(by simpa [jobIndexedQuanta, numQuanta] using hidx) ∈
      gippBlock μ j idx) ∧
    (gippBlock μ j idx).Nodup ∧
    ∀ iq ∈ gippBlock μ j idx, iq.job = j →
      iq = (jobIndexedQuanta μ j)[idx]'(by simpa [jobIndexedQuanta, numQuanta] using hidx) := by
  have hp_idx := gippPos_lt μ j hidx
  have heq_idx := gippPos_getElem μ j hidx
  have hnd_all := gippOrder_nodup μ
  have hpw := List.pairwise_iff_getElem.mp (gippOrder_sorted hμ)
  cases idx with
  | zero =>
    dsimp [gippBlock, gippPrefix]
    have hsub : List.Sublist ((gippOrder μ).take (gippPos μ j 0 + 1)) (gippOrder μ) :=
      List.take_sublist _ _
    refine ⟨?_, hsub.nodup hnd_all, ?_⟩
    · rw [← heq_idx, List.mem_iff_getElem]
      have hlt_take : gippPos μ j 0 < ((gippOrder μ).take (gippPos μ j 0 + 1)).length := by
        simp only [List.length_take]; omega
      exact ⟨gippPos μ j 0, hlt_take, by simp⟩
    · intro iq hiq hij
      rw [List.mem_iff_getElem] at hiq
      rcases hiq with ⟨m, hm, rfl⟩
      simp only [List.length_take] at hm
      have hm_le : m ≤ gippPos μ j 0 := Nat.lt_succ_iff.mp (lt_of_lt_of_le hm (Nat.min_le_left _ _))
      have hm_lt_len : m < (gippOrder μ).length := lt_of_lt_of_le hm (Nat.min_le_right _ _)
      simp only [List.getElem_take] at hij ⊢
      rcases eq_or_lt_of_le hm_le with rfl | hlt_m
      · exact heq_idx
      · have hord := (hpw m (gippPos μ j 0) hm_lt_len hp_idx hlt_m).2
          (by rw [hij, heq_idx]; simp [jobIndexedQuanta])
        rw [heq_idx] at hord
        simp [jobIndexedQuanta] at hord
  | succ k =>
    have hk : k < numQuanta (μ j) := Nat.lt_of_succ_lt hidx
    have hp_k := gippPos_lt μ j hk
    have heq_k := gippPos_getElem μ j hk
    have hpos_lt : gippPos μ j k < gippPos μ j (k + 1) := gippPos_strictMono hμ j (by omega) hidx
    dsimp [gippBlock]
    have hsub : List.Sublist
        (((gippOrder μ).drop (gippPos μ j k + 1)).take (gippPos μ j (k + 1) - gippPos μ j k))
        (gippOrder μ) :=
      (List.take_sublist _ _).trans (List.drop_sublist _ _)
    refine ⟨?_, hsub.nodup hnd_all, ?_⟩
    · rw [List.mem_iff_getElem]
      have hlen_blk : gippPos μ j (k + 1) - (gippPos μ j k + 1) <
          (((gippOrder μ).drop (gippPos μ j k + 1)).take
            (gippPos μ j (k + 1) - gippPos μ j k)).length := by
        simp only [List.length_take, List.length_drop]
        omega
      refine ⟨gippPos μ j (k + 1) - (gippPos μ j k + 1), hlen_blk, ?_⟩
      simp only [List.getElem_take, List.getElem_drop]
      rw [← heq_idx]
      congr 1
      omega
    · intro iq hiq hij
      rw [List.mem_iff_getElem] at hiq
      rcases hiq with ⟨m, hm, rfl⟩
      simp only [List.length_take, List.length_drop] at hm
      have hm1 : m < gippPos μ j (k + 1) - gippPos μ j k :=
        lt_of_lt_of_le hm (Nat.min_le_left _ _)
      have hm2 : gippPos μ j k + 1 + m < (gippOrder μ).length := by
        have := lt_of_lt_of_le hm (Nat.min_le_right _ _)
        omega
      simp only [List.getElem_take, List.getElem_drop] at hij ⊢
      set pos := gippPos μ j k + 1 + m
      have hpos_gt : gippPos μ j k < pos := by omega
      have hpos_le : pos ≤ gippPos μ j (k + 1) := by omega
      rcases eq_or_lt_of_le hpos_le with hpos_eq | hpos_lt'
      · rw [← heq_idx]
        congr 1
      · have hgt_k := (hpw (gippPos μ j k) pos hp_k hm2 hpos_gt).2
          (by rw [hij, heq_k]; simp [jobIndexedQuanta])
        have hlt_k1 := (hpw pos (gippPos μ j (k + 1)) hm2 hp_idx hpos_lt').2
          (by rw [hij, heq_idx]; simp [jobIndexedQuanta])
        rw [heq_k] at hgt_k
        rw [heq_idx] at hlt_k1
        simp only [jobIndexedQuanta, List.getElem_mapIdx] at hgt_k hlt_k1
        omega

/-- Equivalence between the reformulated quantum policy (`alg: gittins-reformulated`) and the
instantaneous maximum-rank policy (`alg: gittins`, `arxiv-main.tex:557-559`):
whenever `gippOrder μ` schedules quantum `iq = (gippOrder μ)[m]` and a prefix `ζ ∈ [0, iq.len)` of
`iq` has been processed while every other incomplete job `k` sits at the start `y_k` of its next
unexecuted quantum `iq_k = (gippOrder μ)[n]` (`m < n`), job `iq.job`'s prevailing Gittins index
`maxRank (μ iq.job) (iq.start + ζ)` is at least `maxRank (μ k) y_k` (and hence maximizes
`R_k(q, y_k)` over all `k` and `q ≥ 0`). -/
theorem gippOrder_instantaneous_argmax {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ j, IsFiniteSupportNonnegDist (μ j))
    {m n : ℕ} (hm : m < (gippOrder μ).length) (hn : n < (gippOrder μ).length) (hmn : m < n)
    {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ_lt : ζ < ((gippOrder μ)[m]'hm).len) {q : ℝ} (hq : 0 ≤ q) :
    rank (μ ((gippOrder μ)[n]'hn).job) q ((gippOrder μ)[n]'hn).start ≤
      maxRank (μ ((gippOrder μ)[m]'hm).job) (((gippOrder μ)[m]'hm).start + ζ) := by
  set a := (gippOrder μ)[m]'hm
  set b := (gippOrder μ)[n]'hn
  have hord : b.qRank ≤ a.qRank :=
    (List.pairwise_iff_getElem.mp (gippOrder_sorted hμ) m n hm hn hmn).1
  have hb_mem : b ∈ jobIndexedQuanta μ b.job :=
    (mem_gippOrder_iff μ b).mp (List.getElem_mem hn)
  have ha_mem : a ∈ jobIndexedQuanta μ a.job :=
    (mem_gippOrder_iff μ a).mp (List.getElem_mem hm)
  simp only [jobIndexedQuanta, List.mem_mapIdx] at ha_mem hb_mem
  rcases ha_mem with ⟨ia, hia, ha_eq⟩
  rcases hb_mem with ⟨ib, hib, hb_eq⟩
  have hb_rank : b.qRank = maxRank (μ b.job) b.start := by
    rw [← hb_eq]
  have ha_rank : a.qRank = maxRank (μ a.job) a.start := by
    rw [← ha_eq]
  have hb_le : rank (μ b.job) q b.start ≤ b.qRank := by
    rw [hb_rank]
    exact rank_le_maxRank (hμ b.job) b.start hq
  rcases eq_or_lt_of_le hζ0 with rfl | hζ_pos
  · rw [add_zero, ← ha_rank]
    exact hb_le.trans hord
  · have hprops := (jobQuantumPairsAux_props (hμ a.job) (atoms (μ a.job)).card 0
      (Finset.card_filter_le _ _)).1 ((jobQuantumPairs (μ a.job))[ia]'hia)
      (List.getElem_mem hia)
    have ha_start : a.start = ((jobQuantumPairs (μ a.job))[ia]'hia).1 :=
      (congrArg IndexedQuantum.start ha_eq).symm
    have ha_len : a.len = ((jobQuantumPairs (μ a.job))[ia]'hia).2 :=
      (congrArg IndexedQuantum.len ha_eq).symm
    have hy_pos : 0 < (μ a.job).real (Ioi a.start) := by
      rw [ha_start]
      exact hprops.2.2.2
    have hlen_opt : a.len = optTargetAtom (μ a.job) a.start - a.start := by
      rw [ha_start, ha_len]
      exact hprops.2.2.1
    have hweiss : maxRank (μ a.job) a.start ≤ maxRank (μ a.job) (a.start + ζ) :=
      maxRank_le_maxRank_add (hμ a.job) hy_pos hζ_pos (hlen_opt ▸ hζ_lt)
    rw [← ha_rank] at hweiss
    exact (hb_le.trans hord).trans hweiss

end Papers.arxiv_2504_10743


