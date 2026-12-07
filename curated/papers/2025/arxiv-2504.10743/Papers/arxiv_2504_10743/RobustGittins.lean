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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_10743.GittinsOptimality

/-!
# The Robust Gittins Policy and Its $\alpha^6$-Approximation Guarantee

This module formalizes the Robust Gittins Index Policy (`RG`, `alg: clairvoyant-alg`) and its
complete performance analysis from Section 1 (`thm:clairvoyant_main`, `arxiv-main.tex:277-282`)
and Section 4 (`general-error-arxiv.tex`) of `arXiv:2504.10743v1`, proved end-to-end under
standard Lean axioms.

## Main declarations

- `rgQuanta`, `rgPolicy`, `rgCost`: the Robust Gittins quantum list, continuous-time
  nonanticipatory scheduling policy, and expected total completion time (`alg: clairvoyant-alg`).
- `maxSupport_le_mul_of_alphaClose` and `rg_complete`: support bound and finite-time completion
  for every atom realization under `α`-closeness (`lem:clairvoyant_complete`).
- `workGain_eq_intervalIntegral`, `integral_add_tail_gt_workGain`, and
  `integral_add_tail_gt_workGain_dirac_two`: sharp interval-integral identity for `workGain`
  plus counterexample to the double-counted tail term at `general-error-arxiv.tex:124,128`.
- `termwise_workGain_lower_bound`: single-quantum investment lower bound
  (`clm: term-wise-lower-bd`).
- `block_scaled_cost_le` and `rgCost_le_cube_gippCost`: blockwise and total comparison
  `rgCost α μ_true μ_pred ≤ α ^ 3 * gippCost μ_pred μ_pred` (`lem:clairvoyant_compare`).
- `rgCost_le_pow_six_gippCost`: main theorem
  `rgCost α μ_true μ_pred ≤ α ^ 6 * gippCost μ_true μ_true` (`thm:clairvoyant_main`).
- `robustGittins_nonvacuous`: non-vacuity witness on heterogeneous 2-atom distributions on
  `Fin 2`.

## Source correspondence

Corresponds to `arxiv-main.tex` and
`general-error-arxiv.tex` (`arXiv:2504.10743v1`):

- `\label{alg: clairvoyant-alg}`: `rgQuanta`, `rgPolicy`, `rgCost`.
- `\label{lem:clairvoyant_complete}`: `maxSupport_le_mul_of_alphaClose`, `rg_complete`.
- `\label{clm: term-wise-lower-bd}`: `workGain_eq_intervalIntegral`,
  `termwise_workGain_lower_bound`.
- `\label{lem:clairvoyant_compare}`: `block_scaled_cost_le`, `rgCost_le_cube_gippCost`.
- `\label{thm:clairvoyant_main}`: `rgCost_le_pow_six_gippCost`.

## Formalization notes

In `general-error-arxiv.tex:124,128`, the derivation of `clm: term-wise-lower-bd` states
`𝔼[min(P - y, q) · 1_{P > y}] = ∫_0^q ℙ(P > y + t) dt + q · ℙ(P > y + q)`, double-counting the
tail contribution `+ q · ℙ(P > y + q)` which is already integrated over `[0, q]`. This module
refutes that identity (`integral_add_tail_gt_workGain`,
`integral_add_tail_gt_workGain_dirac_two`) and proves `clm: term-wise-lower-bd` via the sharp
identity `workGain_eq_intervalIntegral`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set ENNReal

namespace Papers.arxiv_2504_10743

/-! ### Definition of the Robust Gittins policy (`alg: clairvoyant-alg`) -/

/-- Ordered list of `α`-scaled Gittins quanta computed from predicted distributions `μ_pred`
(`alg: clairvoyant-alg`). -/
@[expose]
def rgQuanta {J : Type*} [Fintype J] (α : ℝ) (μ_pred : J → Measure ℝ) : List (Quantum J) :=
  scaledGippQuanta α μ_pred

lemma rgQuanta_def {J : Type*} [Fintype J] (α : ℝ) (μ_pred : J → Measure ℝ) :
    rgQuanta α μ_pred = scaledGippQuanta α μ_pred := rfl

@[simp]
lemma rgQuanta_one {J : Type*} [Fintype J] (μ_pred : J → Measure ℝ) :
    rgQuanta 1 μ_pred = gippQuanta μ_pred := rfl

/-- Continuous-time nonanticipatory Robust Gittins policy (`alg: clairvoyant-alg`) running each
predicted quantum for length `α * q` in the Gittins order of `μ_pred`. -/
@[expose]
def rgPolicy {J : Type*} [Fintype J] (α : ℝ) (μ_pred : J → Measure ℝ) :
    NonanticipatoryPolicy J :=
  quantumPolicy (rgQuanta α μ_pred)

lemma rgPolicy_def {J : Type*} [Fintype J] (α : ℝ) (μ_pred : J → Measure ℝ) :
    rgPolicy α μ_pred = quantumPolicy (rgQuanta α μ_pred) := rfl

@[simp]
lemma rgPolicy_one {J : Type*} [Fintype J] (μ_pred : J → Measure ℝ) :
    rgPolicy 1 μ_pred = gippPolicy μ_pred := rfl

@[simp]
lemma rgPolicy_y {J : Type*} [Fintype J] (α : ℝ) (μ_pred : J → Measure ℝ) :
    (rgPolicy α μ_pred).y = quantumWork (rgQuanta α μ_pred) := by
  rw [rgPolicy_def, quantumPolicy_y]

/-- Expected total completion time `RG(I*, Ihat)` of `rgPolicy α μ_pred` on true distributions
`μ_true`. -/
@[expose]
def rgCost {J : Type*} [Fintype J] (α : ℝ) (μ_true μ_pred : J → Measure ℝ) : ℝ≥0∞ :=
  expectedCost μ_true (rgPolicy α μ_pred)

lemma rgCost_def {J : Type*} [Fintype J] (α : ℝ) (μ_true μ_pred : J → Measure ℝ) :
    rgCost α μ_true μ_pred = expectedCost μ_true (rgPolicy α μ_pred) := rfl

@[simp]
lemma rgCost_one {J : Type*} [Fintype J] (μ_true μ_pred : J → Measure ℝ) :
    rgCost 1 μ_true μ_pred = gippCost μ_true μ_pred := rfl

/-! ### Completeness under `α`-closeness (`lem:clairvoyant_complete`) -/

/-- If `μ_true` and `μ_pred` are finitely supported nonnegative distributions and `α`-close, then
`maxSupport μ_true ≤ α * maxSupport μ_pred`. -/
theorem maxSupport_le_mul_of_alphaClose {α : ℝ} {μ_true μ_pred : Measure ℝ}
    (hμ_true : IsFiniteSupportNonnegDist μ_true)
    (hμ_pred : IsFiniteSupportNonnegDist μ_pred)
    (hclose : AlphaClose α μ_true μ_pred) :
    maxSupport μ_true ≤ α * maxSupport μ_pred := by
  have hprob_true : IsProbabilityMeasure μ_true := hμ_true.isProbabilityMeasure
  have hα : 1 ≤ α := hclose.one_le
  have hαpos : 0 < α := by linarith
  have hlow := hclose.lower_bound (nonneg_maxSupport hμ_pred)
  rw [measureReal_Ioi_maxSupport hμ_pred] at hlow
  have hmul : α * ((1 / α) * μ_true.real (Ioi (α * maxSupport μ_pred))) ≤ α * 0 :=
    mul_le_mul_of_nonneg_left hlow hαpos.le
  have hcancel : α * ((1 / α) * μ_true.real (Ioi (α * maxSupport μ_pred))) =
      μ_true.real (Ioi (α * maxSupport μ_pred)) := by
    field_simp [hαpos.ne']
  rw [hcancel, mul_zero] at hmul
  have htail0 : μ_true.real (Ioi (α * maxSupport μ_pred)) = 0 :=
    le_antisymm hmul measureReal_nonneg
  by_contra hlt
  push Not at hlt
  have hmem : maxSupport μ_true ∈ Ioi (α * maxSupport μ_pred) := hlt
  have hle : μ_true.real {maxSupport μ_true} ≤ μ_true.real (Ioi (α * maxSupport μ_pred)) :=
    measureReal_mono (Set.singleton_subset_iff.mpr hmem) (measure_ne_top μ_true _)
  have hpos : 0 < μ_true.real {maxSupport μ_true} :=
    (mem_atoms_iff_real hμ_true).mp (mem_atoms_maxSupport hμ_true)
  linarith

/-- **Lemma (`lem:clairvoyant_complete`)**: under `AlphaCloseFamily α μ_true μ_pred`, every atom
realization completes every job in finite time and `rgCost α μ_true μ_pred` is finite. -/
theorem rg_complete {J : Type*} [Fintype J] {α : ℝ} {μ_true μ_pred : J → Measure ℝ}
    (hμ_true : ∀ k, IsFiniteSupportNonnegDist (μ_true k))
    (hμ_pred : ∀ k, IsFiniteSupportNonnegDist (μ_pred k))
    (hclose : AlphaCloseFamily α μ_true μ_pred) :
    (∀ P, (∀ k, P k ∈ atoms (μ_true k)) →
      ∀ j, completionTime (rgPolicy α μ_pred).y P j < ⊤) ∧
      rgCost α μ_true μ_pred ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · intro P hP j
    have hα : 1 ≤ α := (hclose j).one_le
    have hα0 : 0 ≤ α := by linarith
    have hP0 : 0 ≤ P j := nonneg_of_mem_atoms (hμ_true j) (hP j)
    have hPmax : P j ≤ α * maxSupport (μ_pred j) :=
      (le_maxSupport_of_mem_atoms (hμ_true j) (hP j)).trans
        (maxSupport_le_mul_of_alphaClose (hμ_true j) (hμ_pred j) (hclose j))
    rw [rgPolicy_def, rgQuanta_def,
      completionTime_quantumPolicy_eq (scaledGippQuanta α μ_pred) hP0
        ((totalQuantumLen_scaledGippQuanta hμ_pred hα0 j).symm ▸ hPmax)]
    exact ENNReal.ofReal_lt_top
  · by_cases hJ : Nonempty J
    · obtain ⟨j₀⟩ := hJ
      have hα0 : 0 ≤ α := by linarith [(hclose j₀).one_le]
      have hcap : ∀ k, maxSupport (μ_true k) ≤ α * maxSupport (μ_pred k) := fun k ↦
        maxSupport_le_mul_of_alphaClose (hμ_true k) (hμ_pred k) (hclose k)
      rw [rgCost_def, rgPolicy_def, rgQuanta_def,
        expectedCost_scaledGipp_eq hμ_true hμ_pred hα0 hcap]
      exact ENNReal.ofReal_ne_top
    · have : IsEmpty J := not_nonempty_iff.mp hJ
      simp [rgCost_def, expectedCost_def]

/-! ### Sharp integral identity for `workGain` and tail double-counting counterexample -/

private lemma intervalIntegral_ite_lt {x y q c : ℝ} (hq : 0 ≤ q) :
    (∫ t in (0 : ℝ)..q, if y + t < x then c else 0) =
      if y < x then c * min (x - y) q else 0 := by
  rw [intervalIntegral.integral_of_le hq]
  have hind : (fun t : ℝ ↦ if y + t < x then c else 0) =
      (Iio (x - y)).indicator (fun _ ↦ c) := by
    ext t
    simp only [Set.indicator_apply, Set.mem_Iio]
    split_ifs <;> first | rfl | linarith
  rw [hind, setIntegral_indicator measurableSet_Iio]
  by_cases hyx : y < x
  · simp only [hyx, ↓reduceIte]
    rcases lt_or_ge q (x - y) with hqxy | hxyq
    · have hinter : Ioc 0 q ∩ Iio (x - y) = Ioc 0 q := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, and_iff_left_iff_imp]
        intro ⟨_, htq⟩
        exact lt_of_le_of_lt htq hqxy
      rw [hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hq, sub_zero,
        min_eq_right hqxy.le, mul_comm]
    · have hinter : Ioc 0 q ∩ Iio (x - y) = Ioo 0 (x - y) := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
        exact ⟨fun ⟨⟨h0, _⟩, hlt⟩ ↦ ⟨h0, hlt⟩,
          fun ⟨h0, hlt⟩ ↦ ⟨⟨h0, hlt.le.trans hxyq⟩, hlt⟩⟩
      rw [hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
        sub_zero, min_eq_left hxyq, mul_comm]
  · simp only [hyx, ↓reduceIte]
    have hinter : Ioc 0 q ∩ Iio (x - y) = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_empty_iff_false, iff_false, not_and]
      intro ⟨h0, _⟩
      linarith
    rw [hinter, setIntegral_empty]

/-- Sharp integral identity for `workGain` (`0 ≤ q`):
`workGain μ q y = ∫ t in 0..q, μ.real (Ioi (y + t))`. -/
theorem workGain_eq_intervalIntegral {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ)
    {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    workGain μ q y = ∫ t in (0 : ℝ)..q, μ.real (Ioi (y + t)) := by
  have hprob : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hrew : (fun t : ℝ ↦ μ.real (Ioi (y + t))) =
      fun t ↦ ∑ x ∈ atoms μ, (if y + t < x then μ.real {x} else 0) := by
    ext t
    rw [measureReal_Ioi_eq_sum_atoms h (y + t), Finset.sum_filter]
  have hint : ∀ x ∈ atoms μ,
      IntervalIntegrable (fun t : ℝ ↦ if y + t < x then μ.real {x} else 0) volume 0 q := by
    intro x _
    refine Antitone.intervalIntegrable fun a b hab ↦ ?_
    by_cases hb : y + b < x
    · have ha : y + a < x := by linarith
      simp [ha, hb]
    · by_cases ha : y + a < x
      · simp [ha, hb, measureReal_nonneg]
      · simp [ha, hb]
  rw [hrew, intervalIntegral.integral_finsetSum hint, workGain_eq_sum_atoms h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [intervalIntegral_ite_lt hq]

private lemma isFiniteSupportNonnegDist_dirac {c : ℝ} (hc : 0 ≤ c) :
    IsFiniteSupportNonnegDist (Measure.dirac c) := by
  refine ⟨⟨inferInstance, ?_⟩, {c}, ?_⟩
  · have hnot : c ∉ Iio (0 : ℝ) := by simp [hc]
    simp [Measure.dirac_apply' _ measurableSet_Iio, hnot]
  · simp

/-- **Counterexample to the tail double-counting step (`general-error-arxiv.tex:124,128`)**:
for all `y ≥ 0` and `q > 0`, adding `+ q * ℙ(P > y + q)` to `∫_0^q ℙ(P > y + t) dt` strictly
exceeds `workGain μ q y` on `μ = Measure.dirac (y + q + 1)`. -/
theorem integral_add_tail_gt_workGain {y q : ℝ} (hy : 0 ≤ y) (hq : 0 < q) :
    ∃ μ : Measure ℝ, IsFiniteSupportNonnegDist μ ∧
      workGain μ q y <
        (∫ t in (0 : ℝ)..q, μ.real (Ioi (y + t))) + q * μ.real (Ioi (y + q)) := by
  refine ⟨Measure.dirac (y + q + 1), isFiniteSupportNonnegDist_dirac (by linarith), ?_⟩
  have hμ := isFiniteSupportNonnegDist_dirac (c := y + q + 1) (by linarith)
  rw [workGain_eq_intervalIntegral hμ hq.le y]
  have hmem : y + q + 1 ∈ Ioi (y + q) := by simp only [mem_Ioi]; linarith
  have htail : (Measure.dirac (y + q + 1)).real (Ioi (y + q)) = 1 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi, hmem]
  rw [htail, mul_one]
  linarith

/-- Concrete instance of `integral_add_tail_gt_workGain` at `μ = Measure.dirac 2`, `y = 0`, and
`q = 1`, where `workGain = 1` while the double-counted RHS equals `2`. -/
theorem integral_add_tail_gt_workGain_dirac_two :
    IsFiniteSupportNonnegDist (Measure.dirac (2 : ℝ)) ∧
      workGain (Measure.dirac (2 : ℝ)) 1 0 <
        (∫ t in (0 : ℝ)..1, (Measure.dirac (2 : ℝ)).real (Ioi (0 + t))) +
          1 * (Measure.dirac (2 : ℝ)).real (Ioi (0 + 1)) := by
  have hμ := isFiniteSupportNonnegDist_dirac (c := (2 : ℝ)) (by norm_num)
  refine ⟨hμ, ?_⟩
  rw [workGain_eq_intervalIntegral hμ zero_le_one 0]
  have htail : (Measure.dirac (2 : ℝ)).real (Ioi ((0 : ℝ) + 1)) = 1 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
  rw [htail, mul_one]
  linarith

/-! ### Term-wise investment lower bound (`clm: term-wise-lower-bd`) -/

/-- Work-gain form of Claim `clm: term-wise-lower-bd`:
`(1 / α ^ 2) * workGain μ_true (α * q) (α * y) ≤ workGain μ_pred q y`. -/
theorem termwise_workGain_le_workGain {α q y : ℝ} {μ_true μ_pred : Measure ℝ}
    (hμ_true : IsFiniteSupportNonnegDist μ_true)
    (hμ_pred : IsFiniteSupportNonnegDist μ_pred)
    (hclose : AlphaClose α μ_true μ_pred)
    (hq : 0 ≤ q) (hy : 0 ≤ y) :
    (1 / α ^ 2) * workGain μ_true (α * q) (α * y) ≤ workGain μ_pred q y := by
  have hprob_true : IsProbabilityMeasure μ_true := hμ_true.isProbabilityMeasure
  have hprob_pred : IsProbabilityMeasure μ_pred := hμ_pred.isProbabilityMeasure
  have hα : 1 ≤ α := hclose.one_le
  have hαpos : 0 < α := by linarith
  have hαq : 0 ≤ α * q := mul_nonneg hαpos.le hq
  rw [workGain_eq_intervalIntegral hμ_true hαq (α * y),
    workGain_eq_intervalIntegral hμ_pred hq y]
  have hcomp :
      (∫ t in (0 : ℝ)..q, (1 / α) * μ_true.real (Ioi (α * (y + t)))) =
        (1 / α ^ 2) * ∫ u in (0 : ℝ)..(α * q), μ_true.real (Ioi (α * y + u)) := by
    rw [intervalIntegral.integral_const_mul]
    have hmul : (fun t : ℝ ↦ μ_true.real (Ioi (α * (y + t)))) =
        fun t : ℝ ↦ μ_true.real (Ioi (α * y + α * t)) := by
      ext t; rw [mul_add]
    rw [hmul, intervalIntegral.integral_comp_mul_left
      (fun u ↦ μ_true.real (Ioi (α * y + u))) hαpos.ne']
    simp only [mul_zero, smul_eq_mul, ← one_div]
    ring
  rw [← hcomp]
  have hint_l : IntervalIntegrable (fun t : ℝ ↦ (1 / α) * μ_true.real (Ioi (α * (y + t))))
      volume 0 q := by
    refine Antitone.intervalIntegrable fun a b hab ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact measureReal_Ioi_anti μ_true (mul_le_mul_of_nonneg_left (by linarith) hαpos.le)
  have hint_r : IntervalIntegrable (fun t : ℝ ↦ μ_pred.real (Ioi (y + t))) volume 0 q := by
    refine Antitone.intervalIntegrable fun a b hab ↦ ?_
    exact measureReal_Ioi_anti μ_pred (by linarith)
  refine intervalIntegral.integral_mono_on hq hint_l hint_r fun t ht ↦ ?_
  exact hclose.lower_bound (by linarith [ht.1])

/-- **Claim (`clm: term-wise-lower-bd`)**:
for any `α`-close nonnegative finitely-supported distributions `μ_true, μ_pred` and `q, y ≥ 0`,
`(1 / α ^ 2) * workGain μ_true (α * q) (α * y) ≤ μ_pred.real (Ioi y) * investment μ_pred q y`. -/
theorem termwise_workGain_lower_bound {α q y : ℝ} {μ_true μ_pred : Measure ℝ}
    (hμ_true : IsFiniteSupportNonnegDist μ_true)
    (hμ_pred : IsFiniteSupportNonnegDist μ_pred)
    (hclose : AlphaClose α μ_true μ_pred)
    (hq : 0 ≤ q) (hy : 0 ≤ y) :
    (1 / α ^ 2) * workGain μ_true (α * q) (α * y) ≤
      μ_pred.real (Ioi y) * investment μ_pred q y := by
  have hprob_pred : IsProbabilityMeasure μ_pred := hμ_pred.isProbabilityMeasure
  rw [mul_investment_eq_workGain q y]
  exact termwise_workGain_le_workGain hμ_true hμ_pred hclose hq hy

/-! ### Blockwise comparison (`lem:clairvoyant_compare`) -/

private lemma integral_indicator_scaledQuantumContrib_self {J : Type*} [Fintype J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k))
    {α : ℝ} {j : J} {y : ℝ} {iq : IndexedQuantum J}
    (hjob : iq.job = j) (hstart : iq.start = y) :
    (∫ P, (Ioi (α * y)).indicator (fun _ ↦ scaledQuantumContrib α iq P) (P j) ∂jobMeasure μ) =
      workGain (μ j) (α * iq.len) (α * y) := by
  classical
  have hprob : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ (hμ k).isProbabilityMeasure
  rw [integral_jobMeasure_eq_sum_piFinset hμ]
  let φ : J → ℝ → ℝ := fun m x ↦
    (μ m).real {x} *
      (if m = j then (Ioi (α * y)).indicator (fun z ↦ min (z - α * y) (α * iq.len)) x else 1)
  have hterm_eq : ∀ P : J → ℝ,
      (∏ m : J, (μ m).real {P m}) *
        (Ioi (α * y)).indicator (fun _ ↦ scaledQuantumContrib α iq P) (P j) =
      ∏ m : J, φ m (P m) := by
    intro P
    dsimp [φ]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    have hsq : scaledQuantumContrib α iq P =
        (Ioi (α * iq.start)).indicator
          (fun x ↦ min (x - α * iq.start) (α * iq.len)) (P iq.job) := rfl
    rw [hsq, hjob, hstart]
    by_cases hx : α * y < P j <;> simp [Set.indicator, hx]
  simp_rw [hterm_eq]
  rw [← Finset.prod_univ_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hj_sum : ∑ x ∈ atoms (μ j), φ j x = workGain (μ j) (α * iq.len) (α * y) := by
    simp only [φ, ↓reduceIte]
    rw [workGain_eq_sum_atoms (hμ j), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : α * y < x
    · have hmem : x ∈ Ioi (α * y) := hx
      simp [Set.indicator, hmem, hx]
    · have hnot : x ∉ Ioi (α * y) := hx
      simp [Set.indicator, hnot, hx]
  have hrest : ∏ m ∈ Finset.univ.erase j, ∑ x ∈ atoms (μ m), φ m x = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    simp only [φ, hmj, ↓reduceIte, mul_one]
    exact sum_atoms_real (hμ m)
  rw [hj_sum, hrest, mul_one]

private lemma gippOrder_iq_nonneg {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k)) {iq : IndexedQuantum J}
    (hiq : iq ∈ gippOrder μ) :
    0 ≤ iq.start ∧ 0 < iq.len := by
  have hm := (mem_gippOrder_iff μ iq).mp hiq
  simp only [jobIndexedQuanta_def, List.mem_mapIdx] at hm
  rcases hm with ⟨idx, hidx, heq⟩
  have hprops := (jobQuantumPairs_support_and_complete (hμ iq.job)).1 _ (List.getElem_mem hidx)
  have hstart_eq : iq.start = ((jobQuantumPairs (μ iq.job)).take idx |>.map Prod.snd).sum := by
    rw [← congrArg IndexedQuantum.start heq]
    exact jobQuantumPairs_start_eq_sum (hμ iq.job) idx hidx
  have hlen_eq : iq.len = ((jobQuantumPairs (μ iq.job))[idx]'hidx).2 :=
    (congrArg IndexedQuantum.len heq).symm
  refine ⟨?_, hlen_eq ▸ hprops.1⟩
  rw [hstart_eq]
  refine List.sum_nonneg fun r hr ↦ ?_
  rcases List.mem_map.mp hr with ⟨yq, hyq, rfl⟩
  exact ((jobQuantumPairs_support_and_complete (hμ iq.job)).1 yq
    ((List.take_sublist _ _).subset hyq)).1.le

private lemma jobStart_nonneg {μ : Measure ℝ} (hμ : IsFiniteSupportNonnegDist μ) (idx : ℕ) :
    0 ≤ jobStart μ idx := by
  rw [jobStart_def]
  split_ifs with hidx
  · rw [jobQuantumPairs_start_eq_sum hμ idx hidx]
    refine List.sum_nonneg fun r hr ↦ ?_
    rcases List.mem_map.mp hr with ⟨yq, hyq, rfl⟩
    exact ((jobQuantumPairs_support_and_complete hμ).1 yq
      ((List.take_sublist _ _).subset hyq)).1.le
  · exact nonneg_maxSupport hμ

private lemma gippBlock_sublist_order {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J)
    (idx : ℕ) : (gippBlock μ j idx).Sublist (gippOrder μ) := by
  cases idx with
  | zero => exact List.take_sublist _ _
  | succ k => exact (List.take_sublist _ _).trans (List.drop_sublist _ _)

private lemma workGain_nonneg {μ : Measure ℝ} (hμ : IsFiniteSupportNonnegDist μ) {q : ℝ}
    (hq : 0 ≤ q) (y : ℝ) : 0 ≤ workGain μ q y := by
  rw [workGain_eq_sum_atoms hμ]
  exact Finset.sum_nonneg fun x hx ↦
    mul_nonneg measureReal_nonneg (le_min (by linarith [(Finset.mem_filter.mp hx).2]) hq)

/-- **Blockwise bound (`eq: Eij-final-bd`)**: for every job `j` and quantum index `idx`, the
`α`-scaled block contribution over `gippBlock μ_pred j idx` under `jobMeasure μ_true` is at most
`α ^ 3` times the unscaled block contribution under `jobMeasure μ_pred`. -/
theorem block_scaled_cost_le {J : Type*} [Fintype J] {α : ℝ}
    {μ_true μ_pred : J → Measure ℝ}
    (hμ_true : ∀ k, IsFiniteSupportNonnegDist (μ_true k))
    (hμ_pred : ∀ k, IsFiniteSupportNonnegDist (μ_pred k))
    (hclose : AlphaCloseFamily α μ_true μ_pred)
    (j : J) {idx : ℕ} (hidx : idx < numQuanta (μ_pred j)) :
    ((gippBlock μ_pred j idx).map fun iq ↦
      ∫ P, (Ioi (α * jobStart (μ_pred j) idx)).indicator
        (fun _ ↦ scaledQuantumContrib α iq P) (P j) ∂jobMeasure μ_true).sum ≤
    α ^ 3 * ((gippBlock μ_pred j idx).map fun iq ↦
      ∫ P, (Ioi (jobStart (μ_pred j) idx)).indicator
        (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ_pred).sum := by
  have hα : 1 ≤ α := (hclose j).one_le
  have hαpos : 0 < α := by linarith
  have hblk := mem_gippBlock_job_eq_iff hμ_pred j hidx
  have hy_nn : 0 ≤ jobStart (μ_pred j) idx := jobStart_nonneg (hμ_pred j) idx
  have hprob_true : ∀ k, IsProbabilityMeasure (μ_true k) :=
    fun k ↦ (hμ_true k).isProbabilityMeasure
  have hprob_pred : ∀ k, IsProbabilityMeasure (μ_pred k) :=
    fun k ↦ (hμ_pred k).isProbabilityMeasure
  have hlist : ∀ L : List (IndexedQuantum J),
      (∀ iq ∈ L, iq ∈ gippOrder μ_pred) →
      (∀ iq ∈ L, iq.job = j → iq.start = jobStart (μ_pred j) idx) →
      (L.map fun iq ↦
        ∫ P, (Ioi (α * jobStart (μ_pred j) idx)).indicator
          (fun _ ↦ scaledQuantumContrib α iq P) (P j) ∂jobMeasure μ_true).sum ≤
      α ^ 3 * (L.map fun iq ↦
        ∫ P, (Ioi (jobStart (μ_pred j) idx)).indicator
          (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ_pred).sum := by
    intro L hL_ord hL_self
    induction L with
    | nil => simp
    | cons iq iqs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hiq_ord : iq ∈ gippOrder μ_pred := hL_ord iq (List.mem_cons_self ..)
      obtain ⟨hiq_start0, hiq_len_pos⟩ := gippOrder_iq_nonneg hμ_pred hiq_ord
      have hterm_le :
          (∫ P, (Ioi (α * jobStart (μ_pred j) idx)).indicator
            (fun _ ↦ scaledQuantumContrib α iq P) (P j) ∂jobMeasure μ_true) ≤
          α ^ 3 * (∫ P, (Ioi (jobStart (μ_pred j) idx)).indicator
            (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ_pred) := by
        have hwg_bd : workGain (μ_true iq.job) (α * iq.len) (α * iq.start) ≤
            α ^ 2 * workGain (μ_pred iq.job) iq.len iq.start := by
          have hlow := termwise_workGain_le_workGain (hμ_true iq.job) (hμ_pred iq.job)
            (hclose iq.job) hiq_len_pos.le hiq_start0
          have hmul :
              α ^ 2 * ((1 / α ^ 2) * workGain (μ_true iq.job) (α * iq.len) (α * iq.start)) ≤
                α ^ 2 * workGain (μ_pred iq.job) iq.len iq.start :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
          have hcancel :
              α ^ 2 * ((1 / α ^ 2) * workGain (μ_true iq.job) (α * iq.len) (α * iq.start)) =
                workGain (μ_true iq.job) (α * iq.len) (α * iq.start) := by
            field_simp [hαpos.ne']
          rwa [hcancel] at hmul
        by_cases hqj : iq.job = j
        · have hstart : iq.start = jobStart (μ_pred j) idx :=
            hL_self iq (List.mem_cons_self ..) hqj
          rw [integral_indicator_scaledQuantumContrib_self hμ_true hqj hstart,
            integral_indicator_scaledQuantumContrib_of_eq hμ_pred hqj hstart]
          have hwg_nn : 0 ≤ workGain (μ_pred j) iq.len (jobStart (μ_pred j) idx) :=
            workGain_nonneg (hμ_pred j) hiq_len_pos.le _
          have hpow : α ^ 2 ≤ α ^ 3 := by nlinarith
          have h1 : workGain (μ_true j) (α * iq.len) (α * jobStart (μ_pred j) idx) ≤
              α ^ 2 * workGain (μ_pred j) iq.len (jobStart (μ_pred j) idx) := by
            simpa [hqj, hstart] using hwg_bd
          exact h1.trans (mul_le_mul_of_nonneg_right hpow hwg_nn)
        · rw [integral_indicator_scaledQuantumContrib_of_ne hμ_true hqj,
            integral_indicator_scaledQuantumContrib_of_ne hμ_pred hqj, one_mul, one_mul]
          have htail_bd : (μ_true j).real (Ioi (α * jobStart (μ_pred j) idx)) ≤
              α * (μ_pred j).real (Ioi (jobStart (μ_pred j) idx)) := by
            have hlow := (hclose j).lower_bound hy_nn
            have hmul : α * ((1 / α) * (μ_true j).real (Ioi (α * jobStart (μ_pred j) idx))) ≤
                α * (μ_pred j).real (Ioi (jobStart (μ_pred j) idx)) :=
              mul_le_mul_of_nonneg_left hlow hαpos.le
            have hcancel : α * ((1 / α) * (μ_true j).real (Ioi (α * jobStart (μ_pred j) idx))) =
                (μ_true j).real (Ioi (α * jobStart (μ_pred j) idx)) := by
              field_simp [hαpos.ne']
            rwa [hcancel] at hmul
          have hwg_nn_true : 0 ≤ workGain (μ_true iq.job) (α * iq.len) (α * iq.start) :=
            workGain_nonneg (hμ_true iq.job) (mul_nonneg hαpos.le hiq_len_pos.le) _
          calc
            (μ_true j).real (Ioi (α * jobStart (μ_pred j) idx)) *
                workGain (μ_true iq.job) (α * iq.len) (α * iq.start)
              ≤ (α * (μ_pred j).real (Ioi (jobStart (μ_pred j) idx))) *
                  workGain (μ_true iq.job) (α * iq.len) (α * iq.start) :=
                mul_le_mul_of_nonneg_right htail_bd hwg_nn_true
            _ ≤ (α * (μ_pred j).real (Ioi (jobStart (μ_pred j) idx))) *
                  (α ^ 2 * workGain (μ_pred iq.job) iq.len iq.start) :=
                mul_le_mul_of_nonneg_left hwg_bd (mul_nonneg hαpos.le measureReal_nonneg)
            _ = α ^ 3 * ((μ_pred j).real (Ioi (jobStart (μ_pred j) idx)) *
                  workGain (μ_pred iq.job) iq.len iq.start) := by ring
      exact add_le_add hterm_le
        (ih (fun x hx ↦ hL_ord x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hL_self x (List.mem_cons_of_mem _ hx)))
  refine hlist (gippBlock μ_pred j idx)
    (fun iq hiq ↦ (gippBlock_sublist_order μ_pred j idx).subset hiq) ?_
  intro iq hiq hqj
  rw [hblk.2.2 iq hiq hqj]
  have hidx_len : idx < (jobQuantumPairs (μ_pred j)).length :=
    (numQuanta_def _).symm ▸ hidx
  simp only [jobIndexedQuanta_def, List.getElem_mapIdx, jobStart_def, hidx_len, ↓reduceDIte]

/-- **Lemma (`lem:clairvoyant_compare`)**:
for any `α`-close pair `(μ_true, μ_pred)` of families of finitely-supported nonnegative
distributions, `rgCost α μ_true μ_pred ≤ ENNReal.ofReal (α ^ 3) * gippCost μ_pred μ_pred`. -/
theorem rgCost_le_cube_gippCost {J : Type*} [Fintype J] {α : ℝ}
    {μ_true μ_pred : J → Measure ℝ}
    (hμ_true : ∀ k, IsFiniteSupportNonnegDist (μ_true k))
    (hμ_pred : ∀ k, IsFiniteSupportNonnegDist (μ_pred k))
    (hclose : AlphaCloseFamily α μ_true μ_pred) :
    rgCost α μ_true μ_pred ≤ ENNReal.ofReal (α ^ 3) * gippCost μ_pred μ_pred := by
  by_cases hJ : Nonempty J
  · obtain ⟨j₀⟩ := hJ
    have hα : 1 ≤ α := (hclose j₀).one_le
    have hα0 : 0 ≤ α := by linarith
    have hα3 : 0 ≤ α ^ 3 := pow_nonneg hα0 3
    have hcap : ∀ k, maxSupport (μ_true k) ≤ α * maxSupport (μ_pred k) := fun k ↦
      maxSupport_le_mul_of_alphaClose (hμ_true k) (hμ_pred k) (hclose k)
    rw [rgCost_def, rgPolicy_def, rgQuanta_def,
      expectedCost_scaledGipp_eq hμ_true hμ_pred hα0 hcap,
      gippCost_eq_sum_expectation hμ_pred,
      ← ENNReal.ofReal_mul hα3]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun idx hidx ↦ ?_
    exact block_scaled_cost_le hμ_true hμ_pred hclose j (Finset.mem_range.mp hidx)
  · have : IsEmpty J := not_nonempty_iff.mp hJ
    simp [rgCost_def, expectedCost_def]

/-! ### Main Theorem (`thm:clairvoyant_main`) and non-vacuity witness -/

/-- **Theorem (`thm:clairvoyant_main`)**:
for any `α`-close pair `(μ_true, μ_pred)` of families of finitely-supported nonnegative job-size
distributions, the Robust Gittins policy `rgPolicy α μ_pred` achieves expected total completion
time at most `α ^ 6` times the optimal expected total completion time `gippCost μ_true μ_true`.
-/
theorem rgCost_le_pow_six_gippCost {J : Type*} [Fintype J] {α : ℝ}
    {μ_true μ_pred : J → Measure ℝ}
    (hμ_true : ∀ k, IsFiniteSupportNonnegDist (μ_true k))
    (hμ_pred : ∀ k, IsFiniteSupportNonnegDist (μ_pred k))
    (hclose : AlphaCloseFamily α μ_true μ_pred) :
    rgCost α μ_true μ_pred ≤ ENNReal.ofReal (α ^ 6) * gippCost μ_true μ_true := by
  by_cases hJ : Nonempty J
  · obtain ⟨j₀⟩ := hJ
    have hα0 : 0 ≤ α := by linarith [(hclose j₀).one_le]
    have hα3 : 0 ≤ α ^ 3 := pow_nonneg hα0 3
    have hsymm : AlphaCloseFamily α μ_pred μ_true := alphaCloseFamily_symm hclose
    have hpow6 : α ^ 3 * α ^ 3 = α ^ 6 := by ring
    calc
      rgCost α μ_true μ_pred
        ≤ ENNReal.ofReal (α ^ 3) * gippCost μ_pred μ_pred :=
          rgCost_le_cube_gippCost hμ_true hμ_pred hclose
      _ ≤ ENNReal.ofReal (α ^ 3) * rgCost α μ_pred μ_true := by
          gcongr
          exact gippCost_le_expectedCost hμ_pred (rgPolicy α μ_true)
      _ ≤ ENNReal.ofReal (α ^ 3) * (ENNReal.ofReal (α ^ 3) * gippCost μ_true μ_true) := by
          gcongr
          exact rgCost_le_cube_gippCost hμ_pred hμ_true hsymm
      _ = ENNReal.ofReal (α ^ 6) * gippCost μ_true μ_true := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hα3, hpow6]
  · have : IsEmpty J := not_nonempty_iff.mp hJ
    simp [rgCost_def, expectedCost_def]

private lemma isFiniteSupportNonnegDist_two_atoms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsFiniteSupportNonnegDist
      (ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b) := by
  let μ : Measure ℝ :=
    ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hadd : μ univ = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      simp [μ]
    rw [hadd, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨⟨hprob, ?_⟩, {a, b}, ?_⟩
  · have ha_not : a ∉ Iio (0 : ℝ) := by simp [ha]
    have hb_not : b ∉ Iio (0 : ℝ) := by simp [hb]
    simp [Measure.dirac_apply' _ measurableSet_Iio, ha_not, hb_not]
  · have ha_not : a ∉ ({a, b} : Set ℝ)ᶜ := by simp
    have hb_not : b ∉ ({a, b} : Set ℝ)ᶜ := by simp
    simp [ha_not, hb_not]

private lemma two_atoms_real_Ioi {a b x : ℝ} :
    (ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b).real
      (Ioi x) =
      (1 / 2) * (if x < a then 1 else 0) + (1 / 2) * (if x < b then 1 else 0) := by
  let μ₁ := ENNReal.ofReal (1 / 2) • Measure.dirac a
  let μ₂ := ENNReal.ofReal (1 / 2) • Measure.dirac b
  have hne1 : μ₁ (Ioi x) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hne2 : μ₂ (Ioi x) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  change (μ₁ + μ₂).real (Ioi x) = _
  rw [measureReal_def, add_apply, ENNReal.toReal_add hne1 hne2]
  simp only [μ₁, μ₂, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_apply, Set.mem_Ioi, Pi.one_apply]
  by_cases hxa : x < a <;> by_cases hxb : x < b <;> simp [hxa, hxb]

private lemma ofReal_le_completionTime {J : Type*} [Fintype J] (π : NonanticipatoryPolicy J)
    (P : J → ℝ) (j : J) :
    ENNReal.ofReal (P j) ≤ completionTime π.y P j := by
  rw [completionTime_def]
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  have hlip := π.lip_job (NNReal.coe_nonneg t) P j
  rw [π.zero_left 0 le_rfl P j, sub_zero, sub_zero] at hlip
  have hle : P j ≤ (t : ℝ) := ht.trans hlip
  exact ENNReal.ofReal_le_ofReal hle |>.trans (by simp)

/-- Non-vacuity witness for `rgCost_le_pow_six_gippCost`: there exist `α > 1` (`α = 2`) and
distinct `α`-close heterogeneous 2-atom instances `μ_true ≠ μ_pred` on `Fin 2` satisfying all
standing hypotheses with `0 < gippCost μ_true μ_true` and
`rgCost α μ_true μ_pred ≤ ENNReal.ofReal (α ^ 6) * gippCost μ_true μ_true`. -/
theorem robustGittins_nonvacuous :
    ∃ α : ℝ, 1 < α ∧ ∃ μ_true μ_pred : Fin 2 → Measure ℝ,
      (∀ k, IsFiniteSupportNonnegDist (μ_true k)) ∧
      (∀ k, IsFiniteSupportNonnegDist (μ_pred k)) ∧
      AlphaCloseFamily α μ_true μ_pred ∧
      μ_true ≠ μ_pred ∧
      0 < gippCost μ_true μ_true ∧
      rgCost α μ_true μ_pred ≤ ENNReal.ofReal (α ^ 6) * gippCost μ_true μ_true := by
  let w : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  let μ_true : Fin 2 → Measure ℝ := fun k ↦ match k with
    | ⟨0, _⟩ => w • Measure.dirac 2 + w • Measure.dirac 4
    | ⟨1, _⟩ => w • Measure.dirac 1 + w • Measure.dirac 3
  let μ_pred : Fin 2 → Measure ℝ := fun k ↦ match k with
    | ⟨0, _⟩ => w • Measure.dirac 1 + w • Measure.dirac 4
    | ⟨1, _⟩ => w • Measure.dirac 2 + w • Measure.dirac 3
  have hμ_true : ∀ k, IsFiniteSupportNonnegDist (μ_true k) := by
    intro k
    fin_cases k
    · exact isFiniteSupportNonnegDist_two_atoms (by norm_num) (by norm_num)
    · exact isFiniteSupportNonnegDist_two_atoms (by norm_num) (by norm_num)
  have hμ_pred : ∀ k, IsFiniteSupportNonnegDist (μ_pred k) := by
    intro k
    fin_cases k
    · exact isFiniteSupportNonnegDist_two_atoms (by norm_num) (by norm_num)
    · exact isFiniteSupportNonnegDist_two_atoms (by norm_num) (by norm_num)
  have hclose : AlphaCloseFamily 2 μ_true μ_pred := by
    intro k
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    fin_cases k <;>
    · dsimp [μ_true, μ_pred, w]
      rw [two_atoms_real_Ioi, two_atoms_real_Ioi, two_atoms_real_Ioi]
      constructor <;> split_ifs <;> linarith
  have hne : μ_true ≠ μ_pred := by
    intro heq
    have h0 := congrArg (fun f ↦ f 0 {1}) heq
    have h1 : (μ_true 0) {1} = 0 := by
      simp [μ_true, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))]
    have h2 : (μ_pred 0) {1} = w := by
      simp [μ_pred, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))]
    rw [h1, h2] at h0
    have hw : w ≠ 0 := by simp [w]
    exact hw h0.symm
  have hpos : 0 < gippCost μ_true μ_true := by
    have hprob_true : ∀ k, IsProbabilityMeasure (μ_true k) :=
      fun k ↦ (hμ_true k).isProbabilityMeasure
    let P₀ : Fin 2 → ℝ := ![2, 1]
    have hP0_meas : 0 < jobMeasure μ_true {P₀} := by
      rw [jobMeasure_def, Measure.pi_singleton, Fin.prod_univ_two]
      have h0 : μ_true 0 {P₀ 0} = w := by
        simp [μ_true, P₀, Measure.dirac_apply' _ (measurableSet_singleton _)]
      have h1 : μ_true 1 {P₀ 1} = w := by
        simp [μ_true, P₀, Measure.dirac_apply' _ (measurableSet_singleton _)]
      rw [h0, h1]
      positivity
    have hP0_ct : ENNReal.ofReal 2 ≤ completionTime (gippPolicy μ_true).y P₀ 0 := by
      simpa [P₀] using ofReal_le_completionTime (gippPolicy μ_true) P₀ 0
    have hsing : jobMeasure μ_true {P₀} * ENNReal.ofReal 2 ≤
        ∫⁻ P, completionTime (gippPolicy μ_true).y P 0 ∂jobMeasure μ_true := by
      have h1 : jobMeasure μ_true {P₀} * ENNReal.ofReal 2 ≤
          jobMeasure μ_true {P₀} * completionTime (gippPolicy μ_true).y P₀ 0 := by
        gcongr
      have h2 : jobMeasure μ_true {P₀} * completionTime (gippPolicy μ_true).y P₀ 0 =
          ∫⁻ P in ({P₀} : Set (Fin 2 → ℝ)),
            completionTime (gippPolicy μ_true).y P 0 ∂jobMeasure μ_true := by
        rw [lintegral_singleton, mul_comm]
      have h3 : (∫⁻ P in ({P₀} : Set (Fin 2 → ℝ)),
            completionTime (gippPolicy μ_true).y P 0 ∂jobMeasure μ_true) ≤
          ∫⁻ P, completionTime (gippPolicy μ_true).y P 0 ∂jobMeasure μ_true :=
        setLIntegral_le_lintegral _ _
      exact h1.trans (h2.le.trans h3)
    have hcost_ge : (∫⁻ P, completionTime (gippPolicy μ_true).y P 0 ∂jobMeasure μ_true) ≤
        gippCost μ_true μ_true := by
      rw [gippCost_def, expectedCost_def, Fin.sum_univ_two]
      exact le_self_add
    exact lt_of_lt_of_le (ENNReal.mul_pos hP0_meas.ne' (by norm_num)) (hsing.trans hcost_ge)
  exact ⟨2, by norm_num, μ_true, μ_pred, hμ_true, hμ_pred, hclose, hne, hpos,
    rgCost_le_pow_six_gippCost hμ_true hμ_pred hclose⟩

end Papers.arxiv_2504_10743
