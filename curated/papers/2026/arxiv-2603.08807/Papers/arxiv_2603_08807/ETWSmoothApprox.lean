module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Time warping with Hellinger
   elasticity", arXiv:2603.08807 (v1), https://arxiv.org/abs/2603.08807. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2603_08807.ElasticTimeWarping
public import Papers.arxiv_2603_08807.SimilarityCoefficient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth Diffeomorphism Realization for Elastic Time Warping

This module constructs smooth ($C^1$) breakpoint-preserving diffeomorphisms in `Diff01`
approximating piecewise linear interlacing paths arbitrarily closely in the Hellinger
similarity integral, used to prove sharp attainment of `etwV` in
`Papers.arxiv_2603_08807.ETWOptimality`.

## Main declarations

* `trapBump`: continuous piecewise-linear trapezoidal bump supported on $[a, b]$.
* `WarpingSeg`, `SegsWellFormed`: contiguous strictly increasing partition segments matching
  $[0, 1]$ to $[0, 1]$.
* `exists_diff01_realizing_segs`: $C^1$ diffeomorphism in `Diff01` hitting every segment
  endpoint and attaining at least fraction $\theta \in (0, 1)$ of the linear-slope integral.
* `WarpingSeg.InsideGrids`, `InterlacingPath.toWarpingSegs`, `toWarpingSegs_wellFormed`,
  `toWarpingSegs_insideGrids`, `toWarpingSegs_matchesMap`, `toWarpingSegs_score_ge`:
  flattening of an `InterlacingPath` into strictly positive-slope segments inside grid blocks.
-/

public section

namespace Papers.arxiv_2603_08807

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Trapezoidal bump function -/

/-- Continuous piecewise-linear trapezoidal bump on $[a, b]$ with ramp width $\delta > 0$,
equal to $0$ outside $(a, b)$ and equal to $1$ on $[a + \delta, b - \delta]$. -/
noncomputable def trapBump (a b δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - a) / δ) ((b - t) / δ)))

/-- Unfolding lemma for `trapBump`. -/
theorem trapBump_def (a b δ t : ℝ) :
    trapBump a b δ t = max 0 (min 1 (min ((t - a) / δ) ((b - t) / δ))) := by rfl

/-- Continuity of `trapBump a b δ` on $\mathbb{R}$. -/
theorem trapBump_continuous (a b δ : ℝ) : Continuous (trapBump a b δ) := by
  rw [show trapBump a b δ = fun t => max 0 (min 1 (min ((t - a) / δ) ((b - t) / δ))) from
    funext (trapBump_def a b δ)]
  exact continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const δ).min
      ((continuous_const.sub continuous_id).div_const δ)))

/-- Non-negativity of `trapBump`. -/
theorem trapBump_nonneg (a b δ t : ℝ) : 0 ≤ trapBump a b δ t := by
  rw [trapBump_def]; exact le_max_left _ _

/-- Upper bound `trapBump ≤ 1`. -/
theorem trapBump_le_one (a b δ t : ℝ) : trapBump a b δ t ≤ 1 := by
  rw [trapBump_def]; exact max_le zero_le_one (min_le_left _ _)

/-- `trapBump a b δ t = 0` for $t \le a$ when $0 < \delta$. -/
theorem trapBump_eq_zero_of_le_left {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) :
    trapBump a b δ t = 0 := by
  rw [trapBump_def]
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)))

/-- `trapBump a b δ t = 0` for $b \le t$ when $0 < \delta$. -/
theorem trapBump_eq_zero_of_right_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : b ≤ t) :
    trapBump a b δ t = 0 := by
  rw [trapBump_def]
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)))

/-- `trapBump a b δ t = 1` on $[a + \delta, b - \delta]$ when $0 < \delta$. -/
theorem trapBump_eq_one_of_mem_Icc {a b δ t : ℝ} (hδ : 0 < δ) (ht₁ : a + δ ≤ t)
    (ht₂ : t ≤ b - δ) : trapBump a b δ t = 1 := by
  rw [trapBump_def, min_eq_left (le_min ((one_le_div hδ).mpr (by linarith))
    ((one_le_div hδ).mpr (by linarith))), max_eq_right zero_le_one]

/-- Exact integral of `trapBump a b δ` on $[a, b]$ when $0 < \delta$ and $2\delta \le b - a$. -/
theorem integral_trapBump_eq {a b δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ b - a) :
    ∫ t in a..b, trapBump a b δ t = (b - a) - δ := by
  have hc := trapBump_continuous a b δ
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a (a + δ) (μ := volume)) (hc.intervalIntegrable (a + δ) b)
  have h23 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (a + δ) (b - δ) (μ := volume)) (hc.intervalIntegrable (b - δ) b)
  have hleft : ∫ t in a..(a + δ), trapBump a b δ t = δ / 2 := by
    have hcongr : EqOn (trapBump a b δ) (fun t => (t - a) / δ) (uIcc a (a + δ)) := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      have h0 : 0 ≤ (t - a) / δ := div_nonneg (sub_nonneg.mpr ht.1) hδ.le
      have h1 : (t - a) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [ht.2])
      have h2 : 1 ≤ (b - t) / δ := (one_le_div hδ).mpr (by linarith [ht.2])
      rw [trapBump_def, min_eq_left (h1.trans h2), min_eq_right h1, max_eq_right h0]
    have hF : ∀ t ∈ uIcc a (a + δ),
        HasDerivAt (fun s => (s - a) ^ 2 / (2 * δ)) ((t - a) / δ) t := fun t _ => by
      refine ((((hasDerivAt_id t).sub_const a).pow 2).div_const (2 * δ)).congr_deriv ?_
      simp only [id_eq]; field_simp [hδ.ne']; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_id.sub continuous_const).div_const δ).intervalIntegrable _ _)]
    field_simp [hδ.ne']; ring
  have hmid : ∫ t in (a + δ)..(b - δ), trapBump a b δ t = (b - a) - 2 * δ := by
    have hcongr : EqOn (trapBump a b δ) (fun _ => (1 : ℝ)) (uIcc (a + δ) (b - δ)) := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht; exact trapBump_eq_one_of_mem_Icc hδ ht.1 ht.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]; ring
  have hright : ∫ t in (b - δ)..b, trapBump a b δ t = δ / 2 := by
    have hcongr : EqOn (trapBump a b δ) (fun t => (b - t) / δ) (uIcc (b - δ) b) := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      have h0 : 0 ≤ (b - t) / δ := div_nonneg (sub_nonneg.mpr ht.2) hδ.le
      have h1 : (b - t) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [ht.1])
      have h2 : 1 ≤ (t - a) / δ := (one_le_div hδ).mpr (by linarith [ht.1])
      rw [trapBump_def, min_eq_right (h1.trans h2), min_eq_right h1, max_eq_right h0]
    have hF : ∀ t ∈ uIcc (b - δ) b,
        HasDerivAt (fun s => -((b - s) ^ 2 / (2 * δ))) ((b - t) / δ) t := fun t _ => by
      refine (((((hasDerivAt_const t b).sub (hasDerivAt_id t)).pow 2).div_const
        (2 * δ)).neg).congr_deriv ?_
      change -((2 * (b - t) ^ 1 * (0 - 1)) / (2 * δ)) = (b - t) / δ
      field_simp [hδ.ne']; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_const.sub continuous_id).div_const δ).intervalIntegrable _ _)]
    field_simp [hδ.ne']; ring
  linarith

/-! ### Warping segments and $C^1$ realization -/

/-- A piecewise-linear warping segment mapping $[a_L, a_R]$ onto $[b_L, b_R]$ within grid
block `(fIdx, gIdx)`. -/
structure WarpingSeg where
  /-- Left time endpoint $a_L$. -/ aL : ℝ
  /-- Right time endpoint $a_R$. -/ aR : ℝ
  /-- Left target endpoint $b_L$. -/ bL : ℝ
  /-- Right target endpoint $b_R$. -/ bR : ℝ
  /-- Index $i$ of the $f$-subinterval $[s_i, s_{i+1})$. -/ fIdx : ℕ
  /-- Index $j$ of the $g$-subinterval $[t_j, t_{j+1})$. -/ gIdx : ℕ

/-- Contiguous chain condition ensuring `segs` partitions $[startA, endA]$ and $[startB, endB]$
into strictly nondegenerate intervals. -/
def SegsWellFormed (segs : List WarpingSeg) (startA endA startB endB : ℝ) : Prop :=
  match segs with
  | [] => startA = endA ∧ startB = endB
  | seg :: rest => seg.aL < seg.aR ∧ seg.bL < seg.bR ∧ seg.aL = startA ∧
      seg.bL = startB ∧ SegsWellFormed rest seg.aR endA seg.bR endB

/-- Empty list well-formedness characterization. -/
@[simp] theorem SegsWellFormed_nil (sA eA sB eB : ℝ) :
    SegsWellFormed [] sA eA sB eB ↔ sA = eA ∧ sB = eB := Iff.rfl

/-- Cons well-formedness characterization. -/
@[simp] theorem SegsWellFormed_cons (seg : WarpingSeg) (rest : List WarpingSeg)
    (sA eA sB eB : ℝ) : SegsWellFormed (seg :: rest) sA eA sB eB ↔
      seg.aL < seg.aR ∧ seg.bL < seg.bR ∧ seg.aL = sA ∧ seg.bL = sB ∧
        SegsWellFormed rest seg.aR eA seg.bR eB := Iff.rfl

/-- Concatenation of contiguous well-formed segment lists is well-formed. -/
theorem SegsWellFormed.append {s₁ s₂ : List WarpingSeg} {a b e c d f : ℝ}
    (h₁ : SegsWellFormed s₁ a b c d) (h₂ : SegsWellFormed s₂ b e d f) :
    SegsWellFormed (s₁ ++ s₂) a e c f := by
  induction s₁ generalizing a c with
  | nil => rcases h₁ with ⟨rfl, rfl⟩; exact h₂
  | cons _ _ ih => rcases h₁ with ⟨ha, hb, rfl, rfl, hr⟩; exact ⟨ha, hb, rfl, rfl, ih hr⟩

/-- Endpoint ordering $startA \le endA$ and $startB \le endB$ for well-formed segments. -/
theorem SegsWellFormed.start_le_end {segs : List WarpingSeg} {sA eA sB eB : ℝ}
    (h : SegsWellFormed segs sA eA sB eB) : sA ≤ eA ∧ sB ≤ eB := by
  induction segs generalizing sA sB with
  | nil => rcases h with ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
  | cons _ _ ih =>
    rcases h with ⟨ha, hb, rfl, rfl, hr⟩
    exact ⟨ha.le.trans (ih hr).1, hb.le.trans (ih hr).2⟩

/-- Bounds on every segment appearing in a well-formed segment list. -/
theorem SegsWellFormed.mem_bounds {segs : List WarpingSeg} {sA eA sB eB : ℝ}
    (h : SegsWellFormed segs sA eA sB eB) {seg : WarpingSeg} (hs : seg ∈ segs) :
    seg.aL < seg.aR ∧ seg.bL < seg.bR ∧ sA ≤ seg.aL ∧ seg.aR ≤ eA ∧
      sB ≤ seg.bL ∧ seg.bR ≤ eB := by
  induction segs generalizing sA sB with
  | nil => cases hs
  | cons _ _ ih =>
    rcases h with ⟨ha, hb, rfl, rfl, hr⟩
    rcases List.mem_cons.mp hs with rfl | hm
    · exact ⟨ha, hb, le_rfl, hr.start_le_end.1, le_rfl, hr.start_le_end.2⟩
    · rcases ih hr hm with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, ha.le.trans h3, h4, hb.le.trans h5, h6⟩

/-- Telescoping of an interval integral along a well-formed segment list. -/
theorem SegsWellFormed.integral_eq_sum {segs : List WarpingSeg} {sA eA sB eB : ℝ}
    (h : SegsWellFormed segs sA eA sB eB) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume sA eA) :
    ∫ u in sA..eA, f u = (segs.map fun s => ∫ u in s.aL..s.aR, f u).sum := by
  induction segs generalizing sA sB with
  | nil => rcases h with ⟨rfl, rfl⟩; simp
  | cons s _ ih =>
    rcases h with ⟨ha, _, rfl, rfl, hr⟩; have hle := hr.start_le_end.1
    have hf₁ : IntervalIntegrable f volume s.aL s.aR := hf.mono_set (by
      rw [uIcc_of_le ha.le, uIcc_of_le (ha.le.trans hle)]; exact Icc_subset_Icc_right hle)
    have hf₂ : IntervalIntegrable f volume s.aR eA := hf.mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le (ha.le.trans hle)]; exact Icc_subset_Icc_left ha.le)
    rw [List.map_cons, List.sum_cons, ← ih hr hf₂,
      intervalIntegral.integral_add_adjacent_intervals hf₁ hf₂]

private noncomputable def listMinPos (f : WarpingSeg → ℝ) : List WarpingSeg → ℝ
  | [] => 1 | [s] => f s | s :: t :: r => min (f s) (listMinPos f (t :: r))

private lemma listMinPos_pos (f : WarpingSeg → ℝ) :
    ∀ l : List WarpingSeg, (∀ s ∈ l, 0 < f s) → 0 < listMinPos f l
  | [], _ => zero_lt_one | [s], h => h s (by simp)
  | s :: t :: r, h => lt_min (h s (by simp))
      (listMinPos_pos f (t :: r) fun u hu => h u (List.mem_cons_of_mem s hu))

private lemma listMinPos_le (f : WarpingSeg → ℝ) :
    ∀ l : List WarpingSeg, ∀ s ∈ l, listMinPos f l ≤ f s
  | [], _, hs => by cases hs
  | [t], s, hs => by simp only [List.mem_singleton] at hs; subst hs; exact le_rfl
  | _ :: u :: r, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hm
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (listMinPos_le f (u :: r) s hm)

/-- Peak height on a segment so that `c₀ + (segBumpHeight c₀ δ seg - c₀) * trapBump`
integrates to `seg.bR - seg.bL` over `[seg.aL, seg.aR]`. -/
noncomputable def segBumpHeight (c₀ δ : ℝ) (seg : WarpingSeg) : ℝ :=
  ((seg.bR - seg.bL) - c₀ * δ) / ((seg.aR - seg.aL) - δ)

/-- Unfolding lemma for `segBumpHeight`. -/
theorem segBumpHeight_def (c₀ δ : ℝ) (seg : WarpingSeg) :
    segBumpHeight c₀ δ seg = ((seg.bR - seg.bL) - c₀ * δ) / ((seg.aR - seg.aL) - δ) := by rfl

/-- Global continuous positive derivative built from trapezoidal bumps over `segs`. -/
noncomputable def smoothDeriv (segs : List WarpingSeg) (c₀ δ t : ℝ) : ℝ :=
  c₀ + (segs.map fun s => (segBumpHeight c₀ δ s - c₀) * trapBump s.aL s.aR δ t).sum

/-- Unfolding lemma for `smoothDeriv`. -/
theorem smoothDeriv_def (segs : List WarpingSeg) (c₀ δ t : ℝ) :
    smoothDeriv segs c₀ δ t =
      c₀ + (segs.map fun s => (segBumpHeight c₀ δ s - c₀) * trapBump s.aL s.aR δ t).sum := by
  rfl

private lemma smoothDeriv_continuous (segs : List WarpingSeg) (c₀ δ : ℝ) :
    Continuous (smoothDeriv segs c₀ δ) := by
  suffices Continuous (fun t =>
      c₀ + (segs.map fun s => (segBumpHeight c₀ δ s - c₀) * trapBump s.aL s.aR δ t).sum) by
    simpa only [funext (smoothDeriv_def segs c₀ δ)] using this
  refine continuous_const.add ?_
  induction segs with
  | nil => simp [continuous_const]
  | cons s _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul (trapBump_continuous s.aL s.aR δ)).add ih

private lemma segBumpHeight_gt_slope {c₀ δ : ℝ} (hδ : 0 < δ) {seg : WarpingSeg}
    (hL : 2 * δ < seg.aR - seg.aL) (hc₀ : c₀ < (seg.bR - seg.bL) / (seg.aR - seg.aL)) :
    (seg.bR - seg.bL) / (seg.aR - seg.aL) < segBumpHeight c₀ δ seg := by
  have h1 : c₀ * (seg.aR - seg.aL) < seg.bR - seg.bL := (lt_div_iff₀ (by linarith)).mp hc₀
  rw [segBumpHeight_def, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma sum_bump_eq_zero_of_le_start {segs : List WarpingSeg} {sA eA sB eB c₀ δ t : ℝ}
    (hδ : 0 < δ) (hwf : SegsWellFormed segs sA eA sB eB) (ht : t ≤ sA) :
    (segs.map fun s => (segBumpHeight c₀ δ s - c₀) * trapBump s.aL s.aR δ t).sum = 0 := by
  induction segs generalizing sA sB with
  | nil => simp
  | cons _ _ ih =>
    rcases hwf with ⟨ha, _, rfl, _, hr⟩; simp only [List.map_cons, List.sum_cons]
    rw [trapBump_eq_zero_of_le_left hδ ht, mul_zero, zero_add]; exact ih hr (ht.trans ha.le)

private lemma sum_bump_eq_of_mem_Icc {segs : List WarpingSeg} {sA eA sB eB c₀ δ t : ℝ}
    (hδ : 0 < δ) (hwf : SegsWellFormed segs sA eA sB eB) {seg : WarpingSeg} (hseg : seg ∈ segs)
    (ht : t ∈ Icc seg.aL seg.aR) :
    (segs.map fun s => (segBumpHeight c₀ δ s - c₀) * trapBump s.aL s.aR δ t).sum =
      (segBumpHeight c₀ δ seg - c₀) * trapBump seg.aL seg.aR δ t := by
  induction segs generalizing sA sB with
  | nil => cases hseg
  | cons _ _ ih =>
    rcases hwf with ⟨_, _, _, _, hr⟩; simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hseg with rfl | hm
    · rw [sum_bump_eq_zero_of_le_start hδ hr ht.2, add_zero]
    · rw [trapBump_eq_zero_of_right_le hδ ((hr.mem_bounds hm).2.2.1.trans ht.1), mul_zero,
        zero_add]; exact ih hr hm

private lemma segsWellFormed_sum_subB {segs : List WarpingSeg} {sA eA sB eB : ℝ}
    (h : SegsWellFormed segs sA eA sB eB) : (segs.map fun s => s.bR - s.bL).sum = eB - sB := by
  induction segs generalizing sA sB with
  | nil => rcases h with ⟨_, rfl⟩; simp
  | cons _ _ ih =>
    rcases h with ⟨_, _, rfl, rfl, hr⟩; simp only [List.map_cons, List.sum_cons, ih hr]; ring

private lemma segsWellFormed_integral_endpoints {segs : List WarpingSeg} {sA eA sB eB : ℝ}
    (h : SegsWellFormed segs sA eA sB eB) {f : ℝ → ℝ} (hf : Continuous f)
    (hseg : ∀ s ∈ segs, ∫ u in s.aL..s.aR, f u = s.bR - s.bL) :
    ∀ seg ∈ segs, (∫ u in sA..seg.aL, f u = seg.bL - sB) ∧
      (∫ u in sA..seg.aR, f u = seg.bR - sB) := by
  induction segs generalizing sA sB with
  | nil => intro _ hs; cases hs
  | cons s _ ih =>
    rcases h with ⟨_, _, rfl, rfl, hr⟩; intro seg hm
    have hs_int : ∫ u in s.aL..s.aR, f u = s.bR - s.bL := hseg s (by simp)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨by simp, hs_int⟩
    · obtain ⟨hL, hR⟩ := ih hr (fun u hu => hseg u (List.mem_cons_of_mem s hu)) seg hm'
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable s.aL s.aR (μ := volume)) (hf.intervalIntegrable s.aR seg.aL)
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable s.aL s.aR (μ := volume)) (hf.intervalIntegrable s.aR seg.aR)
      exact ⟨by linarith, by linarith⟩

/-- Construct a $C^1$ diffeomorphism in `Diff01` realizing every segment breakpoint of
`segs : List WarpingSeg` (with `SegsWellFormed segs 0 1 0 1`) and attaining at least
fraction $\theta \in (0, 1)$ of the linear-slope Hellinger integral on every segment. -/
theorem exists_diff01_realizing_segs (segs : List WarpingSeg)
    (hwf : SegsWellFormed segs 0 1 0 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ α : Diff01, ∀ seg ∈ segs, α seg.aL = seg.bL ∧ α seg.aR = seg.bR ∧
      θ * Real.sqrt ((seg.aR - seg.aL) * (seg.bR - seg.bL)) ≤
        ∫ t in seg.aL..seg.aR, Real.sqrt (α.deriv01 t) := by
  have hsp : ∀ s ∈ segs, 0 < (s.bR - s.bL) / (s.aR - s.aL) := fun s hs =>
    div_pos (sub_pos.mpr (hwf.mem_bounds hs).2.1) (sub_pos.mpr (hwf.mem_bounds hs).1)
  have hlp : ∀ s ∈ segs, 0 < s.aR - s.aL := fun s hs => sub_pos.mpr (hwf.mem_bounds hs).1
  set minS := listMinPos (fun s => (s.bR - s.bL) / (s.aR - s.aL)) segs
  set minL := listMinPos (fun s => s.aR - s.aL) segs
  set c₀ := minS / 2; set δ := ((1 - θ) / 2) * minL
  have hc₀_pos : 0 < c₀ := half_pos (listMinPos_pos _ segs hsp)
  have hc₀_lt : ∀ s ∈ segs, c₀ < (s.bR - s.bL) / (s.aR - s.aL) := fun s hs => by
    have := listMinPos_le (fun u => (u.bR - u.bL) / (u.aR - u.aL)) segs s hs
    have := listMinPos_pos (fun u => (u.bR - u.bL) / (u.aR - u.aL)) segs hsp
    have : c₀ = minS / 2 := rfl; linarith
  have hδ_pos : 0 < δ := mul_pos (half_pos (sub_pos.mpr hθ1)) (listMinPos_pos _ segs hlp)
  have h2δ_le : ∀ s ∈ segs, 2 * δ ≤ (1 - θ) * (s.aR - s.aL) := fun s hs => by
    have hmin := listMinPos_le (fun u => u.aR - u.aL) segs s hs
    calc 2 * δ = (1 - θ) * minL := by dsimp [δ]; ring
      _ ≤ (1 - θ) * (s.aR - s.aL) := mul_le_mul_of_nonneg_left hmin (sub_pos.mpr hθ1).le
  have h2δ_lt : ∀ s ∈ segs, 2 * δ < s.aR - s.aL := fun s hs => by
    have := mul_lt_mul_of_pos_right (show 1 - θ < 1 by linarith) (hlp s hs)
    linarith [h2δ_le s hs]
  have hh_gt : ∀ s ∈ segs, (s.bR - s.bL) / (s.aR - s.aL) < segBumpHeight c₀ δ s :=
    fun s hs => segBumpHeight_gt_slope hδ_pos (h2δ_lt s hs) (hc₀_lt s hs)
  set p := smoothDeriv segs c₀ δ
  have hp_cont := smoothDeriv_continuous segs c₀ δ
  have hp_pos : ∀ t, 0 < p t := fun t => by
    have hnn : 0 ≤ (segs.map fun s =>
        (segBumpHeight c₀ δ s - c₀) * trapBump s.aL s.aR δ t).sum :=
      List.sum_nonneg fun y hy => by
        rw [List.mem_map] at hy; rcases hy with ⟨s, hs, rfl⟩
        exact mul_nonneg (sub_nonneg.mpr ((hc₀_lt s hs).trans (hh_gt s hs)).le)
          (trapBump_nonneg _ _ _ _)
    rw [show p t = c₀ + _ from smoothDeriv_def segs c₀ δ t]; linarith
  have hp_on_seg : ∀ s ∈ segs, ∀ t ∈ Icc s.aL s.aR,
      p t = c₀ + (segBumpHeight c₀ δ s - c₀) * trapBump s.aL s.aR δ t := fun s hs t ht => by
    dsimp [p]; rw [smoothDeriv_def, sum_bump_eq_of_mem_Icc hδ_pos hwf hs ht]
  have hp_int_seg : ∀ s ∈ segs, ∫ t in s.aL..s.aR, p t = s.bR - s.bL := fun s hs => by
    have hcongr : EqOn p (fun t => c₀ + (segBumpHeight c₀ δ s - c₀) * trapBump s.aL s.aR δ t)
        (uIcc s.aL s.aR) := fun t ht => by
      rw [uIcc_of_le (hwf.mem_bounds hs).1.le] at ht; exact hp_on_seg s hs t ht
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add
        intervalIntegrable_const
        (((trapBump_continuous s.aL s.aR δ).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_trapBump_eq hδ_pos (h2δ_lt s hs).le, segBumpHeight_def]
    have hLδ : (s.aR - s.aL) - δ ≠ 0 := by linarith [h2δ_lt s hs]
    field_simp [hLδ]; ring
  let F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, p u
  have hF1 : F 1 = 1 := by
    dsimp [F]; rw [hwf.integral_eq_sum (hp_cont.intervalIntegrable 0 1),
      show (segs.map fun s => ∫ u in s.aL..s.aR, p u) = segs.map fun s => s.bR - s.bL from
        List.map_congr_left hp_int_seg, segsWellFormed_sum_subB hwf, sub_zero]
  have hF_derivW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (p t) (Icc 0 1) t := fun t _ =>
    (intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable 0 t)
      (hp_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hp_cont.continuousAt).hasDerivWithinAt
  have hF_eq : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin F (Icc 0 1) t = p t := fun t ht =>
    (hF_derivW t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  let α : Diff01 := Diff01.ofC1On F intervalIntegral.integral_same hF1
    (Diff01.contDiffOn_one_Icc_iff.mpr ⟨fun t ht => (hF_derivW t ht).differentiableWithinAt,
      hp_cont.continuousOn.congr fun t ht => hF_eq t ht⟩)
    fun t ht => by rw [hF_eq t ht]; exact hp_pos t
  refine ⟨α, fun seg hseg => ?_⟩
  have hb := hwf.mem_bounds hseg
  obtain ⟨hFL, hFR⟩ := segsWellFormed_integral_endpoints hwf hp_cont hp_int_seg seg hseg
  refine ⟨?_, ?_, ?_⟩
  · dsimp [α]; rw [Diff01.ofC1On_apply_of_mem _ _ _ _ _ ⟨hb.2.2.1, hb.1.le.trans hb.2.2.2.1⟩]
    exact hFL.trans (sub_zero _)
  · dsimp [α]; rw [Diff01.ofC1On_apply_of_mem _ _ _ _ _ ⟨hb.2.2.1.trans hb.1.le, hb.2.2.2.1⟩]
    exact hFR.trans (sub_zero _)
  · have hsub01 : Icc seg.aL seg.aR ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hb.2.2.1 hb.2.2.2.1
    have hcongr : EqOn (fun t => Real.sqrt (α.deriv01 t)) (fun t => Real.sqrt (p t))
        (uIcc seg.aL seg.aR) := fun t ht => by
      rw [uIcc_of_le hb.1.le] at ht
      dsimp [α]; rw [Diff01.deriv01_ofC1On _ _ _ _ _ (hsub01 ht), hF_eq t (hsub01 ht)]
    have hm : seg.aL + δ ≤ seg.aR - δ := by linarith [h2δ_lt seg hseg]
    have hmono_int : (∫ t in (seg.aL + δ)..(seg.aR - δ), Real.sqrt (p t)) ≤
        ∫ t in seg.aL..seg.aR, Real.sqrt (p t) :=
      intervalIntegral.integral_mono_interval (by linarith) hm (by linarith)
        (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        ((Real.continuous_sqrt.comp hp_cont).intervalIntegrable _ _)
    set L := seg.aR - seg.aL; set S := seg.bR - seg.bL
    have hconst_le : (∫ _ in (seg.aL + δ)..(seg.aR - δ), Real.sqrt (S / L)) ≤
        ∫ t in (seg.aL + δ)..(seg.aR - δ), Real.sqrt (p t) := by
      refine intervalIntegral.integral_mono_on hm intervalIntegrable_const
        ((Real.continuous_sqrt.comp hp_cont).intervalIntegrable _ _) fun t ht => ?_
      rw [hp_on_seg seg hseg t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        trapBump_eq_one_of_mem_Icc hδ_pos ht.1 ht.2, mul_one, add_sub_cancel]
      exact Real.sqrt_le_sqrt (hh_gt seg hseg).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_le
    have hLp : 0 < L := sub_pos.mpr hb.1
    have hprod_eq : (θ * L) * Real.sqrt (S / L) = θ * Real.sqrt (L * S) := by
      calc (θ * L) * Real.sqrt (S / L)
        _ = θ * (Real.sqrt (L ^ 2) * Real.sqrt (S / L)) := by
          rw [Real.sqrt_sq hLp.le]; ring
        _ = θ * Real.sqrt (L ^ 2 * (S / L)) := by
          rw [← Real.sqrt_mul (sq_nonneg L)]
        _ = θ * Real.sqrt (L * S) := by
          congr 2; field_simp [hLp.ne']
    rw [intervalIntegral.integral_congr hcongr, ← hprod_eq]
    exact (mul_le_mul_of_nonneg_right (by have := h2δ_le seg hseg; dsimp [L] at *; linarith)
      (Real.sqrt_nonneg _)).trans (hconst_le.trans hmono_int)

/-! ### Path-to-segment flattening -/

/-- A segment lies inside the single grid block `(seg.fIdx, seg.gIdx)` of `tsF` and `tsG`. -/
def WarpingSeg.InsideGrids {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (seg : WarpingSeg) : Prop :=
  seg.fIdx < n ∧ seg.gIdx < m ∧
    tsG.grid.pt seg.gIdx ≤ seg.aL ∧ seg.aR ≤ tsG.grid.pt (seg.gIdx + 1) ∧
    tsF.grid.pt seg.fIdx ≤ seg.bL ∧ seg.bR ≤ tsF.grid.pt (seg.fIdx + 1)

/-- Unfolding lemma for `WarpingSeg.InsideGrids`. -/
theorem WarpingSeg.InsideGrids_def {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (seg : WarpingSeg) :
    seg.InsideGrids tsF tsG ↔ seg.fIdx < n ∧ seg.gIdx < m ∧
      tsG.grid.pt seg.gIdx ≤ seg.aL ∧ seg.aR ≤ tsG.grid.pt (seg.gIdx + 1) ∧
      tsF.grid.pt seg.fIdx ≤ seg.bL ∧ seg.bR ≤ tsF.grid.pt (seg.fIdx + 1) := Iff.rfl

/-- Constant evaluation of `tsG` and `tsF ∘ α` on `(seg.aL, seg.aR)` when `α` matches
`seg`'s endpoints. -/
theorem eval_eq_valAt_on_seg {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α : Diff01) (seg : WarpingSeg)
    (hIn : seg.InsideGrids tsF tsG) (hL : α seg.aL = seg.bL) (hR : α seg.aR = seg.bR)
    {τ : ℝ} (hτ : τ ∈ Ioo seg.aL seg.aR) :
    tsG.eval τ = tsG.valAt seg.gIdx ∧ tsF.eval (α τ) = tsF.valAt seg.fIdx := by
  rw [WarpingSeg.InsideGrids_def] at hIn
  exact ⟨tsG.eval_of_mem_Ioo_pt hIn.2.1
      ⟨lt_of_le_of_lt hIn.2.2.1 hτ.1, lt_of_lt_of_le hτ.2 hIn.2.2.2.1⟩,
    tsF.eval_of_mem_Ioo_pt hIn.1
      ⟨lt_of_le_of_lt hIn.2.2.2.2.1 (hL ▸ α.strictMono hτ.1),
        lt_of_lt_of_le (hR ▸ α.strictMono hτ.2) hIn.2.2.2.2.2⟩⟩

private noncomputable def stepADτ {X : Type*} {n m : ℕ} (tsF : TimeSeries X n)
    (tsG : TimeSeries X m) (C : X → X → ℝ) (η : ℝ) (i₀ j₀ k l : ℕ) : ℝ :=
  let dt := tsG.grid.pt (j₀ + 1) - tsG.grid.pt j₀
  let ds := fun r => tsF.grid.pt (i₀ + r + 1) - tsF.grid.pt (i₀ + r)
  let c := fun r => C (tsF.valAt (i₀ + r)) (tsG.valAt j₀)
  (1 - η) * caseAOptimalSubinterval dt ds c k l + η * (dt / k)

private noncomputable def stepATau {X : Type*} {n m : ℕ} (tsF : TimeSeries X n)
    (tsG : TimeSeries X m) (C : X → X → ℝ) (η : ℝ) (i₀ j₀ k r : ℕ) : ℝ :=
  tsG.grid.pt j₀ + ∑ l ∈ Finset.range r, stepADτ tsF tsG C η i₀ j₀ k l

private noncomputable def stepASeg {X : Type*} {n m : ℕ} (tsF : TimeSeries X n)
    (tsG : TimeSeries X m) (C : X → X → ℝ) (η : ℝ) (i₀ j₀ k l : ℕ) : WarpingSeg :=
  { aL := stepATau tsF tsG C η i₀ j₀ k l, aR := stepATau tsF tsG C η i₀ j₀ k (l + 1),
    bL := tsF.grid.pt (i₀ + l), bR := tsF.grid.pt (i₀ + (l + 1)), fIdx := i₀ + l, gIdx := j₀ }

private noncomputable def stepBSlope {X : Type*} {n m : ℕ} (tsF : TimeSeries X n)
    (tsG : TimeSeries X m) (C : X → X → ℝ) (η : ℝ) (i₀ j₀ p l : ℕ) : ℝ :=
  let ds := tsF.grid.pt (i₀ + 1) - tsF.grid.pt i₀
  let dt := fun r => tsG.grid.pt (j₀ + r + 1) - tsG.grid.pt (j₀ + r)
  let c := fun r => C (tsF.valAt i₀) (tsG.valAt (j₀ + r))
  (1 - η) * caseBOptimalSlope ds dt c p l + η * (ds / (tsG.grid.pt (j₀ + p) - tsG.grid.pt j₀))

private noncomputable def stepBB {X : Type*} {n m : ℕ} (tsF : TimeSeries X n)
    (tsG : TimeSeries X m) (C : X → X → ℝ) (η : ℝ) (i₀ j₀ p r : ℕ) : ℝ :=
  tsF.grid.pt i₀ + ∑ l ∈ Finset.range r,
    (tsG.grid.pt (j₀ + l + 1) - tsG.grid.pt (j₀ + l)) * stepBSlope tsF tsG C η i₀ j₀ p l

private noncomputable def stepBSeg {X : Type*} {n m : ℕ} (tsF : TimeSeries X n)
    (tsG : TimeSeries X m) (C : X → X → ℝ) (η : ℝ) (i₀ j₀ p l : ℕ) : WarpingSeg :=
  { aL := tsG.grid.pt (j₀ + l), aR := tsG.grid.pt (j₀ + (l + 1)),
    bL := stepBB tsF tsG C η i₀ j₀ p l, bR := stepBB tsF tsG C η i₀ j₀ p (l + 1),
    fIdx := i₀, gIdx := j₀ + l }

/-- Flattening of `P : InterlacingPath i j` into positive-slope segments obtained by convex
interpolation (`η ∈ (0, 1)`) between optimal DP slopes and uniform slopes. -/
noncomputable def InterlacingPath.toWarpingSegs {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (η : ℝ) :
    {i j : ℕ} → InterlacingPath i j → List WarpingSeg
  | _, _, .nil => []
  | _, _, .stepA (i₀ := i₀) (j₀ := j₀) (k := k) _ _ _ prev =>
    prev.toWarpingSegs tsF tsG C η ++ (List.range k).map (stepASeg tsF tsG C η i₀ j₀ k)
  | _, _, .stepB (i₀ := i₀) (j₀ := j₀) (p := p) _ _ _ prev =>
    prev.toWarpingSegs tsF tsG C η ++ (List.range p).map (stepBSeg tsF tsG C η i₀ j₀ p)

private lemma list_map_range_sum (f : ℕ → ℝ) :
    ∀ k : ℕ, ((List.range k).map f).sum = ∑ l ∈ Finset.range k, f l
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, list_map_range_sum f k, Finset.sum_range_succ]

private lemma segsWellFormed_map_range (g : ℕ → WarpingSeg) (A B : ℕ → ℝ) :
    ∀ k : ℕ, (∀ l < k, (g l).aL < (g l).aR ∧ (g l).bL < (g l).bR ∧
      (g l).aL = A l ∧ (g l).aR = A (l + 1) ∧ (g l).bL = B l ∧ (g l).bR = B (l + 1)) →
      SegsWellFormed ((List.range k).map g) (A 0) (A k) (B 0) (B k)
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, h => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hk := h k (Nat.lt_succ_self k)
    exact (segsWellFormed_map_range g A B k fun l hl => h l (Nat.lt_succ_of_lt hl)).append
      ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.2.1, hk.2.2.2.1, hk.2.2.2.2.2⟩

private lemma stepASegs_spec {X : Type*} {n m : ℕ} (tsF : TimeSeries X n)
    (tsG : TimeSeries X m) (C : X → X → ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {i₀ j₀ k : ℕ} (hk : 1 ≤ k) (hik : i₀ + k ≤ n) (hj : j₀ + 1 ≤ m) :
    let segs := (List.range k).map (stepASeg tsF tsG C η i₀ j₀ k)
    SegsWellFormed segs (tsG.grid.pt j₀) (tsG.grid.pt (j₀ + 1))
      (tsF.grid.pt i₀) (tsF.grid.pt (i₀ + k)) ∧
    (∀ seg ∈ segs, seg.InsideGrids tsF tsG) ∧
    (∀ α : Diff01, (∀ seg ∈ segs, α seg.aL = seg.bL ∧ α seg.aR = seg.bR) →
      α (tsG.grid.pt (j₀ + 1)) = tsF.grid.pt (i₀ + k)) ∧
    ((∀ x y, 0 ≤ C x y) → Real.sqrt (1 - η) * etwF tsF tsG C k (i₀ + k) (j₀ + 1) ≤
      (segs.map fun seg => C (tsF.valAt seg.fIdx) (tsG.valAt seg.gIdx) *
        Real.sqrt ((seg.aR - seg.aL) * (seg.bR - seg.bL))).sum) := by
  intro segs
  set dt := tsG.grid.pt (j₀ + 1) - tsG.grid.pt j₀
  set ds : ℕ → ℝ := fun r => tsF.grid.pt (i₀ + r + 1) - tsF.grid.pt (i₀ + r)
  set c : ℕ → ℝ := fun r => C (tsF.valAt (i₀ + r)) (tsG.valAt j₀)
  have hdt : 0 < dt := tsG.grid.step_pos (by omega)
  have hds_nn : ∀ r, 0 ≤ ds r := fun r => sub_nonneg.mpr (tsF.grid.pt_mono (Nat.le_succ _))
  have hdτ_pos : ∀ l < k, 0 < stepADτ tsF tsG C η i₀ j₀ k l := fun l hl => by
    have h1 := mul_nonneg (sub_pos.mpr hη1).le
      (caseA_optimal_subintervals_nonneg hdt.le ds c hl fun r _ => hds_nn r)
    have h2 : 0 < η * (dt / k) := mul_pos hη0 (div_pos hdt (Nat.cast_pos.mpr hk))
    dsimp [stepADτ]; linarith
  have hτ_end : stepATau tsF tsG C η i₀ j₀ k k = tsG.grid.pt (j₀ + 1) := by
    dsimp [stepATau, stepADτ]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [caseA_optimal_subintervals_sum _ _ _ hk,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hwf := segsWellFormed_map_range (stepASeg tsF tsG C η i₀ j₀ k)
      (stepATau tsF tsG C η i₀ j₀ k) (fun l => tsF.grid.pt (i₀ + l)) k fun l hl =>
        ⟨by dsimp [stepASeg, stepATau]; rw [Finset.sum_range_succ]; linarith [hdτ_pos l hl],
         tsF.grid.pt_strictMonoOn (by omega) (by omega), rfl, rfl, rfl, rfl⟩
    rw [show stepATau tsF tsG C η i₀ j₀ k 0 = tsG.grid.pt j₀ by simp [stepATau], hτ_end] at hwf
    exact hwf
  · intro seg hmem; rw [List.mem_map] at hmem; rcases hmem with ⟨l, hl, rfl⟩
    rw [List.mem_range] at hl; dsimp [stepASeg]
    have hmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ k →
        stepATau tsF tsG C η i₀ j₀ k r₁ ≤ stepATau tsF tsG C η i₀ j₀ k r₂ := fun r₁ r₂ h₁ h₂ =>
      add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h₁)
        fun r hr _ => (hdτ_pos r ((Finset.mem_range.mp hr).trans_le h₂)).le) _
    exact ⟨by dsimp only; omega, by dsimp only; omega,
      by simpa [stepATau] using hmono 0 l (Nat.zero_le l) hl.le,
      by simpa [hτ_end] using hmono (l + 1) k hl le_rfl, le_rfl, by rw [Nat.add_assoc]⟩
  · intro α hseg
    have hR := (hseg _ (List.mem_map_of_mem (List.mem_range.mpr (show k - 1 < k by omega)))).2
    dsimp [stepASeg] at hR; rw [Nat.sub_add_cancel hk, hτ_end] at hR; exact hR
  · intro hC; dsimp only [segs]; rw [List.map_map, Function.comp_def]
    rw [list_map_range_sum]
    have hstep : Real.sqrt (1 - η) * ∑ l ∈ Finset.range k,
        c l * Real.sqrt (ds l * caseAOptimalSubinterval dt ds c k l) ≤
        ∑ l ∈ Finset.range k, C (tsF.valAt (stepASeg tsF tsG C η i₀ j₀ k l).fIdx)
          (tsG.valAt (stepASeg tsF tsG C η i₀ j₀ k l).gIdx) *
          Real.sqrt (((stepASeg tsF tsG C η i₀ j₀ k l).aR -
            (stepASeg tsF tsG C η i₀ j₀ k l).aL) *
            ((stepASeg tsF tsG C η i₀ j₀ k l).bR -
              (stepASeg tsF tsG C η i₀ j₀ k l).bL)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl => ?_; rw [Finset.mem_range] at hl
      dsimp only [stepASeg]
      have hdiff : stepATau tsF tsG C η i₀ j₀ k (l + 1) - stepATau tsF tsG C η i₀ j₀ k l =
          stepADτ tsF tsG C η i₀ j₀ k l := by
        dsimp [stepATau]; rw [Finset.sum_range_succ]; ring
      rw [hdiff, show i₀ + (l + 1) = i₀ + l + 1 by omega]
      have hdτ_ge : (1 - η) * caseAOptimalSubinterval dt ds c k l ≤
          stepADτ tsF tsG C η i₀ j₀ k l := by
        have : 0 ≤ η * (dt / k) := mul_nonneg hη0.le (div_nonneg hdt.le (Nat.cast_nonneg k))
        dsimp [stepADτ]; linarith
      have hsq := Real.sqrt_le_sqrt (show (1 - η) * (ds l * caseAOptimalSubinterval dt ds c k l) ≤
          stepADτ tsF tsG C η i₀ j₀ k l * ds l by
        calc _ = ((1 - η) * caseAOptimalSubinterval dt ds c k l) * ds l := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hdτ_ge (hds_nn l))
      rw [Real.sqrt_mul (sub_pos.mpr hη1).le] at hsq
      simpa only [c, ds, mul_assoc, mul_left_comm] using
        mul_le_mul_of_nonneg_left hsq (hC (tsF.valAt (i₀ + l)) (tsG.valAt j₀))
    refine le_trans ?_ hstep
    rw [caseA_optimal_subintervals_attain hdt.le ds c k (fun r _ => hds_nn r)
      (fun r _ => hC _ _), etwF_def]
    have hsum_eq : ∑ l ∈ Finset.range k, (tsF.grid.pt (i₀ + k - l) -
        tsF.grid.pt (i₀ + k - l - 1)) * C (tsF.valAt (i₀ + k - l - 1)) (tsG.valAt j₀) ^ 2 =
        ∑ r ∈ Finset.range k, ds r * c r ^ 2 := by
      rw [← Finset.sum_range_reflect (fun r => ds r * c r ^ 2) k]
      refine Finset.sum_congr rfl fun l hl => ?_; rw [Finset.mem_range] at hl
      dsimp [ds, c]; rw [show i₀ + k - l - 1 = i₀ + (k - 1 - l) by omega,
        show i₀ + k - l = i₀ + (k - 1 - l) + 1 by omega]
    rw [show j₀ + 1 - 1 = j₀ from rfl, hsum_eq]

private lemma stepBSegs_spec {X : Type*} {n m : ℕ} (tsF : TimeSeries X n)
    (tsG : TimeSeries X m) (C : X → X → ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {i₀ j₀ p : ℕ} (hp : 1 ≤ p) (hi : i₀ + 1 ≤ n) (hjp : j₀ + p ≤ m) :
    let segs := (List.range p).map (stepBSeg tsF tsG C η i₀ j₀ p)
    SegsWellFormed segs (tsG.grid.pt j₀) (tsG.grid.pt (j₀ + p))
      (tsF.grid.pt i₀) (tsF.grid.pt (i₀ + 1)) ∧
    (∀ seg ∈ segs, seg.InsideGrids tsF tsG) ∧
    (∀ α : Diff01, (∀ seg ∈ segs, α seg.aL = seg.bL ∧ α seg.aR = seg.bR) →
      α (tsG.grid.pt (j₀ + p)) = tsF.grid.pt (i₀ + 1)) ∧
    ((∀ x y, 0 ≤ C x y) → Real.sqrt (1 - η) * etwG tsF tsG C p (i₀ + 1) (j₀ + p) ≤
      (segs.map fun seg => C (tsF.valAt seg.fIdx) (tsG.valAt seg.gIdx) *
        Real.sqrt ((seg.aR - seg.aL) * (seg.bR - seg.bL))).sum) := by
  intro segs
  set ds := tsF.grid.pt (i₀ + 1) - tsF.grid.pt i₀
  set Δt := tsG.grid.pt (j₀ + p) - tsG.grid.pt j₀
  set dt : ℕ → ℝ := fun r => tsG.grid.pt (j₀ + r + 1) - tsG.grid.pt (j₀ + r)
  set c : ℕ → ℝ := fun r => C (tsF.valAt i₀) (tsG.valAt (j₀ + r))
  have hds : 0 < ds := tsF.grid.step_pos (by omega)
  have hΔt : 0 < Δt := sub_pos.mpr (tsG.grid.pt_strictMonoOn (by omega) hjp)
  have hdt_pos : ∀ r < p, 0 < dt r := fun r hr => tsG.grid.step_pos (by omega)
  have hsl_pos : ∀ l, 0 < stepBSlope tsF tsG C η i₀ j₀ p l := fun l => by
    have h1 := mul_nonneg (sub_pos.mpr hη1).le (caseB_optimal_slopes_nonneg hds.le dt c p l
      fun r _ => sub_nonneg.mpr (tsG.grid.pt_mono (Nat.le_succ _)))
    have h2 : 0 < η * (ds / Δt) := mul_pos hη0 (div_pos hds hΔt)
    dsimp [stepBSlope]; linarith
  have hb_end : stepBB tsF tsG C η i₀ j₀ p p = tsF.grid.pt (i₀ + 1) := by
    have hdt_sum : ∑ l ∈ Finset.range p, dt l = Δt := by
      simpa [dt, Δt, TimeGrid.step_def, Nat.add_assoc] using tsG.grid.sum_step_range j₀ p
    have hrew : ∑ l ∈ Finset.range p, dt l * stepBSlope tsF tsG C η i₀ j₀ p l =
        (1 - η) * (∑ l ∈ Finset.range p, dt l * caseBOptimalSlope ds dt c p l) +
          η * (∑ l ∈ Finset.range p, dt l) * (ds / Δt) := by
      simp only [stepBSlope, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ => by dsimp [ds, Δt, dt, c]; ring
    dsimp [stepBB]; rw [hrew, caseB_optimal_slopes_sum _ _ _ hp hdt_pos, hdt_sum,
      mul_assoc, mul_div_cancel₀ _ hΔt.ne']; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hwf := segsWellFormed_map_range (stepBSeg tsF tsG C η i₀ j₀ p)
      (fun l => tsG.grid.pt (j₀ + l)) (stepBB tsF tsG C η i₀ j₀ p) p fun l hl =>
        ⟨tsG.grid.pt_strictMonoOn (by omega) (by omega),
         by dsimp [stepBSeg, stepBB]; rw [Finset.sum_range_succ]
            linarith [mul_pos (hdt_pos l hl) (hsl_pos l)],
         rfl, rfl, rfl, rfl⟩
    rw [show stepBB tsF tsG C η i₀ j₀ p 0 = tsF.grid.pt i₀ by simp [stepBB], hb_end] at hwf
    exact hwf
  · intro seg hmem; rw [List.mem_map] at hmem; rcases hmem with ⟨l, hl, rfl⟩
    rw [List.mem_range] at hl; dsimp [stepBSeg]
    have hmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ p →
        stepBB tsF tsG C η i₀ j₀ p r₁ ≤ stepBB tsF tsG C η i₀ j₀ p r₂ := fun r₁ r₂ h₁ h₂ =>
      add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h₁)
        fun r hr _ => (mul_pos (hdt_pos r ((Finset.mem_range.mp hr).trans_le h₂))
          (hsl_pos r)).le) _
    exact ⟨by dsimp only; omega, by dsimp only; omega, le_rfl, by rw [Nat.add_assoc],
      by simpa [stepBB] using hmono 0 l (Nat.zero_le l) hl.le,
      by simpa [hb_end] using hmono (l + 1) p hl le_rfl⟩
  · intro α hseg
    have hR := (hseg _ (List.mem_map_of_mem (List.mem_range.mpr (show p - 1 < p by omega)))).2
    dsimp [stepBSeg] at hR; rw [Nat.sub_add_cancel hp, hb_end] at hR; exact hR
  · intro hC; dsimp only [segs]; rw [List.map_map, Function.comp_def]
    rw [list_map_range_sum]
    have hstep : Real.sqrt (1 - η) * ∑ l ∈ Finset.range p,
        dt l * c l * Real.sqrt (caseBOptimalSlope ds dt c p l) ≤
        ∑ l ∈ Finset.range p, C (tsF.valAt (stepBSeg tsF tsG C η i₀ j₀ p l).fIdx)
          (tsG.valAt (stepBSeg tsF tsG C η i₀ j₀ p l).gIdx) *
          Real.sqrt (((stepBSeg tsF tsG C η i₀ j₀ p l).aR -
            (stepBSeg tsF tsG C η i₀ j₀ p l).aL) *
            ((stepBSeg tsF tsG C η i₀ j₀ p l).bR -
              (stepBSeg tsF tsG C η i₀ j₀ p l).bL)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl => ?_; rw [Finset.mem_range] at hl
      dsimp only [stepBSeg]
      have hdiff : stepBB tsF tsG C η i₀ j₀ p (l + 1) - stepBB tsF tsG C η i₀ j₀ p l =
          dt l * stepBSlope tsF tsG C η i₀ j₀ p l := by
        dsimp [stepBB, dt]; rw [Finset.sum_range_succ]; ring
      rw [hdiff, show j₀ + (l + 1) = j₀ + l + 1 by omega,
        show dt l * (dt l * stepBSlope tsF tsG C η i₀ j₀ p l) =
          dt l ^ 2 * stepBSlope tsF tsG C η i₀ j₀ p l by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hdt_pos l hl).le]
      have hsl_ge : (1 - η) * caseBOptimalSlope ds dt c p l ≤
          stepBSlope tsF tsG C η i₀ j₀ p l := by
        have : 0 ≤ η * (ds / Δt) := mul_nonneg hη0.le (div_nonneg hds.le hΔt.le)
        dsimp [stepBSlope]; linarith
      have hsq := Real.sqrt_le_sqrt hsl_ge
      rw [Real.sqrt_mul (sub_pos.mpr hη1).le] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (hC (tsF.valAt i₀) (tsG.valAt (j₀ + l))) (hdt_pos l hl).le)
      dsimp only [c, dt]
      linarith
    refine le_trans ?_ hstep
    rw [caseB_optimal_slopes_attain hds.le dt c p (fun r hr => (hdt_pos r hr).le)
      (fun r _ => hC _ _), etwG_def]
    have hsum_eq : ∑ l ∈ Finset.range p, (tsG.grid.pt (j₀ + p - l) -
        tsG.grid.pt (j₀ + p - l - 1)) * C (tsF.valAt i₀) (tsG.valAt (j₀ + p - l - 1)) ^ 2 =
        ∑ r ∈ Finset.range p, dt r * c r ^ 2 := by
      rw [← Finset.sum_range_reflect (fun r => dt r * c r ^ 2) p]
      refine Finset.sum_congr rfl fun l hl => ?_; rw [Finset.mem_range] at hl
      dsimp [dt, c]; rw [show j₀ + p - l - 1 = j₀ + (p - 1 - l) by omega,
        show j₀ + p - l = j₀ + (p - 1 - l) + 1 by omega]
    rw [show i₀ + 1 - 1 = i₀ from rfl, hsum_eq]

private lemma toWarpingSegs_all {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ {i j : ℕ} (P : InterlacingPath i j), i ≤ n → j ≤ m →
      SegsWellFormed (P.toWarpingSegs tsF tsG C η) 0 (tsG.grid.pt j) 0 (tsF.grid.pt i) ∧
      (∀ seg ∈ P.toWarpingSegs tsF tsG C η, seg.InsideGrids tsF tsG) ∧
      (∀ α : Diff01, (∀ seg ∈ P.toWarpingSegs tsF tsG C η, α seg.aL = seg.bL ∧ α seg.aR = seg.bR) →
        P.MatchesMap tsF tsG α) ∧
      ((∀ x y, 0 ≤ C x y) → Real.sqrt (1 - η) * P.score tsF tsG C ≤
        ((P.toWarpingSegs tsF tsG C η).map fun seg =>
          C (tsF.valAt seg.fIdx) (tsG.valAt seg.gIdx) *
            Real.sqrt ((seg.aR - seg.aL) * (seg.bR - seg.bL))).sum)
  | _, _, .nil, _, _ => by
    refine ⟨by simp [InterlacingPath.toWarpingSegs], fun _ h => List.not_mem_nil h |>.elim, ?_,
      fun _ => by simp [InterlacingPath.toWarpingSegs]⟩
    intro α _; exact α.map_zero
  | _, _, .stepA hk hi hj prev, hin, hjm => by
    subst hi; subst hj
    obtain ⟨hwf, hIn, hMat, hSc⟩ := toWarpingSegs_all tsF tsG C hη0 hη1 prev (by omega) (by omega)
    obtain ⟨hwf', hIn', hEnd', hSc'⟩ := stepASegs_spec tsF tsG C hη0 hη1 hk hin hjm
    refine ⟨hwf.append hwf', fun seg hm => ?_, fun α hseg => ?_, fun hC => ?_⟩
    · rw [InterlacingPath.toWarpingSegs, List.mem_append] at hm
      exact hm.elim (hIn seg) (hIn' seg)
    · exact ⟨hMat α fun s hs => hseg s (List.mem_append_left _ hs),
        hEnd' α fun s hs => hseg s (List.mem_append_right _ hs)⟩
    · rw [InterlacingPath.score_stepA, mul_add, InterlacingPath.toWarpingSegs,
        List.map_append, List.sum_append]
      exact add_le_add (hSc hC) (hSc' hC)
  | _, _, .stepB hp hi hj prev, hin, hjm => by
    subst hi; subst hj
    obtain ⟨hwf, hIn, hMat, hSc⟩ := toWarpingSegs_all tsF tsG C hη0 hη1 prev (by omega) (by omega)
    obtain ⟨hwf', hIn', hEnd', hSc'⟩ := stepBSegs_spec tsF tsG C hη0 hη1 hp hin hjm
    refine ⟨hwf.append hwf', fun seg hm => ?_, fun α hseg => ?_, fun hC => ?_⟩
    · rw [InterlacingPath.toWarpingSegs, List.mem_append] at hm
      exact hm.elim (hIn seg) (hIn' seg)
    · exact ⟨hMat α fun s hs => hseg s (List.mem_append_left _ hs),
        hEnd' α fun s hs => hseg s (List.mem_append_right _ hs)⟩
    · rw [InterlacingPath.score_stepB, mul_add, InterlacingPath.toWarpingSegs,
        List.map_append, List.sum_append]
      exact add_le_add (hSc hC) (hSc' hC)

/-- Every flattened path `P.toWarpingSegs` is well-formed from `(0, 0)` to
`(tsG.grid.pt j, tsF.grid.pt i)`. -/
theorem toWarpingSegs_wellFormed {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {i j : ℕ} (P : InterlacingPath i j) (hi : i ≤ n) (hj : j ≤ m) :
    SegsWellFormed (P.toWarpingSegs tsF tsG C η) 0 (tsG.grid.pt j) 0 (tsF.grid.pt i) :=
  (toWarpingSegs_all tsF tsG C hη0 hη1 P hi hj).1

/-- Every segment in `P.toWarpingSegs` lies inside its declared grid block `(fIdx, gIdx)`. -/
theorem toWarpingSegs_insideGrids {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {i j : ℕ} (P : InterlacingPath i j) (hi : i ≤ n) (hj : j ≤ m) :
    ∀ seg ∈ P.toWarpingSegs tsF tsG C η, seg.InsideGrids tsF tsG :=
  (toWarpingSegs_all tsF tsG C hη0 hη1 P hi hj).2.1

/-- Any `α : Diff01` hitting every segment endpoint of `P.toWarpingSegs` realizes `P`. -/
theorem toWarpingSegs_matchesMap {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (α : Diff01) {i j : ℕ} (P : InterlacingPath i j)
    (hi : i ≤ n) (hj : j ≤ m)
    (hseg : ∀ seg ∈ P.toWarpingSegs tsF tsG C η, α seg.aL = seg.bL ∧ α seg.aR = seg.bR) :
    P.MatchesMap tsF tsG α :=
  (toWarpingSegs_all tsF tsG C hη0 hη1 P hi hj).2.2.1 α hseg

/-- Segment score lower bound: the geometric-mean score summed over `P.toWarpingSegs` is at least
`√(1 - η) * P.score tsF tsG C`. -/
theorem toWarpingSegs_score_ge {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {i j : ℕ} (P : InterlacingPath i j) (hi : i ≤ n) (hj : j ≤ m) :
    Real.sqrt (1 - η) * P.score tsF tsG C ≤
      ((P.toWarpingSegs tsF tsG C η).map fun seg =>
        C (tsF.valAt seg.fIdx) (tsG.valAt seg.gIdx) *
          Real.sqrt ((seg.aR - seg.aL) * (seg.bR - seg.bL))).sum :=
  (toWarpingSegs_all tsF tsG C hη0 hη1 P hi hj).2.2.2 hC

end Papers.arxiv_2603_08807
