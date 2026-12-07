module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Akkerman, Julien Ferry, Théo Guyard,
   Thibaut Vidal, "PACE: Prune-And-Compress Ensemble Models", arXiv:2605.06278 (v1),
   https://arxiv.org/abs/2605.06278v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2605_06278.Framework
public import Papers.arxiv_2605_06278.Trees

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isolation-Forest Plausibility Scores and Region Equivalence

Isolation-forest path-length adjustment factors `c(s)`, leaf-support corrected path lengths
`b_t(x)`, constraint-programming leaf-flow plausibility representations, and exact equivalence with
the literature-scaled anomaly region `𝒳_{δ_scaled}` from Section 4 and Appendix C.1 of Fabian
Akkerman, Julien Ferry, Théo Guyard, and Thibaut Vidal, *PACE: Prune-And-Compress Ensemble Models*
(`arXiv:2605.06278v1`).

## Main declarations

- `Papers.arxiv_2605_06278.isolationAdjustment`,
  `Papers.arxiv_2605_06278.isolationAdjustment_pos`,
  `Papers.arxiv_2605_06278.strictMonoOn_isolationAdjustment`: expected path-length adjustment
  factor `c : ℕ → ℝ`, positivity for `s ≥ 2`, and strict
  monotonicity on `{s ∈ ℕ | 1 ≤ s}`.
- `Papers.arxiv_2605_06278.correctedPathLength`, `Papers.arxiv_2605_06278.IsolationTree`,
  `Papers.arxiv_2605_06278.IsolationTree.leafPlausibility`,
  `Papers.arxiv_2605_06278.IsolationTree.plausibilityScore`,
  `Papers.arxiv_2605_06278.forestPlausibility`: corrected path length `b_t(x)` and aggregate
  plausibility score `A(x) = ∑_{t ∈ 𝒯} b_t(x)`.
- `Papers.arxiv_2605_06278.sum_leafPlausibility_mul_eq_forestPlausibility`,
  `Papers.arxiv_2605_06278.le_sum_leafPlausibility_mul_iff_mem_plausibilityRegion`,
  `Papers.arxiv_2605_06278.exists_leafFlow_plausibility_iff_mem_plausibilityRegion`: exact CP
  leaf-flow formulation of the plausibility constraint.
- `Papers.arxiv_2605_06278.scaledPlausibilityRegion`,
  `Papers.arxiv_2605_06278.unscaledPlausibilityThreshold`,
  `Papers.arxiv_2605_06278.two_rpow_neg_div_le_iff`,
  `Papers.arxiv_2605_06278.scaledPlausibilityRegion_eq_plausibilityRegion`: exact transformation
  between `2^{-A(x)/c(s_max)} ≤ δ_scaled` and `A(x) ≥ -c(s_max) log₂(δ_scaled)`.

## Source correspondence

- `sections/supp-oracle.tex` (`\label{appendix:oracle:plausibility}`, lines 10–40 and line 54):
  `isolationAdjustment`, `isolationAdjustment_pos`, `strictMonoOn_isolationAdjustment`,
  `correctedPathLength`, `correctedPathLength_eq_add`, `IsolationTree`,
  `IsolationTree.plausibilityScore`, `forestPlausibility`, `plausibilityRegion_isolation_zero_eq`,
  `plausibilityRegion_smul_eq`, `scaledPlausibilityRegion`, `unscaledPlausibilityThreshold`,
  `unscaledPlausibilityThreshold_nonneg`, `two_rpow_neg_div_le_iff`,
  `scaledPlausibilityRegion_eq_plausibilityRegion`.
- `sections/innerloop.tex` (`\label{eq:plausibility_score}`, lines 51–57):
  `IsolationTree.leafPlausibility`, `IsolationTree.leafPlausibility_nonneg`,
  `IsolationTree.leafPlausibility_activeLeaf`, `sum_leafPlausibility_mul_eq_forestPlausibility`,
  `le_sum_leafPlausibility_mul_iff_mem_plausibilityRegion`,
  `exists_leafFlow_plausibility_iff_mem_plausibilityRegion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06278

/-! ### Expected path-length adjustment factor `c(s)` -/

/-- Isolation-forest expected path-length adjustment factor `c(s)`
(`\label{appendix:oracle:plausibility}`, `sections/supp-oracle.tex`, lines 18–26): `0` for `s ≤ 1`,
`1` for `s = 2`, and `2 (ln(s - 1) + γ) - 2(s - 1) / s` for `s > 2`, where `γ` is the
Euler-Mascheroni constant. -/
noncomputable def isolationAdjustment (s : ℕ) : ℝ :=
  if s ≤ 1 then 0
  else if s = 2 then 1
  else 2 * (Real.log ((s : ℝ) - 1) + Real.eulerMascheroniConstant) - 2 * ((s : ℝ) - 1) / (s : ℝ)

lemma isolationAdjustment_def (s : ℕ) :
    isolationAdjustment s =
      if s ≤ 1 then 0
      else if s = 2 then 1
      else 2 * (Real.log ((s : ℝ) - 1) + Real.eulerMascheroniConstant) -
        2 * ((s : ℝ) - 1) / (s : ℝ) := by rfl

@[simp]
lemma isolationAdjustment_zero : isolationAdjustment 0 = 0 := by simp [isolationAdjustment]

@[simp]
lemma isolationAdjustment_one : isolationAdjustment 1 = 0 := by simp [isolationAdjustment]

lemma isolationAdjustment_of_le_one {s : ℕ} (hs : s ≤ 1) : isolationAdjustment s = 0 := by
  simp [isolationAdjustment, hs]

@[simp]
lemma isolationAdjustment_two : isolationAdjustment 2 = 1 := by simp [isolationAdjustment]

lemma isolationAdjustment_of_gt_two {s : ℕ} (hs : 2 < s) :
    isolationAdjustment s =
      2 * (Real.log ((s : ℝ) - 1) + Real.eulerMascheroniConstant) -
        2 * ((s : ℝ) - 1) / (s : ℝ) := by
  have hle : ¬ s ≤ 1 := by omega
  have hne : s ≠ 2 := by omega
  simp [isolationAdjustment, hle, hne]

/-- For every leaf support `s ≥ 2`, the adjustment factor `c(s)` is strictly positive. -/
theorem isolationAdjustment_pos {s : ℕ} (hs : 2 ≤ s) : 0 < isolationAdjustment s := by
  rcases eq_or_lt_of_le hs with rfl | hgt
  · simp
  · rw [isolationAdjustment_of_gt_two hgt]
    have hs3_nat : 3 ≤ s := by omega
    have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3_nat
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    have hlog2 : Real.log 2 ≤ Real.log ((s : ℝ) - 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog_val : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hγ : (1 : ℝ) / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
    have hdiv : 2 * ((s : ℝ) - 1) / (s : ℝ) < 2 := (div_lt_iff₀ hs_pos).mpr (by linarith)
    linarith

/-- Nonnegativity `c(s) ≥ 0` across all `s ∈ ℕ` (`sections/supp-oracle.tex`, line 18). -/
theorem isolationAdjustment_nonneg (s : ℕ) : 0 ≤ isolationAdjustment s := by
  by_cases hs : s ≤ 1
  · rw [isolationAdjustment_of_le_one hs]
  · exact (isolationAdjustment_pos (by omega)).le

/-- Strict one-step growth `c(s) < c(s + 1)` for every `s ≥ 1`. -/
theorem isolationAdjustment_lt_succ {s : ℕ} (hs : 1 ≤ s) :
    isolationAdjustment s < isolationAdjustment (s + 1) := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs2) with rfl | hs3
    · rw [isolationAdjustment_two, isolationAdjustment_of_gt_two (by norm_num : 2 < 3)]
      norm_num
      have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hγ : (1 : ℝ) / 2 < Real.eulerMascheroniConstant :=
        Real.one_half_lt_eulerMascheroniConstant
      linarith
    · rw [isolationAdjustment_of_gt_two hs3, isolationAdjustment_of_gt_two (by omega)]
      push_cast
      rw [add_sub_cancel_right]
      have hs3_nat : 3 ≤ s := by omega
      have hx3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3_nat
      set x : ℝ := (s : ℝ)
      have hx_pos : 0 < x := by linarith
      have hxm1_pos : 0 < x - 1 := by linarith
      have hq_pos : 0 < (x - 1) / x := div_pos hxm1_pos hx_pos
      have hq_ne : (x - 1) / x ≠ 1 := ne_of_lt ((div_lt_one hx_pos).mpr (by linarith))
      have hlog_ineq : Real.log ((x - 1) / x) < (x - 1) / x - 1 :=
        Real.log_lt_sub_one_of_pos hq_pos hq_ne
      rw [Real.log_div hxm1_pos.ne' hx_pos.ne'] at hlog_ineq
      have hq_sub : (x - 1) / x - 1 = -(1 / x) := by field_simp; ring
      rw [hq_sub] at hlog_ineq
      have hfrac_eq : 2 * x / (x + 1) - 2 * (x - 1) / x = 2 / (x * (x + 1)) := by field_simp; ring
      have hfrac_lt : 2 / (x * (x + 1)) < 2 * (1 / x) := by
        rw [mul_one_div]
        exact div_lt_div_of_pos_left (by norm_num) hx_pos (by nlinarith)
      linarith

/-- Strict monotonicity of `isolationAdjustment` on `{s ∈ ℕ | 1 ≤ s}`. -/
theorem strictMonoOn_isolationAdjustment : StrictMonoOn isolationAdjustment (Set.Ici 1) := by
  intro a ha b hb hab
  clear hb
  induction b with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact isolationAdjustment_lt_succ ha
    · exact (ih hlt).trans (isolationAdjustment_lt_succ (Set.mem_Ici.mp ha |>.trans hlt.le))

/-- Global monotonicity of `isolationAdjustment` across all `ℕ`. -/
theorem monotone_isolationAdjustment : Monotone isolationAdjustment := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_cases ha : a = 0
    · subst ha; rw [isolationAdjustment_zero]; exact isolationAdjustment_nonneg b
    · have ha1 : a ∈ Set.Ici 1 := Set.mem_Ici.mpr (Nat.pos_of_ne_zero ha)
      have hb1 : b ∈ Set.Ici 1 := Set.mem_Ici.mpr (lt_of_le_of_lt ha1 hlt).le
      exact (strictMonoOn_isolationAdjustment ha1 hb1 hlt).le

/-! ### Corrected path length `b_t(x)`, `IsolationTree`, and CP leaf-flow plausibility -/

/-- Corrected path length `b_t(x)` (`sections/supp-oracle.tex`, lines 10–17) combining leaf depth
`d_t(x) ∈ ℕ` with the support-based expected additional depth `c(s_t(x))` when `s_t(x) > 1`. -/
noncomputable def correctedPathLength (depth support : ℕ) : ℝ :=
  if support ≤ 1 then (depth : ℝ) else (depth : ℝ) + isolationAdjustment support

lemma correctedPathLength_def (depth support : ℕ) :
    correctedPathLength depth support =
      if support ≤ 1 then (depth : ℝ) else (depth : ℝ) + isolationAdjustment support := by rfl

/-- Because `isolationAdjustment support = 0` whenever `support ≤ 1`, the piecewise corrected path
length equals `(depth : ℝ) + isolationAdjustment support` for every `depth` and `support`. -/
theorem correctedPathLength_eq_add (depth support : ℕ) :
    correctedPathLength depth support = (depth : ℝ) + isolationAdjustment support := by
  by_cases hs : support ≤ 1
  · simp [correctedPathLength, hs, isolationAdjustment_of_le_one hs]
  · simp [correctedPathLength, hs]

/-- Raw path depth lower-bounds `correctedPathLength`. -/
theorem natCast_le_correctedPathLength (depth support : ℕ) :
    (depth : ℝ) ≤ correctedPathLength depth support := by
  rw [correctedPathLength_eq_add]
  linarith [isolationAdjustment_nonneg support]

/-- Corrected path lengths are always nonnegative (`b_t(x) ≥ 0`). -/
theorem correctedPathLength_nonneg (depth support : ℕ) :
    0 ≤ correctedPathLength depth support :=
  (Nat.cast_nonneg depth).trans (natCast_le_correctedPathLength depth support)

/-- An isolation tree `t ∈ 𝒯` over feature space `ι → ℝ`, represented by an axis-aligned split
tree storing at each leaf `v ∈ 𝒱_t` the training-sample count `s_{tv} ∈ ℕ` that reached `v` during
isolation-forest construction (`sections/supp-oracle.tex`, lines 10–17). -/
@[ext]
structure IsolationTree (ι : Type*) where
  /-- Underlying axis-aligned split tree with leaf training-support counts in `ℕ`. -/
  tree : AxisTree ι ℕ

namespace IsolationTree

section LeafScores

variable {ι : Type*}

/-- Pre-computable corrected path length `b_{tv} ≥ 0` associated with structural leaf `v ∈ 𝒱_t`
(`sections/innerloop.tex`, line 57). -/
noncomputable def leafPlausibility (t : IsolationTree ι) (v : t.tree.Leaf) : ℝ :=
  correctedPathLength (t.tree.leafDepth v) (t.tree.leafVal v)

lemma leafPlausibility_def (t : IsolationTree ι) (v : t.tree.Leaf) :
    t.leafPlausibility v = correctedPathLength (t.tree.leafDepth v) (t.tree.leafVal v) := by rfl

/-- Nonnegativity `b_{tv} ≥ 0` of every leaf plausibility coefficient (`sections/innerloop.tex`,
line 57). -/
theorem leafPlausibility_nonneg (t : IsolationTree ι) (v : t.tree.Leaf) :
    0 ≤ t.leafPlausibility v :=
  correctedPathLength_nonneg (t.tree.leafDepth v) (t.tree.leafVal v)

/-- Sample plausibility score `b_t(x) ≥ 0` evaluated along the root-to-leaf path followed by
`x : ι → ℝ` in isolation tree `t` (`sections/supp-oracle.tex`, lines 12–16). -/
noncomputable def plausibilityScore (t : IsolationTree ι) (x : ι → ℝ) : ℝ :=
  correctedPathLength (t.tree.evalDepth x) (t.tree.eval x)

lemma plausibilityScore_def (t : IsolationTree ι) (x : ι → ℝ) :
    t.plausibilityScore x = correctedPathLength (t.tree.evalDepth x) (t.tree.eval x) := by rfl

/-- Nonnegativity `b_t(x) ≥ 0` of per-tree plausibility scores (`sections/supp-oracle.tex`,
line 10). -/
theorem plausibilityScore_nonneg (t : IsolationTree ι) (x : ι → ℝ) :
    0 ≤ t.plausibilityScore x :=
  correctedPathLength_nonneg (t.tree.evalDepth x) (t.tree.eval x)

/-- Evaluating `leafPlausibility` at the unique active leaf `t.tree.activeLeaf x` recovers
`t.plausibilityScore x`. -/
@[simp]
theorem leafPlausibility_activeLeaf (t : IsolationTree ι) (x : ι → ℝ) :
    t.leafPlausibility (t.tree.activeLeaf x) = t.plausibilityScore x := by
  simp [leafPlausibility, plausibilityScore]

/-- Any CP binary leaf-flow assignment `z` for `t` at `x` evaluates `∑_v b_{tv} z_v` to `b_t(x)`. -/
theorem sum_leafPlausibility_mul_eq (t : IsolationTree ι) (x : ι → ℝ) {z : t.tree.Leaf → ℝ}
    (hz : t.tree.IsLeafFlow x z) :
    (∑ v : t.tree.Leaf, t.leafPlausibility v * z v) = t.plausibilityScore x := by
  rw [t.tree.sum_mul_eq_of_isLeafFlow hz t.leafPlausibility, t.leafPlausibility_activeLeaf]

end LeafScores

end IsolationTree

section ForestPlausibility

variable {ι : Type*}

/-- Aggregate isolation-forest plausibility score `A(x) = ∑_{t ∈ 𝒯} b_t(x)`
(`sections/supp-oracle.tex`, line 10). -/
noncomputable def forestPlausibility (forest : Finset (IsolationTree ι)) (x : ι → ℝ) : ℝ :=
  ∑ t ∈ forest, t.plausibilityScore x

lemma forestPlausibility_def (forest : Finset (IsolationTree ι)) (x : ι → ℝ) :
    forestPlausibility forest x = ∑ t ∈ forest, t.plausibilityScore x := by rfl

/-- Nonnegativity `A(x) ≥ 0` of the aggregate isolation-forest plausibility score. -/
theorem forestPlausibility_nonneg (forest : Finset (IsolationTree ι)) (x : ι → ℝ) :
    0 ≤ forestPlausibility forest x :=
  Finset.sum_nonneg fun t _ ↦ t.plausibilityScore_nonneg x

lemma mem_plausibilityRegion_isolation_iff {Xset : Set (ι → ℝ)}
    {forest : Finset (IsolationTree ι)} {δ : ℝ} {x : ι → ℝ} :
    x ∈ plausibilityRegion Xset forest IsolationTree.plausibilityScore δ ↔
      x ∈ Xset ∧ δ ≤ forestPlausibility forest x := by
  rw [mem_plausibilityRegion_iff, forestPlausibility_def]

/-- Because every isolation tree has nonnegative plausibility score `b_t(x) ≥ 0`, setting `δ = 0`
recovers the entire feature space `Xset` (`sections/framework.tex`, line 75). -/
theorem plausibilityRegion_isolation_zero_eq (Xset : Set (ι → ℝ))
    (forest : Finset (IsolationTree ι)) :
    plausibilityRegion Xset forest IsolationTree.plausibilityScore 0 = Xset :=
  plausibilityRegion_zero_eq fun t _ x _ ↦ t.plausibilityScore_nonneg x

/-- Positive rescaling invariance of the plausibility region (`sections/supp-oracle.tex`,
line 54): multiplying per-tree scores and threshold `δ` by `α > 0` preserves `𝒳_δ`. -/
theorem plausibilityRegion_smul_eq {X T : Type*} (Xset : Set X) (forest : Finset T)
    (b : T → X → ℝ) {α : ℝ} (hα : 0 < α) (δ : ℝ) :
    plausibilityRegion Xset forest (fun t x ↦ α * b t x) (α * δ) =
      plausibilityRegion Xset forest b δ := by
  ext x
  simp only [mem_plausibilityRegion_iff, ← Finset.mul_sum]
  exact and_congr_right fun _ ↦ mul_le_mul_iff_right₀ hα

/-- **CP Plausibility Sum Identity** (`\label{eq:plausibility_score}`, `sections/innerloop.tex`,
lines 51–57): for any family of valid binary leaf-flow assignments `z t` across `t ∈ forest`, the
linear leaf combination `∑_{t ∈ 𝒯} ∑_{v ∈ 𝒱_t} b_{tv} z_{tv}` equals `A(x)`. -/
theorem sum_leafPlausibility_mul_eq_forestPlausibility (forest : Finset (IsolationTree ι))
    (x : ι → ℝ) (z : (t : IsolationTree ι) → t.tree.Leaf → ℝ)
    (hz : ∀ t ∈ forest, t.tree.IsLeafFlow x (z t)) :
    (∑ t ∈ forest, ∑ v : t.tree.Leaf, t.leafPlausibility v * z t v) =
      forestPlausibility forest x := by
  rw [forestPlausibility_def]
  exact Finset.sum_congr rfl fun t ht ↦ t.sum_leafPlausibility_mul_eq x (hz t ht)

/-- **CP Plausibility Constraint Equivalence** (`\label{eq:plausibility_score}`,
`sections/innerloop.tex`, lines 51–57): for `x ∈ Xset` and leaf-flow variables `z` satisfying the
tree routing constraints across `forest`, the linear CP inequality
`∑_{t ∈ 𝒯} ∑_{v ∈ 𝒱_t} b_{tv} z_{tv} ≥ δ` holds if and only if `x ∈ 𝒳_δ`. -/
theorem le_sum_leafPlausibility_mul_iff_mem_plausibilityRegion {Xset : Set (ι → ℝ)}
    (forest : Finset (IsolationTree ι)) {x : ι → ℝ} (hx : x ∈ Xset)
    (z : (t : IsolationTree ι) → t.tree.Leaf → ℝ)
    (hz : ∀ t ∈ forest, t.tree.IsLeafFlow x (z t)) (δ : ℝ) :
    δ ≤ (∑ t ∈ forest, ∑ v : t.tree.Leaf, t.leafPlausibility v * z t v) ↔
      x ∈ plausibilityRegion Xset forest IsolationTree.plausibilityScore δ := by
  rw [sum_leafPlausibility_mul_eq_forestPlausibility forest x z hz,
    mem_plausibilityRegion_isolation_iff]
  exact ⟨fun hδ ↦ ⟨hx, hδ⟩, fun h ↦ h.2⟩

/-- Existential CP plausibility characterization (`\label{prob:full-cp-model}`,
`sections/supp-oracle.tex`, lines 80–93): for `x ∈ Xset`, there exist leaf-flow variables `z`
satisfying `IsLeafFlow` and `∑_{t ∈ 𝒯} ∑_{v ∈ 𝒱_t} b_{tv} z_{tv} ≥ δ` if and only if `x ∈ 𝒳_δ`. -/
theorem exists_leafFlow_plausibility_iff_mem_plausibilityRegion {Xset : Set (ι → ℝ)}
    (forest : Finset (IsolationTree ι)) {x : ι → ℝ} (hx : x ∈ Xset) (δ : ℝ) :
    (∃ z : (t : IsolationTree ι) → t.tree.Leaf → ℝ,
      (∀ t ∈ forest, t.tree.IsLeafFlow x (z t)) ∧
        δ ≤ ∑ t ∈ forest, ∑ v : t.tree.Leaf, t.leafPlausibility v * z t v) ↔
      x ∈ plausibilityRegion Xset forest IsolationTree.plausibilityScore δ := by
  constructor
  · rintro ⟨z, hz, hδ⟩
    exact (le_sum_leafPlausibility_mul_iff_mem_plausibilityRegion forest hx z hz δ).mp hδ
  · intro hmem
    let z : (t : IsolationTree ι) → t.tree.Leaf → ℝ := fun t ↦ t.tree.activeLeafIndicator x
    have hz : ∀ t ∈ forest, t.tree.IsLeafFlow x (z t) :=
      fun t _ ↦ (t.tree.isLeafFlow_iff_eq_indicator x _).mpr rfl
    exact ⟨z, hz,
      (le_sum_leafPlausibility_mul_iff_mem_plausibilityRegion forest hx z hz δ).mpr hmem⟩

end ForestPlausibility

/-! ### Scaled anomaly plausibility region and threshold transformation -/

section ScaledPlausibility

variable {ι : Type*}

/-- Literature-scaled plausibility region
`𝒳_{δ_scaled} = {x ∈ Xset | 2^{-A(x) / c(s_max)} ≤ δ_scaled}`
(`sections/supp-oracle.tex`, lines 28–35). -/
noncomputable def scaledPlausibilityRegion (Xset : Set (ι → ℝ))
    (forest : Finset (IsolationTree ι)) (sMax : ℕ) (δScaled : ℝ) : Set (ι → ℝ) :=
  {x ∈ Xset | (2 : ℝ) ^ (-forestPlausibility forest x / isolationAdjustment sMax) ≤ δScaled}

lemma scaledPlausibilityRegion_def (Xset : Set (ι → ℝ)) (forest : Finset (IsolationTree ι))
    (sMax : ℕ) (δScaled : ℝ) :
    scaledPlausibilityRegion Xset forest sMax δScaled =
      {x ∈ Xset |
        (2 : ℝ) ^ (-forestPlausibility forest x / isolationAdjustment sMax) ≤ δScaled} := by rfl

@[simp]
lemma mem_scaledPlausibilityRegion_iff {Xset : Set (ι → ℝ)} {forest : Finset (IsolationTree ι)}
    {sMax : ℕ} {δScaled : ℝ} {x : ι → ℝ} :
    x ∈ scaledPlausibilityRegion Xset forest sMax δScaled ↔
      x ∈ Xset ∧
        (2 : ℝ) ^ (-forestPlausibility forest x / isolationAdjustment sMax) ≤ δScaled := by rfl

/-- Because `2^{-A(x) / c(s_max)} > 0` for every sample `x`, any nonpositive threshold
`δScaled ≤ 0` yields an empty `scaledPlausibilityRegion`. -/
theorem scaledPlausibilityRegion_of_nonpos (Xset : Set (ι → ℝ))
    (forest : Finset (IsolationTree ι)) (sMax : ℕ) {δScaled : ℝ} (hδ : δScaled ≤ 0) :
    scaledPlausibilityRegion Xset forest sMax δScaled = ∅ := by
  ext x
  simp only [mem_scaledPlausibilityRegion_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  exact not_le_of_gt (lt_of_le_of_lt hδ (Real.rpow_pos_of_pos zero_lt_two _))

/-- At the upper endpoint `δScaled = 1`, `scaledPlausibilityRegion` recovers `Xset`. -/
theorem scaledPlausibilityRegion_one_eq (Xset : Set (ι → ℝ))
    (forest : Finset (IsolationTree ι)) (sMax : ℕ) :
    scaledPlausibilityRegion Xset forest sMax 1 = Xset := by
  ext x
  simp only [mem_scaledPlausibilityRegion_iff, and_iff_left_iff_imp]
  intro _
  have hexp : -forestPlausibility forest x / isolationAdjustment sMax ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (forestPlausibility_nonneg forest x))
      (isolationAdjustment_nonneg sMax)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_zero 2)

/-- Unscaled plausibility threshold `δ = -c(s_max) · log₂(δ_scaled)` recovering `𝒳_δ` from
`𝒳_{δ_scaled}` (`sections/supp-oracle.tex`, line 40). -/
noncomputable def unscaledPlausibilityThreshold (sMax : ℕ) (δScaled : ℝ) : ℝ :=
  -isolationAdjustment sMax * Real.logb 2 δScaled

lemma unscaledPlausibilityThreshold_def (sMax : ℕ) (δScaled : ℝ) :
    unscaledPlausibilityThreshold sMax δScaled =
      -isolationAdjustment sMax * Real.logb 2 δScaled := by rfl

@[simp]
lemma unscaledPlausibilityThreshold_one (sMax : ℕ) :
    unscaledPlausibilityThreshold sMax 1 = 0 := by
  simp [unscaledPlausibilityThreshold]

/-- For every `δScaled ∈ (0, 1]`, the transformed threshold `δ = -c(s_max) log₂(δ_scaled)` is
nonnegative. -/
theorem unscaledPlausibilityThreshold_nonneg {sMax : ℕ} {δScaled : ℝ} (hpos : 0 < δScaled)
    (hle1 : δScaled ≤ 1) : 0 ≤ unscaledPlausibilityThreshold sMax δScaled := by
  rw [unscaledPlausibilityThreshold_def]
  have hc : -isolationAdjustment sMax ≤ 0 := neg_nonpos.mpr (isolationAdjustment_nonneg sMax)
  have hlog : Real.logb 2 δScaled ≤ 0 := (Real.logb_nonpos_iff one_lt_two hpos).mpr hle1
  exact mul_nonneg_of_nonpos_of_nonpos hc hlog

/-- Pointwise anomaly-score threshold equivalence (`sections/supp-oracle.tex`, line 38): for
`sMax ≥ 2` and `δScaled > 0`, `2^{-A / c(s_max)} ≤ δ_scaled` holds if and only if
`-c(s_max) log₂(δ_scaled) ≤ A`. -/
theorem two_rpow_neg_div_le_iff {sMax : ℕ} (hs : 2 ≤ sMax) {δScaled : ℝ} (hpos : 0 < δScaled)
    (A : ℝ) :
    (2 : ℝ) ^ (-A / isolationAdjustment sMax) ≤ δScaled ↔
      unscaledPlausibilityThreshold sMax δScaled ≤ A := by
  have hc : 0 < isolationAdjustment sMax := isolationAdjustment_pos hs
  rw [← Real.le_logb_iff_rpow_le one_lt_two hpos, div_le_iff₀ hc,
    unscaledPlausibilityThreshold_def]
  constructor <;> intro h <;> linarith

/-- **Scaled Plausibility Region Equivalence** (`sections/supp-oracle.tex`, lines 36–40): for
`sMax ≥ 2` and `δScaled > 0`, the scaled anomaly region `𝒳_{δ_scaled}` coincides with the
plausibility region `𝒳_δ` at `δ = -c(s_max) log₂(δ_scaled)`. -/
theorem scaledPlausibilityRegion_eq_plausibilityRegion (Xset : Set (ι → ℝ))
    (forest : Finset (IsolationTree ι)) {sMax : ℕ} (hs : 2 ≤ sMax) {δScaled : ℝ}
    (hpos : 0 < δScaled) :
    scaledPlausibilityRegion Xset forest sMax δScaled =
      plausibilityRegion Xset forest IsolationTree.plausibilityScore
        (unscaledPlausibilityThreshold sMax δScaled) := by
  ext x
  simp only [mem_scaledPlausibilityRegion_iff, mem_plausibilityRegion_isolation_iff]
  exact and_congr_right fun _ ↦ two_rpow_neg_div_le_iff hs hpos (forestPlausibility forest x)

/-- Combined plausibility transformation guarantee for `sMax ≥ 2` and `δScaled ∈ (0, 1]`
(`sections/supp-oracle.tex`, lines 28–40): `δ = -c(s_max) log₂(δ_scaled)` satisfies `0 ≤ δ` and
`𝒳_{δ_scaled} = 𝒳_δ`. -/
theorem scaledPlausibilityRegion_eq_and_threshold_nonneg (Xset : Set (ι → ℝ))
    (forest : Finset (IsolationTree ι)) {sMax : ℕ} (hs : 2 ≤ sMax) {δScaled : ℝ}
    (hpos : 0 < δScaled) (hle1 : δScaled ≤ 1) :
    0 ≤ unscaledPlausibilityThreshold sMax δScaled ∧
      scaledPlausibilityRegion Xset forest sMax δScaled =
        plausibilityRegion Xset forest IsolationTree.plausibilityScore
          (unscaledPlausibilityThreshold sMax δScaled) :=
  ⟨unscaledPlausibilityThreshold_nonneg hpos hle1,
    scaledPlausibilityRegion_eq_plausibilityRegion Xset forest hs hpos⟩

end ScaledPlausibility

end Papers.arxiv_2605_06278
