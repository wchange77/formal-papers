module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Ilin, Peter Richtárik, "Local Work,
   Global Progress: A Convergence Theory of AI Agent Collaboration", arXiv:2610.28286 (v1),
   https://arxiv.org/abs/2610.28286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28286.Model
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Theory, Error Floor, Stopping Certificates, and Recorded Bounds

This module formalizes the convergence analysis, error-floor bounds, and stopping/trajectory
certificates of Ilin and Richtárik, *"Local Work, Global Progress: A Convergence Theory of AI
Agent Collaboration"* (`arXiv:2610.28286v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- Convergence parameters `localRate` (`q_b(H)`), `minLocalRate` (`q(H)`), `descentRate` (`α`),
  `errorOffset` (`B`), `errorOffsetUniform` (`B_δ`), `realizedColors` (`κ^*`), and discrete
  measurability helpers `DiscreteMeasurable`.
- Standing assumptions `TwoPointAccuracy` (`ass:correction`), `CondLocalContraction`
  (`ass:local`), and `BlockErrorBound` (`ass:eb`).
- Conditional verified-gain lower bound `condExp_verifiedGain_ge` (`lem:local`), one-step
  conditional gap recurrence `condExp_gap_step_le_of_merge_bound`, expected-gap rate
  `expected_gap_rate` (`thm:rate`) with realized-color (`cor:realized-rate`), exact, uniform
  (`eq:drift`), and relative specializations.
- Finite-domain block-error characterization `blockErrorBound_exists_iff` and stopping
  certificates `gap_le_stop_exact`, `gap_le_stop_inexact` (`prop:geometry`), plus the recorded
  trajectory bound `recorded_step_bound` and `recorded_envelope_le` (`dev:prop:recorded`).
-/

public section

namespace Papers.arxiv_2610_28286

open MeasureTheory

/-! ### Convergence Constants and Realized Color Bounds -/

section Constants

/-- Captured local improvement fraction `q_b(H) := 1 - (1 - ρ)^H` over `H` private steps. -/
noncomputable def localRate (ρ : ℝ) (H : ℕ) : ℝ := 1 - (1 - ρ) ^ H

/-- Definitional expansion of `localRate`. -/
theorem localRate_def (ρ : ℝ) (H : ℕ) : localRate ρ H = 1 - (1 - ρ) ^ H := by rfl

/-- `localRate ρ H` is strictly positive when `0 < ρ < 1` and `0 < H`. -/
theorem localRate_pos {ρ : ℝ} {H : ℕ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hH : 0 < H) :
    0 < localRate ρ H := by
  rw [localRate_def, sub_pos]; exact pow_lt_one₀ (sub_nonneg.mpr hρ1.le) (by linarith) hH.ne'

/-- `localRate ρ H` is strictly less than `1` when `ρ < 1`. -/
theorem localRate_lt_one {ρ : ℝ} (H : ℕ) (hρ1 : ρ < 1) : localRate ρ H < 1 := by
  rw [localRate_def, sub_lt_self_iff]; exact pow_pos (sub_pos.mpr hρ1) H

/-- `localRate ρ H` is nonnegative when `0 ≤ ρ ≤ 1`. -/
theorem localRate_nonneg {ρ : ℝ} (H : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ localRate ρ H := by
  rw [localRate_def, sub_nonneg]; exact pow_le_one₀ (sub_nonneg.mpr hρ1) (by linarith)

/-- `localRate ρ H` is at most `1` when `ρ ≤ 1`. -/
theorem localRate_le_one {ρ : ℝ} (H : ℕ) (hρ1 : ρ ≤ 1) : localRate ρ H ≤ 1 := by
  rw [localRate_def, sub_le_self_iff]; exact pow_nonneg (sub_nonneg.mpr hρ1) H

/-- Worst-block captured fraction `q(H) := min_b q_b(H)`. -/
noncomputable def minLocalRate {B : Type*} [Fintype B] [Nonempty B]
    (ρ : B → ℝ) (H : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun b ↦ localRate (ρ b) H)

/-- Definitional expansion of `minLocalRate`. -/
theorem minLocalRate_def {B : Type*} [Fintype B] [Nonempty B] (ρ : B → ℝ) (H : ℕ) :
    minLocalRate ρ H = Finset.univ.inf' Finset.univ_nonempty (fun b ↦ localRate (ρ b) H) := by
  rfl

/-- `minLocalRate ρ H` is at most `localRate (ρ b) H` for every block `b`. -/
theorem minLocalRate_le {B : Type*} [Fintype B] [Nonempty B] (ρ : B → ℝ) (H : ℕ) (b : B) :
    minLocalRate ρ H ≤ localRate (ρ b) H :=
  Finset.inf'_le _ (Finset.mem_univ b)

/-- `minLocalRate ρ H` is strictly positive when `0 < ρ b < 1` for all `b` and `0 < H`. -/
theorem minLocalRate_pos {B : Type*} [Fintype B] [Nonempty B] {ρ : B → ℝ} {H : ℕ}
    (hρ : ∀ b, 0 < ρ b ∧ ρ b < 1) (hH : 0 < H) : 0 < minLocalRate ρ H := by
  rw [minLocalRate_def, Finset.lt_inf'_iff]; exact fun b _ ↦ localRate_pos (hρ b).1 (hρ b).2 hH

/-- `minLocalRate ρ H` is strictly less than `1` when `ρ b < 1` for all `b`. -/
theorem minLocalRate_lt_one {B : Type*} [Fintype B] [Nonempty B] {ρ : B → ℝ} (H : ℕ)
    (hρ : ∀ b, ρ b < 1) : minLocalRate ρ H < 1 :=
  (minLocalRate_le ρ H (Classical.arbitrary B)).trans_lt
    (localRate_lt_one H (hρ (Classical.arbitrary B)))

/-- `minLocalRate ρ H` is nonnegative when `0 ≤ ρ b ≤ 1` for all `b`. -/
theorem minLocalRate_nonneg {B : Type*} [Fintype B] [Nonempty B] {ρ : B → ℝ} (H : ℕ)
    (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) : 0 ≤ minLocalRate ρ H := by
  rw [minLocalRate_def, Finset.le_inf'_iff]; exact fun b _ ↦ localRate_nonneg H (hρ b).1 (hρ b).2

/-- Global descent coefficient `α := μ * q(H) / κ` (`eq:constants`). -/
noncomputable def descentRate {B : Type*} [Fintype B] [Nonempty B]
    (μ : ℝ) (ρ : B → ℝ) (H κ : ℕ) : ℝ :=
  μ * minLocalRate ρ H / (κ : ℝ)

/-- Definitional expansion of `descentRate`. -/
theorem descentRate_def {B : Type*} [Fintype B] [Nonempty B]
    (μ : ℝ) (ρ : B → ℝ) (H κ : ℕ) :
    descentRate μ ρ H κ = μ * minLocalRate ρ H / (κ : ℝ) := by rfl

/-- `descentRate` is strictly positive when `0 < μ`, `0 < ρ b < 1`, `0 < H`, and `0 < κ`. -/
theorem descentRate_pos {B : Type*} [Fintype B] [Nonempty B] {μ : ℝ} {ρ : B → ℝ} {H κ : ℕ}
    (hμ : 0 < μ) (hρ : ∀ b, 0 < ρ b ∧ ρ b < 1) (hH : 0 < H) (hκ : 0 < κ) :
    0 < descentRate μ ρ H κ := by
  rw [descentRate_def]; exact div_pos (mul_pos hμ (minLocalRate_pos hρ hH)) (Nat.cast_pos.mpr hκ)

/-- `descentRate` is strictly less than `1` when `μ ≤ 1`, `0 < ρ b < 1`, `0 < H`,
and `0 < κ`. -/
theorem descentRate_lt_one {B : Type*} [Fintype B] [Nonempty B] {μ : ℝ} {ρ : B → ℝ} {H κ : ℕ}
    (hμ1 : μ ≤ 1) (hρ : ∀ b, 0 < ρ b ∧ ρ b < 1) (hH : 0 < H) (hκ : 0 < κ) :
    descentRate μ ρ H κ < 1 := by
  rw [descentRate_def]
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hq0 := minLocalRate_pos hρ hH
  have hq1 := minLocalRate_lt_one H fun b ↦ (hρ b).2
  have hprod : μ * minLocalRate ρ H < 1 :=
    (mul_le_mul_of_nonneg_right hμ1 hq0.le).trans_lt (by simpa using hq1)
  exact (div_lt_one (by linarith)).mpr (hprod.trans_le hκ1)

/-- Correction-error floor offset `B := κ⁻¹ ∑ b (q_b(H) * δ_b^* + δ_b^U)` (`eq:constants`). -/
noncomputable def errorOffset {B : Type*} [Fintype B] (ρ δStar δU : B → ℝ) (H κ : ℕ) : ℝ :=
  (∑ b : B, (localRate (ρ b) H * δStar b + δU b)) / (κ : ℝ)

/-- Definitional expansion of `errorOffset`. -/
theorem errorOffset_def {B : Type*} [Fintype B] (ρ δStar δU : B → ℝ) (H κ : ℕ) :
    errorOffset ρ δStar δU H κ =
      (∑ b : B, (localRate (ρ b) H * δStar b + δU b)) / (κ : ℝ) := by rfl

/-- `errorOffset` is nonnegative when `0 ≤ ρ b ≤ 1` and `0 ≤ δStar b, 0 ≤ δU b`. -/
theorem errorOffset_nonneg {B : Type*} [Fintype B] {ρ δStar δU : B → ℝ} (H κ : ℕ)
    (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) (hδ : ∀ b, 0 ≤ δStar b ∧ 0 ≤ δU b) :
    0 ≤ errorOffset ρ δStar δU H κ := by
  rw [errorOffset_def]
  exact div_nonneg (Finset.sum_nonneg fun b _ ↦
    add_nonneg (mul_nonneg (localRate_nonneg H (hρ b).1 (hρ b).2) (hδ b).1) (hδ b).2)
    (Nat.cast_nonneg κ)

/-- Uniform-bound error offset `B_δ := κ⁻¹ ∑ b (1 + q_b(H)) * δ_b` (`sec:convergence`). -/
noncomputable def errorOffsetUniform {B : Type*} [Fintype B] (ρ δ : B → ℝ) (H κ : ℕ) : ℝ :=
  (∑ b : B, (1 + localRate (ρ b) H) * δ b) / (κ : ℝ)

/-- Definitional expansion of `errorOffsetUniform`. -/
theorem errorOffsetUniform_def {B : Type*} [Fintype B] (ρ δ : B → ℝ) (H κ : ℕ) :
    errorOffsetUniform ρ δ H κ = (∑ b : B, (1 + localRate (ρ b) H) * δ b) / (κ : ℝ) := by rfl

/-- `errorOffsetUniform` equals `errorOffset` with `δStar = δ` and `δU = δ`. -/
theorem errorOffset_eq_errorOffsetUniform {B : Type*} [Fintype B] (ρ δ : B → ℝ) (H κ : ℕ) :
    errorOffset ρ δ δ H κ = errorOffsetUniform ρ δ H κ := by
  rw [errorOffset_def, errorOffsetUniform_def]
  exact congrArg (· / (κ : ℝ)) (Finset.sum_congr rfl fun b _ ↦ by ring)

/-- `errorOffsetUniform` is nonnegative when `0 ≤ ρ b ≤ 1` and `0 ≤ δ b`. -/
theorem errorOffsetUniform_nonneg {B : Type*} [Fintype B] {ρ δ : B → ℝ} (H κ : ℕ)
    (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) (hδ : ∀ b, 0 ≤ δ b) :
    0 ≤ errorOffsetUniform ρ δ H κ := by
  rw [← errorOffset_eq_errorOffsetUniform]
  exact errorOffset_nonneg H κ hρ fun b ↦ ⟨hδ b, hδ b⟩

/-- Realized number of colors `κ^*` of a merge step (`eq:realized-colors`), set to `1` when no
block has positive verified gain. -/
noncomputable def realizedColors {B : Type*} {X : B → Type*} [Fintype B]
    (F : (∀ b, X b) → ℝ) (x xNext U : ∀ b, X b) : ℝ :=
  if (∑ b : B, verifiedGain F x b (U b)) = 0 then 1
  else (∑ b : B, verifiedGain F x b (U b)) / (F x - F xNext)

/-- Definitional expansion of `realizedColors`. -/
theorem realizedColors_def {B : Type*} {X : B → Type*} [Fintype B]
    (F : (∀ b, X b) → ℝ) (x xNext U : ∀ b, X b) :
    realizedColors F x xNext U =
      if (∑ b : B, verifiedGain F x b (U b)) = 0 then 1
      else (∑ b : B, verifiedGain F x b (U b)) / (F x - F xNext) := by rfl

/-- An upper bound `realizedColors F x xNext U ≤ κbar` on a non-worsening step that strictly
improves whenever any block improves implies the `1 / κbar` merge gain bound. -/
theorem merge_bound_of_realizedColors_le {B : Type*} {X : B → Type*} [Fintype B]
    {F : (∀ b, X b) → ℝ} {x xNext U : ∀ b, X b} {κbar : ℝ} (hκbar : 0 < κbar)
    (hmono : F xNext ≤ F x)
    (hdrop : 0 < (∑ b : B, verifiedGain F x b (U b)) → F xNext < F x)
    (hreal : realizedColors F x xNext U ≤ κbar) :
    (∑ b : B, verifiedGain F x b (U b)) / κbar ≤ F x - F xNext := by
  have hsum_nonneg : 0 ≤ ∑ b : B, verifiedGain F x b (U b) :=
    Finset.sum_nonneg fun b _ ↦ verifiedGain_nonneg F x b (U b)
  rw [realizedColors_def] at hreal
  split_ifs at hreal with hzero
  · rw [hzero, zero_div]; linarith
  · have hpos := lt_of_le_of_ne hsum_nonneg (Ne.symm hzero)
    have hdiff := sub_pos.mpr (hdrop hpos)
    rw [div_le_iff₀ hdiff] at hreal
    rw [div_le_iff₀ hκbar]
    linarith

private lemma realizedColors_le_of_avg {B : Type*} {X : B → Type*} [Fintype B] {κ : ℕ}
    {F : (∀ b, X b) → ℝ} {x xNext U : ∀ b, X b} (hκ : (1 : ℝ) ≤ (κ : ℝ))
    (havg : (∑ b : B, verifiedGain F x b (U b)) / (κ : ℝ) ≤ F x - F xNext) :
    realizedColors F x xNext U ≤ (κ : ℝ) := by
  rw [realizedColors_def]
  split_ifs with hzero
  · exact hκ
  · have hsum_nonneg : 0 ≤ ∑ b : B, verifiedGain F x b (U b) :=
      Finset.sum_nonneg fun b _ ↦ verifiedGain_nonneg F x b (U b)
    have hpos := lt_of_le_of_ne hsum_nonneg (Ne.symm hzero)
    have hκpos : (0 : ℝ) < (κ : ℝ) := by linarith
    have hdiff : 0 < F x - F xNext := lt_of_lt_of_le (div_pos hpos hκpos) havg
    rw [div_le_iff₀ hdiff]; rw [div_le_iff₀ hκpos] at havg; linarith

/-- `bestCombinationMerge` always satisfies `realizedColors ≤ κ` (`eq:realized-colors`). -/
theorem realizedColors_bestCombinationMerge_le {B : Type*} {X : B → Type*} [Fintype B]
    [Nonempty B] {A : Type*} [Fintype A] {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    {F : (∀ b, X b) → ℝ} (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    (x U : ∀ b, X b) :
    realizedColors F x (bestCombinationMerge F x U) U ≤ (κ : ℝ) :=
  realizedColors_le_of_avg (by exact_mod_cast Fin.pos (χ (Classical.arbitrary B)))
    (bestCombinationMerge_gain_ge_avg hF χ x U)

/-- `greedyCombinationMerge` always satisfies `realizedColors ≤ κ` (`eq:realized-colors`). -/
theorem realizedColors_greedyCombinationMerge_le {B : Type*} {X : B → Type*} [Fintype B]
    [Nonempty B] {A : Type*} [Fintype A] {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    {F : (∀ b, X b) → ℝ} (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    (x U : ∀ b, X b) :
    realizedColors F x (greedyCombinationMerge F χ x U) U ≤ (κ : ℝ) :=
  realizedColors_le_of_avg (by exact_mod_cast Fin.pos (χ (Classical.arbitrary B)))
    (greedyCombinationMerge_gain_ge_avg hF χ x U)

end Constants

/-! ### Discrete Measurability Helpers -/

section DiscreteMeasurability

/-- A discrete-valued map `f : Ω → Y` is `m`-measurable when every singleton fiber `{ω | f ω = y}`
belongs to `m`. -/
def DiscreteMeasurable {Ω Y : Type*} (m : MeasurableSpace Ω) (f : Ω → Y) : Prop :=
  ∀ y, MeasurableSet[m] {ω | f ω = y}

/-- Characterization of `DiscreteMeasurable`. -/
theorem discreteMeasurable_iff {Ω Y : Type*} (m : MeasurableSpace Ω) (f : Ω → Y) :
    DiscreteMeasurable m f ↔ ∀ y, MeasurableSet[m] {ω | f ω = y} := by rfl

/-- Constant maps are `DiscreteMeasurable` for any σ-algebra `m`. -/
theorem discreteMeasurable_const {Ω Y : Type*} (m : MeasurableSpace Ω) (y : Y) :
    DiscreteMeasurable m (fun _ : Ω ↦ y) := by
  intro y'; by_cases h : y = y' <;> simp [h]

/-- Monotonicity of `DiscreteMeasurable` along sub-σ-algebra inclusion `m ≤ m'`. -/
theorem discreteMeasurable_mono {Ω Y : Type*} {m m' : MeasurableSpace Ω} (hm : m ≤ m')
    {f : Ω → Y} (hf : DiscreteMeasurable m f) : DiscreteMeasurable m' f :=
  fun y ↦ hm _ (hf y)

/-- Postcomposing a `DiscreteMeasurable` map on a countable codomain remains `DiscreteMeasurable`
in any larger σ-algebra `m' ≥ m`. -/
theorem discreteMeasurable_comp {Ω Y Z : Type*} [Countable Y] {m m' : MeasurableSpace Ω}
    (hm : m ≤ m') {f : Ω → Y} (hf : DiscreteMeasurable m f) (g : Y → Z) :
    DiscreteMeasurable m' (g ∘ f) := by
  intro z
  have heq : {ω | (g ∘ f) ω = z} = ⋃ y : {y : Y // g y = z}, {ω | f ω = y.1} := by
    ext ω; simp [Function.comp_apply]
  rw [heq]; exact MeasurableSet.iUnion fun y ↦ hm _ (hf y.1)

/-- Pairing two `DiscreteMeasurable` maps preserves `DiscreteMeasurable`. -/
theorem discreteMeasurable_prod {Ω Y Z : Type*} {m : MeasurableSpace Ω}
    {f : Ω → Y} {g : Ω → Z} (hf : DiscreteMeasurable m f) (hg : DiscreteMeasurable m g) :
    DiscreteMeasurable m (fun ω ↦ (f ω, g ω)) := by
  rintro ⟨y, z⟩
  have heq : {ω | (f ω, g ω) = (y, z)} = {ω | f ω = y} ∩ {ω | g ω = z} := by ext ω; simp
  rw [heq]; exact (hf y).inter (hg z)

private lemma discrete_eval_eq_sum {Ω Y E : Type*} [Fintype Y] [AddCommMonoid E]
    (f : Ω → Y) (Φ : Ω → Y → E) :
    (fun ω ↦ Φ ω (f ω)) = fun ω ↦ ∑ y : Y, ({ω' | f ω' = y}).indicator (fun ω' ↦ Φ ω' y) ω := by
  ext ω; symm
  refine (Finset.sum_eq_single (f ω) (fun y _ hy ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
  simp [Set.indicator_of_notMem, hy.symm]

/-- Evaluating a family of `m`-strongly measurable functions at a finite `DiscreteMeasurable`
argument yields an `m`-strongly measurable function. -/
theorem DiscreteMeasurable.stronglyMeasurable_eval {Ω Y E : Type*} [Finite Y]
    [NormedAddCommGroup E] {m : MeasurableSpace Ω} {f : Ω → Y} (hf : DiscreteMeasurable m f)
    {Φ : Ω → Y → E} (hΦ : ∀ y, StronglyMeasurable[m] (fun ω ↦ Φ ω y)) :
    StronglyMeasurable[m] (fun ω ↦ Φ ω (f ω)) := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  rw [discrete_eval_eq_sum f Φ]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun y _ ↦ (hΦ y).indicator (hf y)

/-- Evaluating a family of integrable functions at a finite `DiscreteMeasurable` argument yields
an integrable function. -/
theorem DiscreteMeasurable.integrable_eval {Ω Y E : Type*} [Finite Y] [NormedAddCommGroup E]
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} {f : Ω → Y}
    (hf : DiscreteMeasurable m f) {Φ : Ω → Y → E} (hΦ : ∀ y, Integrable (fun ω ↦ Φ ω y) ℙ) :
    Integrable (fun ω ↦ Φ ω (f ω)) ℙ := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  rw [discrete_eval_eq_sum f Φ]
  exact integrable_finsetSum Finset.univ fun y _ ↦ (hΦ y).indicator (hm _ (hf y))

/-- Postcomposing a finite `DiscreteMeasurable` map into a normed group is `m`-strongly
measurable. -/
theorem DiscreteMeasurable.stronglyMeasurable_comp {Ω Y E : Type*} [Finite Y]
    [NormedAddCommGroup E] {m : MeasurableSpace Ω} {f : Ω → Y} (hf : DiscreteMeasurable m f)
    (g : Y → E) : StronglyMeasurable[m] (fun ω ↦ g (f ω)) :=
  hf.stronglyMeasurable_eval fun _ ↦ stronglyMeasurable_const

/-- Postcomposing a finite `DiscreteMeasurable` map into a normed group is integrable under a
finite measure. -/
theorem DiscreteMeasurable.integrable_comp {Ω Y E : Type*} [Finite Y] [NormedAddCommGroup E]
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsFiniteMeasure ℙ]
    {f : Ω → Y} (hf : DiscreteMeasurable m f) (g : Y → E) :
    Integrable (fun ω ↦ g (f ω)) ℙ :=
  hf.integrable_eval hm fun _ ↦ integrable_const _

private lemma stronglyMeasurable_finset_inf'_real {Ω ι : Type*} {m : MeasurableSpace Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp_rw [Finset.inf'_cons hs]
    exact (hf i (Finset.mem_cons_self i s)).inf (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma integrable_finset_inf'_real {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    Integrable (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) ℙ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp_rw [Finset.inf'_cons hs]
    exact (hf i (Finset.mem_cons_self i s)).inf (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- `surrogateChange` evaluated at fixed block candidate `u` and `m`-measurable base `x` is
`m`-strongly measurable. -/
theorem stronglyMeasurable_surrogateChange_eval {Ω B : Type*} {X : B → Type*} [Finite B]
    [∀ b, Finite (X b)] {m : MeasurableSpace Ω} (L : ∀ b, X b → ℝ)
    {x : Ω → ∀ b, X b} {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ} (hx : DiscreteMeasurable m x)
    (hRhat : ∀ b u y, StronglyMeasurable[m] (fun ω ↦ Rhat ω b u y)) (b : B) (u : X b) :
    StronglyMeasurable[m] (fun ω ↦ surrogateChange L (Rhat ω) b u (x ω)) := by
  simp_rw [surrogateChange_def]
  exact hx.stronglyMeasurable_eval (Φ := fun ω y ↦ L b u - L b (y b) + Rhat ω b u y) fun y ↦
    stronglyMeasurable_const.add (hRhat b u y)

/-- `surrogateChange` evaluated at fixed block candidate `u` and `m`-measurable base `x` is
integrable. -/
theorem integrable_surrogateChange_eval {Ω B : Type*} {X : B → Type*} [Finite B]
    [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] (L : ∀ b, X b → ℝ) {x : Ω → ∀ b, X b}
    {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ} (hx : DiscreteMeasurable m x)
    (hRhat : ∀ b u y, Integrable (fun ω ↦ Rhat ω b u y) ℙ) (b : B) (u : X b) :
    Integrable (fun ω ↦ surrogateChange L (Rhat ω) b u (x ω)) ℙ := by
  simp_rw [surrogateChange_def]
  exact hx.integrable_eval hm (Φ := fun ω y ↦ L b u - L b (y b) + Rhat ω b u y) fun y ↦
    (integrable_const _).add (hRhat b u y)

/-- `surrogateChange` evaluated at `mΩ`-measurable proposal `U` and `m`-measurable base `x` is
integrable. -/
theorem integrable_surrogateChange_pair {Ω B : Type*} {X : B → Type*} [Finite B]
    [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] (L : ∀ b, X b → ℝ) {x U : Ω → ∀ b, X b}
    {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ} (hx : DiscreteMeasurable m x)
    (hU : DiscreteMeasurable mΩ U) (hRhat : ∀ b u y, Integrable (fun ω ↦ Rhat ω b u y) ℙ)
    (b : B) :
    Integrable (fun ω ↦ surrogateChange L (Rhat ω) b (U ω b) (x ω)) ℙ := by
  have hpair := discreteMeasurable_prod (discreteMeasurable_comp le_rfl hU (fun z ↦ z b))
    (discreteMeasurable_mono hm hx)
  simp_rw [surrogateChange_def]
  exact hpair.integrable_eval le_rfl
    (Φ := fun ω (p : X b × (∀ b', X b')) ↦ L b p.1 - L b (p.2 b) + Rhat ω b p.1 p.2)
    fun p ↦ (integrable_const _).add (hRhat b p.1 p.2)

/-- `surrogateMin` evaluated at `m`-measurable base `x` is `m`-strongly measurable. -/
theorem stronglyMeasurable_surrogateMin {Ω B : Type*} {X : B → Type*} [Finite B]
    [∀ b, Finite (X b)] {m : MeasurableSpace Ω} (L : ∀ b, X b → ℝ)
    {x : Ω → ∀ b, X b} {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ} (hx : DiscreteMeasurable m x)
    (hRhat : ∀ b u y, StronglyMeasurable[m] (fun ω ↦ Rhat ω b u y)) (b : B) :
    StronglyMeasurable[m] (fun ω ↦ surrogateMin L (Rhat ω) b (x ω)) := by
  by_cases hne : Nonempty (X b)
  · have : Fintype (X b) := Fintype.ofFinite (X b)
    have heq : (fun ω ↦ surrogateMin L (Rhat ω) b (x ω)) =
        fun ω ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun u ↦ surrogateChange L (Rhat ω) b u (x ω)) := by
      ext ω; rw [surrogateMin_def, Finset.inf'_univ_eq_ciInf]
    rw [heq]
    exact stronglyMeasurable_finset_inf'_real Finset.univ_nonempty fun u _ ↦
      stronglyMeasurable_surrogateChange_eval L hx hRhat b u
  · have : IsEmpty (X b) := not_nonempty_iff.mp hne
    have heq : (fun ω ↦ surrogateMin L (Rhat ω) b (x ω)) = fun _ ↦ 0 := by
      ext ω; rw [surrogateMin_def]; exact Real.iInf_of_isEmpty _
    rw [heq]; exact stronglyMeasurable_const

/-- `surrogateMin` evaluated at `m`-measurable base `x` is integrable. -/
theorem integrable_surrogateMin {Ω B : Type*} {X : B → Type*} [Finite B]
    [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] (L : ∀ b, X b → ℝ) {x : Ω → ∀ b, X b}
    {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ} (hx : DiscreteMeasurable m x)
    (hRhat : ∀ b u y, Integrable (fun ω ↦ Rhat ω b u y) ℙ) (b : B) :
    Integrable (fun ω ↦ surrogateMin L (Rhat ω) b (x ω)) ℙ := by
  by_cases hne : Nonempty (X b)
  · have : Fintype (X b) := Fintype.ofFinite (X b)
    have heq : (fun ω ↦ surrogateMin L (Rhat ω) b (x ω)) =
        fun ω ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun u ↦ surrogateChange L (Rhat ω) b u (x ω)) := by
      ext ω; rw [surrogateMin_def, Finset.inf'_univ_eq_ciInf]
    rw [heq]
    exact integrable_finset_inf'_real Finset.univ_nonempty fun u _ ↦
      integrable_surrogateChange_eval hm L hx hRhat b u
  · have : IsEmpty (X b) := not_nonempty_iff.mp hne
    have heq : (fun ω ↦ surrogateMin L (Rhat ω) b (x ω)) = fun _ ↦ 0 := by
      ext ω; rw [surrogateMin_def]; exact Real.iInf_of_isEmpty _
    rw [heq]; exact integrable_zero _ _ _

end DiscreteMeasurability

/-! ### Convergence Assumptions 1–3 -/

section Assumptions

private lemma exists_minimizer_of_unif {B : Type*} {X : B → Type*} [∀ b, Finite (X b)]
    {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ} {Rhat : ∀ b, X b → (∀ b', X b') → ℝ}
    {x : ∀ b, X b} {δ : B → ℝ}
    (hunif : ∀ b u, |Rhat b u x - exactCorrection F L b u x| ≤ δ b) (b : B) :
    ∃ uStar : X b, (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ δ b := by
  obtain ⟨uStar, huStar⟩ := exists_minimizer_condChange F x b
  exact ⟨uStar, fun u ↦ by rw [huStar]; linarith [neg_condChange_le_bestBlockDecrease F x b u],
    hunif b uStar⟩

private lemma integrable_abs_correction_err {Ω B : Type*} {X : B → Type*} [Finite B]
    [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {x U : Ω → ∀ b, X b} {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    (hx : DiscreteMeasurable m x) (hU : DiscreteMeasurable mΩ U)
    (hRhat : ∀ b u y, Integrable (fun ω ↦ Rhat ω b u y) ℙ) (b : B) :
    Integrable (fun ω ↦ |Rhat ω b (U ω b) (x ω) - exactCorrection F L b (U ω b) (x ω)|) ℙ := by
  have hpair := discreteMeasurable_prod (discreteMeasurable_comp le_rfl hU (fun z ↦ z b))
    (discreteMeasurable_mono hm hx)
  exact ((hpair.integrable_eval le_rfl fun p ↦ hRhat b p.1 p.2).sub
    (hpair.integrable_comp le_rfl fun p ↦ exactCorrection F L b p.1 p.2)).abs

/-- Assumption 1 (`ass:correction`): anchored correction accuracy at a true block minimizer
`u_b^*` and in conditional expectation at the returned proposal `U_b`. -/
def TwoPointAccuracy {Ω B : Type*} {X : B → Type*}
    {m mΩ : MeasurableSpace Ω} (ℙ : Measure[mΩ] Ω) (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (x U : Ω → ∀ b, X b) (Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ) (δStar δU : B → ℝ) : Prop :=
  (∀ b, 0 ≤ δStar b ∧ 0 ≤ δU b) ∧
    (∀ᵐ ω ∂ℙ, ∀ b, Rhat ω b (x ω b) (x ω) = 0) ∧
    (∀ᵐ ω ∂ℙ, ∀ b, ∃ uStar : X b,
      (∀ u, condChange F (x ω) b uStar ≤ condChange F (x ω) b u) ∧
      |Rhat ω b uStar (x ω) - exactCorrection F L b uStar (x ω)| ≤ δStar b) ∧
    (∀ b, ℙ[(fun ω ↦ |Rhat ω b (U ω b) (x ω) - exactCorrection F L b (U ω b) (x ω)|) | m]
      ≤ᵐ[ℙ] fun _ ↦ δU b)

/-- Characterization of `TwoPointAccuracy`. -/
theorem twoPointAccuracy_iff {Ω B : Type*} {X : B → Type*}
    {m mΩ : MeasurableSpace Ω} (ℙ : Measure[mΩ] Ω) (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (x U : Ω → ∀ b, X b) (Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ) (δStar δU : B → ℝ) :
    TwoPointAccuracy (m := m) ℙ F L x U Rhat δStar δU ↔
      (∀ b, 0 ≤ δStar b ∧ 0 ≤ δU b) ∧
      (∀ᵐ ω ∂ℙ, ∀ b, Rhat ω b (x ω b) (x ω) = 0) ∧
      (∀ᵐ ω ∂ℙ, ∀ b, ∃ uStar : X b,
        (∀ u, condChange F (x ω) b uStar ≤ condChange F (x ω) b u) ∧
        |Rhat ω b uStar (x ω) - exactCorrection F L b uStar (x ω)| ≤ δStar b) ∧
      (∀ b, ℙ[(fun ω ↦ |Rhat ω b (U ω b) (x ω) - exactCorrection F L b (U ω b) (x ω)|) | m]
        ≤ᵐ[ℙ] fun _ ↦ δU b) := by rfl

/-- Uniform correction-error bound `|R̂_b(u; x) - R_b(u; x)| ≤ δ_b` together with anchoring
implies `TwoPointAccuracy` with `δ_b^* = δ_b^U = δ_b` (`sec:convergence`). -/
theorem twoPointAccuracy_of_uniform {Ω B : Type*} {X : B → Type*} [Finite B] [∀ b, Finite (X b)]
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ} {x U : Ω → ∀ b, X b}
    {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ} {δ : B → ℝ}
    (hx : DiscreteMeasurable m x) (hU : DiscreteMeasurable mΩ U)
    (hRhat : ∀ b u y, Integrable (fun ω ↦ Rhat ω b u y) ℙ)
    (hanch : ∀ᵐ ω ∂ℙ, ∀ b, Rhat ω b (x ω b) (x ω) = 0)
    (hunif : ∀ᵐ ω ∂ℙ, ∀ b u, |Rhat ω b u (x ω) - exactCorrection F L b u (x ω)| ≤ δ b) :
    TwoPointAccuracy (m := m) ℙ F L x U Rhat δ δ := by
  have hδ_nonneg : ∀ b, 0 ≤ δ b := fun b ↦
    let ⟨ω, hω⟩ := hunif.exists; (abs_nonneg _).trans (hω b (x ω b))
  refine (twoPointAccuracy_iff (m := m) ℙ F L x U Rhat δ δ).mpr
    ⟨fun b ↦ ⟨hδ_nonneg b, hδ_nonneg b⟩, hanch,
      hunif.mono fun ω hω b ↦ exists_minimizer_of_unif hω b, fun b ↦ ?_⟩
  have hmono := condExp_mono (m := m) (integrable_abs_correction_err hm hx hU hRhat b)
    (integrable_const (δ b)) (hunif.mono fun ω hω ↦ hω b (U ω b))
  rwa [condExp_const hm (δ b)] at hmono

/-- Assumption 2 (`ass:local`): conditional local contraction of the private solver on each
corrected block objective. -/
def CondLocalContraction {Ω B : Type*} {X : B → Type*}
    {m mΩ : MeasurableSpace Ω} (ℙ : Measure[mΩ] Ω) (L : ∀ b, X b → ℝ)
    (x U : Ω → ∀ b, X b) (Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ)
    (ρ : B → ℝ) (H : ℕ) : Prop :=
  (∀ b, 0 < ρ b ∧ ρ b < 1) ∧ 0 < H ∧
    ∀ b, ℙ[(fun ω ↦ surrogateChange L (Rhat ω) b (U ω b) (x ω) -
      surrogateMin L (Rhat ω) b (x ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - ρ b) ^ H * (0 - surrogateMin L (Rhat ω) b (x ω))

/-- Characterization of `CondLocalContraction`. -/
theorem condLocalContraction_iff {Ω B : Type*} {X : B → Type*}
    {m mΩ : MeasurableSpace Ω} (ℙ : Measure[mΩ] Ω) (L : ∀ b, X b → ℝ)
    (x U : Ω → ∀ b, X b) (Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ)
    (ρ : B → ℝ) (H : ℕ) :
    CondLocalContraction (m := m) ℙ L x U Rhat ρ H ↔
      (∀ b, 0 < ρ b ∧ ρ b < 1) ∧ 0 < H ∧
      ∀ b, ℙ[(fun ω ↦ surrogateChange L (Rhat ω) b (U ω b) (x ω) -
        surrogateMin L (Rhat ω) b (x ω)) | m] ≤ᵐ[ℙ]
        fun ω ↦ (1 - ρ b) ^ H * (0 - surrogateMin L (Rhat ω) b (x ω)) := by rfl

/-- Assumption 3 (`ass:eb`): block error bound `μ * Δ(x) ≤ ∑ b D_b(x)` at `x`. -/
def BlockErrorBound {B : Type*} {X : B → Type*} [Fintype B]
    (F : (∀ b, X b) → ℝ) (μ : ℝ) (x : ∀ b, X b) : Prop :=
  0 < μ ∧ μ ≤ 1 ∧ μ * gap F x ≤ ∑ b : B, bestBlockDecrease F x b

/-- Characterization of `BlockErrorBound`. -/
theorem blockErrorBound_iff {B : Type*} {X : B → Type*} [Fintype B]
    (F : (∀ b, X b) → ℝ) (μ : ℝ) (x : ∀ b, X b) :
    BlockErrorBound F μ x ↔
      0 < μ ∧ μ ≤ 1 ∧ μ * gap F x ≤ ∑ b : B, bestBlockDecrease F x b := by rfl

end Assumptions

/-! ### Conditional Verified Gain and Convergence Rates -/

section ConvergenceRates

private lemma surrogateMin_le_neg_bestBlockDecrease {B : Type*} {X : B → Type*}
    [∀ b, Finite (X b)] {F : (∀ b, X b) → ℝ} (L : ∀ b, X b → ℝ)
    (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) {b : B} {x : ∀ b, X b} {δStar : ℝ}
    (huStar : ∃ uStar : X b, (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ δStar) :
    surrogateMin L Rhat b x ≤ - bestBlockDecrease F x b + δStar := by
  obtain ⟨uStar, huStar_min, huStar_err⟩ := huStar
  obtain ⟨u₀, hu₀⟩ := exists_minimizer_condChange F x b
  have hcond_le : condChange F x b uStar ≤ - bestBlockDecrease F x b :=
    (huStar_min u₀).trans_eq hu₀
  have hsm_le := surrogateMin_le L Rhat x uStar
  rw [surrogateChange_eq_condChange_add F L Rhat b uStar x] at hsm_le
  linarith [(le_abs_self _).trans huStar_err]

private lemma condExp_verifiedGain_ge_aux {Ω B : Type*} {X : B → Type*} [Finite B]
    [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {x U : Ω → ∀ b, X b} {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : Ω → B → ℝ} {ρ : B → ℝ} {H : ℕ}
    (hx : DiscreteMeasurable m x) (hU : DiscreteMeasurable mΩ U)
    (hRhat : ∀ b u y,
      StronglyMeasurable[m] (fun ω ↦ Rhat ω b u y) ∧ Integrable (fun ω ↦ Rhat ω b u y) ℙ)
    (huStar : ∀ᵐ ω ∂ℙ, ∀ b, ∃ uStar : X b,
      (∀ u, condChange F (x ω) b uStar ≤ condChange F (x ω) b u) ∧
      |Rhat ω b uStar (x ω) - exactCorrection F L b uStar (x ω)| ≤ δStar ω b)
    (hδU : ∀ b,
      ℙ[(fun ω ↦ |Rhat ω b (U ω b) (x ω) - exactCorrection F L b (U ω b) (x ω)|) | m] ≤ᵐ[ℙ]
        fun ω ↦ δU ω b)
    (hloc : CondLocalContraction (m := m) ℙ L x U Rhat ρ H) (b : B) :
    (fun ω ↦ localRate (ρ b) H * bestBlockDecrease F (x ω) b -
      (localRate (ρ b) H * δStar ω b + δU ω b)) ≤ᵐ[ℙ]
      ℙ[(fun ω ↦ verifiedGain F (x ω) b (U ω b)) | m] := by
  have hsmR : ∀ b' u y, StronglyMeasurable[m] (fun ω ↦ Rhat ω b' u y) := fun b' u y ↦
    (hRhat b' u y).1
  have hintR : ∀ b' u y, Integrable (fun ω ↦ Rhat ω b' u y) ℙ := fun b' u y ↦ (hRhat b' u y).2
  have hpair := discreteMeasurable_prod (discreteMeasurable_mono hm hx) hU
  have hsc_int := integrable_surrogateChange_pair hm L hx hU hintR b
  have hmin_sm := stronglyMeasurable_surrogateMin L hx hsmR b
  have hmin_int := integrable_surrogateMin hm L hx hintR b
  have herr_abs_int := integrable_abs_correction_err hm hx hU hintR b (F := F) (L := L)
  have hcond_int : Integrable (fun ω ↦ condChange F (x ω) b (U ω b)) ℙ :=
    hpair.integrable_comp le_rfl fun p ↦ condChange F p.1 b (p.2 b)
  have hgain_int : Integrable (fun ω ↦ verifiedGain F (x ω) b (U ω b)) ℙ :=
    hpair.integrable_comp le_rfl fun p ↦ verifiedGain F p.1 b (p.2 b)
  have hsc_le_min :
      ℙ[(fun ω ↦ surrogateChange L (Rhat ω) b (U ω b) (x ω)) | m] ≤ᵐ[ℙ]
        fun ω ↦ localRate (ρ b) H * surrogateMin L (Rhat ω) b (x ω) := by
    have hsub :
        ℙ[(fun ω ↦ surrogateChange L (Rhat ω) b (U ω b) (x ω) -
            surrogateMin L (Rhat ω) b (x ω)) | m] =ᵐ[ℙ]
          ℙ[(fun ω ↦ surrogateChange L (Rhat ω) b (U ω b) (x ω)) | m] -
            ℙ[(fun ω ↦ surrogateMin L (Rhat ω) b (x ω)) | m] :=
      condExp_sub hsc_int hmin_int m
    have hmin_ce := condExp_of_stronglyMeasurable hm hmin_sm hmin_int
    filter_upwards [hloc.2.2 b, hsub] with ω hω hωsub
    simp only [Pi.sub_apply] at hωsub
    change ℙ[_ | m] ω ≤ _ at hω
    rw [hωsub, hmin_ce] at hω; rw [localRate_def]; linarith
  have hq_nonneg := localRate_nonneg H (hloc.1 b).1.le (hloc.1 b).2.le
  have hmin_ub : ∀ᵐ ω ∂ℙ,
      surrogateMin L (Rhat ω) b (x ω) ≤ - bestBlockDecrease F (x ω) b + δStar ω b :=
    huStar.mono fun ω hω ↦ surrogateMin_le_neg_bestBlockDecrease L (Rhat ω) (hω b)
  have hcond_le_sc :
      (fun ω ↦ condChange F (x ω) b (U ω b)) ≤ᵐ[ℙ]
        ((fun ω ↦ surrogateChange L (Rhat ω) b (U ω b) (x ω)) +
          fun ω ↦ |Rhat ω b (U ω b) (x ω) - exactCorrection F L b (U ω b) (x ω)|) := by
    filter_upwards with ω
    have hde := surrogateChange_eq_condChange_add F L (Rhat ω) b (U ω b) (x ω)
    have hneg := neg_le_abs (Rhat ω b (U ω b) (x ω) - exactCorrection F L b (U ω b) (x ω))
    change _ ≤ surrogateChange L (Rhat ω) b (U ω b) (x ω) + _
    linarith
  have hce_cond := condExp_mono (m := m) hcond_int (hsc_int.add herr_abs_int) hcond_le_sc
  have hce_add := condExp_add hsc_int herr_abs_int m
  have hce_gain_neg :
      -ℙ[(fun ω ↦ condChange F (x ω) b (U ω b)) | m] ≤ᵐ[ℙ]
        ℙ[(fun ω ↦ verifiedGain F (x ω) b (U ω b)) | m] := by
    have h1 := condExp_mono (m := m) hcond_int.neg hgain_int
      (Filter.Eventually.of_forall fun ω ↦ neg_condChange_le_verifiedGain F (x ω) b (U ω b))
    have h2 :
        ℙ[(fun ω ↦ - condChange F (x ω) b (U ω b)) | m] =ᵐ[ℙ]
          -ℙ[(fun ω ↦ condChange F (x ω) b (U ω b)) | m] :=
      condExp_neg (fun ω ↦ condChange F (x ω) b (U ω b)) m
    filter_upwards [h1, h2] with ω hω1 hω2
    simp only [Pi.neg_apply] at hω2 ⊢
    change ℙ[(fun ω' ↦ - condChange F (x ω') b (U ω' b)) | m] ω ≤ _ at hω1
    linarith
  filter_upwards [hsc_le_min, hmin_ub, hce_cond, hce_add, hδU b, hce_gain_neg]
    with ω hsc hmin hcond hadd hUerr hgain
  have hq_mul : localRate (ρ b) H * surrogateMin L (Rhat ω) b (x ω) ≤
      -(localRate (ρ b) H * bestBlockDecrease F (x ω) b) + localRate (ρ b) H * δStar ω b := by
    simpa [mul_add, mul_neg] using mul_le_mul_of_nonneg_left hmin hq_nonneg
  simp only [Pi.add_apply, Pi.neg_apply] at hadd hgain
  linarith

/-- Lemma 1 (`lem:local`, `eq:localgain`): under Assumptions 1 and 2, the conditional expected
verified gain of block `b` satisfies
`𝔼[g_b | H] ≥ q_b(H) D_b(x) - (q_b(H) δ_b^* + δ_b^U)`. -/
theorem condExp_verifiedGain_ge {Ω B : Type*} {X : B → Type*} [Finite B] [∀ b, Finite (X b)]
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {x U : Ω → ∀ b, X b} {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : B → ℝ} {ρ : B → ℝ} {H : ℕ}
    (hx : DiscreteMeasurable m x) (hU : DiscreteMeasurable mΩ U)
    (hRhat : ∀ b u y,
      StronglyMeasurable[m] (fun ω ↦ Rhat ω b u y) ∧ Integrable (fun ω ↦ Rhat ω b u y) ℙ)
    (hacc : TwoPointAccuracy (m := m) ℙ F L x U Rhat δStar δU)
    (hloc : CondLocalContraction (m := m) ℙ L x U Rhat ρ H) (b : B) :
    (fun ω ↦ localRate (ρ b) H * bestBlockDecrease F (x ω) b -
      (localRate (ρ b) H * δStar b + δU b)) ≤ᵐ[ℙ]
      ℙ[(fun ω ↦ verifiedGain F (x ω) b (U ω b)) | m] :=
  condExp_verifiedGain_ge_aux hm hx hU hRhat hacc.2.2.1 hacc.2.2.2 hloc b

private lemma condExp_gap_step_of_sum_lb {Ω B : Type*} {X : B → Type*} [Fintype B]
    [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] {F : (∀ b, X b) → ℝ} {x xNext U : Ω → ∀ b, X b}
    {c κbar : ℝ} {offset : Ω → ℝ}
    (hx : DiscreteMeasurable m x) (hxNext : DiscreteMeasurable mΩ xNext)
    (hU : DiscreteMeasurable mΩ U) (hκbar : 0 < κbar)
    (hmerge : ∀ᵐ ω ∂ℙ, (∑ b : B, verifiedGain F (x ω) b (U ω b)) / κbar ≤ F (x ω) - F (xNext ω))
    (hsum_lb : ∀ᵐ ω ∂ℙ, c * gap F (x ω) - offset ω ≤
      ∑ b : B, ℙ[(fun ω' ↦ verifiedGain F (x ω') b (U ω' b)) | m] ω) :
    ℙ[(fun ω ↦ gap F (xNext ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - c / κbar) * gap F (x ω) + offset ω / κbar := by
  have hpair := discreteMeasurable_prod (discreteMeasurable_mono hm hx) hU
  have hgain_int : ∀ b : B, Integrable (fun ω ↦ verifiedGain F (x ω) b (U ω b)) ℙ :=
    fun b ↦ hpair.integrable_comp le_rfl fun p ↦ verifiedGain F p.1 b (p.2 b)
  have hsum_gain_int : Integrable (fun ω ↦ ∑ b : B, verifiedGain F (x ω) b (U ω b)) ℙ :=
    integrable_finsetSum Finset.univ fun b _ ↦ hgain_int b
  have hgap_sm := hx.stronglyMeasurable_comp (gap F)
  have hgap_int := hx.integrable_comp (ℙ := ℙ) hm (gap F)
  have hgapNext_int := hxNext.integrable_comp (ℙ := ℙ) le_rfl (gap F)
  have hfun_sum : (fun ω ↦ ∑ b : B, verifiedGain F (x ω) b (U ω b)) =
      ∑ b : B, fun ω ↦ verifiedGain F (x ω) b (U ω b) := by ext ω; simp
  have hce_sum :
      ℙ[(fun ω ↦ ∑ b : B, verifiedGain F (x ω) b (U ω b)) | m] =ᵐ[ℙ]
        ∑ b : B, ℙ[(fun ω ↦ verifiedGain F (x ω) b (U ω b)) | m] := by
    rw [hfun_sum]; exact condExp_finsetSum (fun b _ ↦ hgain_int b) m
  have hstep_le :
      (fun ω ↦ gap F (xNext ω)) ≤ᵐ[ℙ]
        ((fun ω ↦ gap F (x ω)) - κbar⁻¹ • fun ω ↦ ∑ b : B, verifiedGain F (x ω) b (U ω b)) := by
    filter_upwards [hmerge] with ω hω
    change gap F (xNext ω) ≤ gap F (x ω) - κbar⁻¹ * ∑ b : B, verifiedGain F (x ω) b (U ω b)
    rw [gap_def, gap_def, inv_mul_eq_div]; linarith
  have hce_step := condExp_mono (m := m) hgapNext_int
    (hgap_int.sub (hsum_gain_int.const_mul κbar⁻¹)) hstep_le
  have hce_sub := condExp_sub hgap_int (hsum_gain_int.const_mul κbar⁻¹) m
  have hce_smul :
      ℙ[(fun ω ↦ κbar⁻¹ * ∑ b : B, verifiedGain F (x ω) b (U ω b)) | m] =ᵐ[ℙ]
        κbar⁻¹ • ℙ[(fun ω ↦ ∑ b : B, verifiedGain F (x ω) b (U ω b)) | m] :=
    condExp_smul κbar⁻¹ (fun ω ↦ ∑ b : B, verifiedGain F (x ω) b (U ω b)) m
  have hce_gap := condExp_of_stronglyMeasurable hm hgap_sm hgap_int
  filter_upwards [hce_step, hce_sub, hce_smul, hce_sum, hsum_lb] with ω hω1 hω2 hω3 hω4 hωsum
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hω1 hω2 hω3 hω4
  rw [hω2, hce_gap, hω3, hω4] at hω1
  have hinv_le := mul_le_mul_of_nonneg_left hωsum (inv_pos.mpr hκbar).le
  have halg : gap F (x ω) - κbar⁻¹ * (c * gap F (x ω) - offset ω) =
      (1 - c / κbar) * gap F (x ω) + offset ω / κbar := by field_simp; ring
  linarith

private lemma minLocalRate_mul_eb_le {B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {F : (∀ b, X b) → ℝ} {ρ : B → ℝ} {H : ℕ} {μ : ℝ} {x : ∀ b, X b}
    (hρ : ∀ b, 0 < ρ b ∧ ρ b < 1) (hH : 0 < H) (heb : BlockErrorBound F μ x) :
    μ * minLocalRate ρ H * gap F x ≤ ∑ b : B, localRate (ρ b) H * bestBlockDecrease F x b := by
  have hqpos := minLocalRate_pos hρ hH
  have hmin_sum : minLocalRate ρ H * ∑ b : B, bestBlockDecrease F x b ≤
      ∑ b : B, localRate (ρ b) H * bestBlockDecrease F x b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ ↦
      mul_le_mul_of_nonneg_right (minLocalRate_le ρ H b) (bestBlockDecrease_nonneg F x b)
  rw [blockErrorBound_iff] at heb
  have h1 : μ * minLocalRate ρ H * gap F x ≤
      minLocalRate ρ H * ∑ b : B, bestBlockDecrease F x b :=
    calc μ * minLocalRate ρ H * gap F x = minLocalRate ρ H * (μ * gap F x) := by ring
      _ ≤ minLocalRate ρ H * ∑ b : B, bestBlockDecrease F x b :=
        mul_le_mul_of_nonneg_left heb.2.2 hqpos.le
  exact h1.trans hmin_sum

private lemma condExp_gap_step_le_of_merge_bound_aux {Ω B : Type*} {X : B → Type*} [Fintype B]
    [Nonempty B] [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {x xNext U : Ω → ∀ b, X b} {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : Ω → B → ℝ} {ρ : B → ℝ} {H : ℕ} {μ κbar : ℝ}
    (hx : DiscreteMeasurable m x) (hxNext : DiscreteMeasurable mΩ xNext)
    (hU : DiscreteMeasurable mΩ U)
    (hRhat : ∀ b u y,
      StronglyMeasurable[m] (fun ω ↦ Rhat ω b u y) ∧ Integrable (fun ω ↦ Rhat ω b u y) ℙ)
    (huStar : ∀ᵐ ω ∂ℙ, ∀ b, ∃ uStar : X b,
      (∀ u, condChange F (x ω) b uStar ≤ condChange F (x ω) b u) ∧
      |Rhat ω b uStar (x ω) - exactCorrection F L b uStar (x ω)| ≤ δStar ω b)
    (hδU : ∀ b,
      ℙ[(fun ω ↦ |Rhat ω b (U ω b) (x ω) - exactCorrection F L b (U ω b) (x ω)|) | m] ≤ᵐ[ℙ]
        fun ω ↦ δU ω b)
    (hloc : CondLocalContraction (m := m) ℙ L x U Rhat ρ H)
    (heb : ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x ω)) (hκbar : 0 < κbar)
    (hmerge : ∀ᵐ ω ∂ℙ, (∑ b : B, verifiedGain F (x ω) b (U ω b)) / κbar ≤ F (x ω) - F (xNext ω)) :
    ℙ[(fun ω ↦ gap F (xNext ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - μ * minLocalRate ρ H / κbar) * gap F (x ω) +
        (∑ b : B, (localRate (ρ b) H * δStar ω b + δU ω b)) / κbar := by
  have hce_blocks := ae_all_iff.mpr fun b ↦
    condExp_verifiedGain_ge_aux hm hx hU hRhat huStar hδU hloc b
  have hsum_lb : ∀ᵐ ω ∂ℙ,
      μ * minLocalRate ρ H * gap F (x ω) - ∑ b : B, (localRate (ρ b) H * δStar ω b + δU ω b) ≤
        ∑ b : B, ℙ[(fun ω' ↦ verifiedGain F (x ω') b (U ω' b)) | m] ω := by
    filter_upwards [hce_blocks, heb] with ω hωb hωeb
    have hsum_blk :
        (∑ b : B, localRate (ρ b) H * bestBlockDecrease F (x ω) b) -
          ∑ b : B, (localRate (ρ b) H * δStar ω b + δU ω b) ≤
          ∑ b : B, ℙ[(fun ω' ↦ verifiedGain F (x ω') b (U ω' b)) | m] ω := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun b _ ↦ hωb b
    linarith [minLocalRate_mul_eb_le hloc.1 hloc.2.1 hωeb]
  exact condExp_gap_step_of_sum_lb hm hx hxNext hU hκbar hmerge hsum_lb

/-- One-step conditional expected-gap recurrence for any merge satisfying the `1 / κbar`
verified-gain bound under Assumptions 1–3. -/
theorem condExp_gap_step_le_of_merge_bound {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {x xNext U : Ω → ∀ b, X b} {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : B → ℝ} {ρ : B → ℝ} {H : ℕ} {μ κbar : ℝ}
    (hx : DiscreteMeasurable m x) (hxNext : DiscreteMeasurable mΩ xNext)
    (hU : DiscreteMeasurable mΩ U)
    (hRhat : ∀ b u y,
      StronglyMeasurable[m] (fun ω ↦ Rhat ω b u y) ∧ Integrable (fun ω ↦ Rhat ω b u y) ℙ)
    (hacc : TwoPointAccuracy (m := m) ℙ F L x U Rhat δStar δU)
    (hloc : CondLocalContraction (m := m) ℙ L x U Rhat ρ H)
    (heb : ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x ω)) (hκbar : 0 < κbar)
    (hmerge : ∀ᵐ ω ∂ℙ, (∑ b : B, verifiedGain F (x ω) b (U ω b)) / κbar ≤ F (x ω) - F (xNext ω)) :
    ℙ[(fun ω ↦ gap F (xNext ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - μ * minLocalRate ρ H / κbar) * gap F (x ω) +
        (∑ b : B, (localRate (ρ b) H * δStar b + δU b)) / κbar :=
  condExp_gap_step_le_of_merge_bound_aux hm hx hxNext hU hRhat hacc.2.2.1 hacc.2.2.2 hloc heb
    hκbar hmerge

/-- One-step conditional expected-gap drift under a random `m`-measurable uniform error bound `δ`
(`eq:drift`, used when `δ` depends on past calibration randomness). -/
theorem expected_drift_of_uniform_random {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {x xNext U : Ω → ∀ b, X b} {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δ : Ω → B → ℝ} {ρ : B → ℝ} {H : ℕ} {μ κbar : ℝ}
    (hx : DiscreteMeasurable m x) (hxNext : DiscreteMeasurable mΩ xNext)
    (hU : DiscreteMeasurable mΩ U)
    (hRhat : ∀ b u y,
      StronglyMeasurable[m] (fun ω ↦ Rhat ω b u y) ∧ Integrable (fun ω ↦ Rhat ω b u y) ℙ)
    (hδ : ∀ b, StronglyMeasurable[m] (fun ω ↦ δ ω b) ∧ Integrable (fun ω ↦ δ ω b) ℙ)
    (hunif : ∀ᵐ ω ∂ℙ, ∀ b u, |Rhat ω b u (x ω) - exactCorrection F L b u (x ω)| ≤ δ ω b)
    (hloc : CondLocalContraction (m := m) ℙ L x U Rhat ρ H)
    (heb : ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x ω)) (hκbar : 0 < κbar)
    (hmerge : ∀ᵐ ω ∂ℙ, (∑ b : B, verifiedGain F (x ω) b (U ω b)) / κbar ≤ F (x ω) - F (xNext ω)) :
    ℙ[(fun ω ↦ gap F (xNext ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - μ * minLocalRate ρ H / κbar) * gap F (x ω) +
        (∑ b : B, (1 + localRate (ρ b) H) * δ ω b) / κbar := by
  have huStar := hunif.mono fun ω hω b ↦ exists_minimizer_of_unif hω b
  have hδU : ∀ b,
      ℙ[(fun ω ↦ |Rhat ω b (U ω b) (x ω) - exactCorrection F L b (U ω b) (x ω)|) | m] ≤ᵐ[ℙ]
        fun ω ↦ δ ω b := fun b ↦ by
    have herr_int := integrable_abs_correction_err hm hx hU (fun b' u y ↦ (hRhat b' u y).2) b
      (F := F) (L := L)
    have hmono := condExp_mono (m := m) herr_int (hδ b).2 (hunif.mono fun ω hω ↦ hω b (U ω b))
    rwa [condExp_of_stronglyMeasurable hm (hδ b).1 (hδ b).2] at hmono
  have hstep := condExp_gap_step_le_of_merge_bound_aux hm hx hxNext hU hRhat huStar hδU hloc heb
    hκbar hmerge
  refine hstep.trans (Filter.Eventually.of_forall fun ω ↦ le_of_eq ?_)
  dsimp only
  rw [Finset.sum_congr rfl fun b _ ↦
    (by ring : localRate (ρ b) H * δ ω b + δ ω b = (1 + localRate (ρ b) H) * δ ω b)]

/-- Constant uniform-error specialization of one-step conditional expected-gap drift
(`eq:drift`). -/
theorem expected_drift_of_uniform {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {x xNext U : Ω → ∀ b, X b} {Rhat : Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δ : B → ℝ} {ρ : B → ℝ} {H : ℕ} {μ : ℝ} {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    (hx : DiscreteMeasurable m x) (hxNext : DiscreteMeasurable mΩ xNext)
    (hU : DiscreteMeasurable mΩ U)
    (hRhat : ∀ b u y,
      StronglyMeasurable[m] (fun ω ↦ Rhat ω b u y) ∧ Integrable (fun ω ↦ Rhat ω b u y) ℙ)
    (hanch : ∀ᵐ ω ∂ℙ, ∀ b, Rhat ω b (x ω b) (x ω) = 0)
    (hunif : ∀ᵐ ω ∂ℙ, ∀ b u, |Rhat ω b u (x ω) - exactCorrection F L b u (x ω)| ≤ δ b)
    (hloc : CondLocalContraction (m := m) ℙ L x U Rhat ρ H)
    (heb : ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x ω))
    (hnext : ∀ᵐ ω ∂ℙ, xNext ω = bestColorMerge F χ (x ω) (U ω)) :
    ℙ[(fun ω ↦ gap F (xNext ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - descentRate μ ρ H κ) * gap F (x ω) + errorOffsetUniform ρ δ H κ := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr (Fin.pos (χ (Classical.arbitrary B)))
  have hacc := twoPointAccuracy_of_uniform hm hx hU (fun b u y ↦ (hRhat b u y).2) hanch hunif
  have hmerge : ∀ᵐ ω ∂ℙ,
      (∑ b : B, verifiedGain F (x ω) b (U ω b)) / (κ : ℝ) ≤ F (x ω) - F (xNext ω) :=
    hnext.mono fun ω hω ↦ by rw [hω]; exact bestColorMerge_gain_ge_avg hF χ (x ω) (U ω)
  have hstep := condExp_gap_step_le_of_merge_bound hm hx hxNext hU hRhat hacc hloc heb hκpos
    hmerge
  refine hstep.trans (Filter.Eventually.of_forall fun ω ↦ le_of_eq ?_)
  dsimp only
  rw [descentRate_def, errorOffsetUniform_def, Finset.sum_congr rfl fun b _ ↦
    (by ring : localRate (ρ b) H * δ b + δ b = (1 + localRate (ρ b) H) * δ b)]

private lemma discreteMeasurable_next_of_lt {Ω Y : Type*} {mΩ : MeasurableSpace Ω}
    {ℋ : Filtration ℕ mΩ} {x : ℕ → Ω → Y} {K k : ℕ}
    (hx : ∀ j < K, DiscreteMeasurable (ℋ j) (x j)) (hxK : DiscreteMeasurable mΩ (x K))
    (hk : k < K) : DiscreteMeasurable mΩ (x (k + 1)) := by
  by_cases hk1 : k + 1 < K
  · exact discreteMeasurable_mono (ℋ.le (k + 1)) (hx (k + 1) hk1)
  · exact (by omega : k + 1 = K) ▸ hxK

/-- Iterated multi-epoch expected-gap bound for any merge protocol satisfying a uniform `1 / κbar`
verified-gain bound with `1 ≤ κbar` (`thm:rate`, `cor:realized-rate`). -/
theorem expected_gap_rate_of_merge_bound {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {x U : ℕ → Ω → ∀ b, X b} {Rhat : ℕ → Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : B → ℝ} {ρ : B → ℝ} {H : ℕ} {μ κbar : ℝ} {K : ℕ}
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (hRhat : ∀ k < K, ∀ b u y,
      StronglyMeasurable[ℋ k] (fun ω ↦ Rhat k ω b u y) ∧ Integrable (fun ω ↦ Rhat k ω b u y) ℙ)
    (hacc : ∀ k < K, TwoPointAccuracy (m := ℋ k) ℙ F L (x k) (U k) (Rhat k) δStar δU)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ k) ℙ L (x k) (U k) (Rhat k) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω)) (hκbar : 1 ≤ κbar)
    (hmerge : ∀ k < K, ∀ᵐ ω ∂ℙ,
      (∑ b : B, verifiedGain F (x k ω) b (U k ω b)) / κbar ≤ F (x k ω) - F (x (k + 1) ω)) :
    ∫ ω, gap F (x K ω) ∂ℙ ≤
      (1 - μ * minLocalRate ρ H / κbar) ^ K * ∫ ω, gap F (x 0 ω) ∂ℙ +
        (((∑ b : B, (localRate (ρ b) H * δStar b + δU b)) / κbar) /
          (μ * minLocalRate ρ H / κbar)) *
          (1 - (1 - μ * minLocalRate ρ H / κbar) ^ K) := by
  let α : ℝ := μ * minLocalRate ρ H / κbar
  let Bconst : ℝ := (∑ b : B, (localRate (ρ b) H * δStar b + δU b)) / κbar
  have hstep_all : ∀ k < K,
      ∫ ω, gap F (x (k + 1) ω) ∂ℙ ≤ (1 - α) * ∫ ω, gap F (x k ω) ∂ℙ + Bconst := by
    intro k hk
    have hcond := condExp_gap_step_le_of_merge_bound (ℋ.le k) (hx k hk)
      (discreteMeasurable_next_of_lt hx hxK hk) (hU k hk) (hRhat k hk) (hacc k hk) (hloc k hk)
      (heb k hk) (by linarith) (hmerge k hk)
    have hgap_int := (hx k hk).integrable_comp (ℙ := ℙ) (ℋ.le k) (gap F)
    have hint_mono := integral_mono_ae integrable_condExp
      ((hgap_int.const_mul (1 - α)).add (integrable_const Bconst)) hcond
    simp only [Pi.add_apply] at hint_mono
    rwa [integral_condExp (ℋ.le k), integral_add (hgap_int.const_mul (1 - α))
      (integrable_const Bconst), integral_const_mul, integral_const, probReal_univ,
      one_smul] at hint_mono
  have hmain : ∀ k ≤ K,
      ∫ ω, gap F (x k ω) ∂ℙ ≤
        (1 - α) ^ k * ∫ ω, gap F (x 0 ω) ∂ℙ + (Bconst / α) * (1 - (1 - α) ^ k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkK : k < K := hk
      obtain ⟨ω, hω⟩ := (heb k hkK).exists
      rw [blockErrorBound_iff] at hω
      have hq0 := minLocalRate_pos (hloc k hkK).1 (hloc k hkK).2.1
      have hα_pos : 0 < α := div_pos (mul_pos hω.1 hq0) (by linarith)
      have hprod : μ * minLocalRate ρ H < 1 :=
        (mul_le_mul_of_nonneg_right hω.2.1 hq0.le).trans_lt
          (by simpa using minLocalRate_lt_one H fun b ↦ ((hloc k hkK).1 b).2)
      have hα_lt_one : α < 1 := (div_lt_one (by linarith)).mpr (hprod.trans_le hκbar)
      have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hkK)) (sub_nonneg.mpr hα_lt_one.le)
      have hstep := hstep_all k hkK
      have halg : (1 - α) * ((1 - α) ^ k * ∫ ω, gap F (x 0 ω) ∂ℙ +
            (Bconst / α) * (1 - (1 - α) ^ k)) + Bconst =
          (1 - α) ^ (k + 1) * ∫ ω, gap F (x 0 ω) ∂ℙ +
            (Bconst / α) * (1 - (1 - α) ^ (k + 1)) := by
        have hα_ne : α ≠ 0 := hα_pos.ne'; field_simp; ring
      linarith
  exact hmain K le_rfl

/-- Theorem 2 (`thm:rate`, `eq:rate`): expected-gap convergence with correction-error floor for
Algorithm 1 (`bestColorMerge`). -/
theorem expected_gap_rate {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    {x U : ℕ → Ω → ∀ b, X b} {Rhat : ℕ → Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : B → ℝ} {ρ : B → ℝ} {H : ℕ} {μ : ℝ} {K : ℕ}
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (hRhat : ∀ k < K, ∀ b u y,
      StronglyMeasurable[ℋ k] (fun ω ↦ Rhat k ω b u y) ∧ Integrable (fun ω ↦ Rhat k ω b u y) ℙ)
    (hacc : ∀ k < K, TwoPointAccuracy (m := ℋ k) ℙ F L (x k) (U k) (Rhat k) δStar δU)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ k) ℙ L (x k) (U k) (Rhat k) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge F χ (x k ω) (U k ω)) :
    ∫ ω, gap F (x K ω) ∂ℙ ≤
      (1 - descentRate μ ρ H κ) ^ K * ∫ ω, gap F (x 0 ω) ∂ℙ +
        (errorOffset ρ δStar δU H κ / descentRate μ ρ H κ) *
          (1 - (1 - descentRate μ ρ H κ) ^ K) := by
  have hκ : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast Fin.pos (χ (Classical.arbitrary B))
  have hmerge : ∀ k < K, ∀ᵐ ω ∂ℙ,
      (∑ b : B, verifiedGain F (x k ω) b (U k ω b)) / (κ : ℝ) ≤
        F (x k ω) - F (x (k + 1) ω) := fun k hk ↦
    (hnext k hk).mono fun ω hω ↦ by rw [hω]; exact bestColorMerge_gain_ge_avg hF χ (x k ω) (U k ω)
  simpa [descentRate_def, errorOffset_def] using
    expected_gap_rate_of_merge_bound ℋ hx hxK hU hRhat hacc hloc heb hκ hmerge

/-- Exact-correction deterministic-start specialization of `expected_gap_rate`: geometric decay
to zero expected gap when `δ_b^* = δ_b^U = 0` (`thm:rate`). -/
theorem expected_gap_rate_exact {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    {x U : ℕ → Ω → ∀ b, X b} {Rhat : ℕ → Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {ρ : B → ℝ} {H : ℕ} {μ : ℝ} {K : ℕ} (x₀ : ∀ b, X b) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (hRhat : ∀ k < K, ∀ b u y,
      StronglyMeasurable[ℋ k] (fun ω ↦ Rhat k ω b u y) ∧ Integrable (fun ω ↦ Rhat k ω b u y) ℙ)
    (hacc : ∀ k < K,
      TwoPointAccuracy (m := ℋ k) ℙ F L (x k) (U k) (Rhat k) (fun _ ↦ 0) (fun _ ↦ 0))
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ k) ℙ L (x k) (U k) (Rhat k) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge F χ (x k ω) (U k ω)) :
    ∫ ω, gap F (x K ω) ∂ℙ ≤ (1 - descentRate μ ρ H κ) ^ K * gap F x₀ := by
  have hrate := expected_gap_rate ℋ hF χ hx hxK hU hRhat hacc hloc heb hnext
  have herr : errorOffset ρ (fun _ ↦ 0) (fun _ ↦ 0) H κ = 0 := by simp [errorOffset_def]
  have hint0 : ∫ ω, gap F (x 0 ω) ∂ℙ = gap F x₀ := by
    simp_rw [hx0, integral_const, probReal_univ, one_smul]
  rw [herr, zero_div, zero_mul, add_zero, hint0] at hrate; exact hrate

/-- Corollary 3 (`cor:realized-rate`): expected-gap rate with `κ` replaced by any uniform upper
bound `κbar ≥ 1` on the realized number of colors `κ^*_k`. -/
theorem expected_gap_rate_realizedColors {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {x U : ℕ → Ω → ∀ b, X b} {Rhat : ℕ → Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : B → ℝ} {ρ : B → ℝ} {H : ℕ} {μ κbar : ℝ} {K : ℕ}
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (hRhat : ∀ k < K, ∀ b u y,
      StronglyMeasurable[ℋ k] (fun ω ↦ Rhat k ω b u y) ∧ Integrable (fun ω ↦ Rhat k ω b u y) ℙ)
    (hacc : ∀ k < K, TwoPointAccuracy (m := ℋ k) ℙ F L (x k) (U k) (Rhat k) δStar δU)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ k) ℙ L (x k) (U k) (Rhat k) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω)) (hκbar : 1 ≤ κbar)
    (hmono : ∀ k < K, ∀ᵐ ω ∂ℙ, F (x (k + 1) ω) ≤ F (x k ω))
    (hdrop : ∀ k < K, ∀ᵐ ω ∂ℙ,
      0 < (∑ b : B, verifiedGain F (x k ω) b (U k ω b)) → F (x (k + 1) ω) < F (x k ω))
    (hreal : ∀ k < K, ∀ᵐ ω ∂ℙ, realizedColors F (x k ω) (x (k + 1) ω) (U k ω) ≤ κbar) :
    ∫ ω, gap F (x K ω) ∂ℙ ≤
      (1 - μ * minLocalRate ρ H / κbar) ^ K * ∫ ω, gap F (x 0 ω) ∂ℙ +
        (((∑ b : B, (localRate (ρ b) H * δStar b + δU b)) / κbar) /
          (μ * minLocalRate ρ H / κbar)) *
          (1 - (1 - μ * minLocalRate ρ H / κbar) ^ K) := by
  have hmerge : ∀ k < K, ∀ᵐ ω ∂ℙ,
      (∑ b : B, verifiedGain F (x k ω) b (U k ω b)) / κbar ≤
        F (x k ω) - F (x (k + 1) ω) := fun k hk ↦ by
    filter_upwards [hmono k hk, hdrop k hk, hreal k hk] with ω hm hd hr
    exact merge_bound_of_realizedColors_le (by linarith) hm hd hr
  exact expected_gap_rate_of_merge_bound ℋ hx hxK hU hRhat hacc hloc heb hκbar hmerge

/-- Relative correction-error rate (`sec:convergence`): if
`q_b(H) δ_b^* + δ_b^U ≤ ζ q_b(H) D_b(x)` with `0 ≤ ζ < 1` at every epoch, the expected gap
contracts geometrically by `1 - (1 - ζ) * α` with zero error floor. -/
theorem expected_gap_rate_relative {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    {x U : ℕ → Ω → ∀ b, X b} {Rhat : ℕ → Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : B → ℝ} {ρ : B → ℝ} {H : ℕ} {μ ζ : ℝ} {K : ℕ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (hRhat : ∀ k < K, ∀ b u y,
      StronglyMeasurable[ℋ k] (fun ω ↦ Rhat k ω b u y) ∧ Integrable (fun ω ↦ Rhat k ω b u y) ℙ)
    (hacc : ∀ k < K, TwoPointAccuracy (m := ℋ k) ℙ F L (x k) (U k) (Rhat k) δStar δU)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ k) ℙ L (x k) (U k) (Rhat k) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hrel : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b,
      localRate (ρ b) H * δStar b + δU b ≤ ζ * localRate (ρ b) H * bestBlockDecrease F (x k ω) b)
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge F χ (x k ω) (U k ω)) :
    ∫ ω, gap F (x K ω) ∂ℙ ≤ (1 - (1 - ζ) * descentRate μ ρ H κ) ^ K * ∫ ω, gap F (x 0 ω) ∂ℙ := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr (Fin.pos (χ (Classical.arbitrary B)))
  have hstep_all : ∀ k < K,
      ∫ ω, gap F (x (k + 1) ω) ∂ℙ ≤
        (1 - (1 - ζ) * descentRate μ ρ H κ) * ∫ ω, gap F (x k ω) ∂ℙ := by
    intro k hk
    have hce_blocks := ae_all_iff.mpr fun b ↦
      condExp_verifiedGain_ge (ℋ.le k) (hx k hk) (hU k hk) (hRhat k hk) (hacc k hk) (hloc k hk) b
    have hsum_lb : ∀ᵐ ω ∂ℙ,
        (1 - ζ) * μ * minLocalRate ρ H * gap F (x k ω) - 0 ≤
          ∑ b : B, ℙ[(fun ω' ↦ verifiedGain F (x k ω') b (U k ω' b)) | ℋ k] ω := by
      filter_upwards [hce_blocks, heb k hk, hrel k hk] with ω hωb hωeb hωrel
      have hsum_blk :
          (1 - ζ) * ∑ b : B, localRate (ρ b) H * bestBlockDecrease F (x k ω) b ≤
            ∑ b : B, ℙ[(fun ω' ↦ verifiedGain F (x k ω') b (U k ω' b)) | ℋ k] ω := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ ↦ by linarith [hωb b, hωrel b]
      have hmul := mul_le_mul_of_nonneg_left
        (minLocalRate_mul_eb_le (hloc k hk).1 (hloc k hk).2.1 hωeb) (by linarith : 0 ≤ 1 - ζ)
      linarith
    have hmerge : ∀ᵐ ω ∂ℙ,
        (∑ b : B, verifiedGain F (x k ω) b (U k ω b)) / (κ : ℝ) ≤
          F (x k ω) - F (x (k + 1) ω) := (hnext k hk).mono fun ω hω ↦ by
      rw [hω]; exact bestColorMerge_gain_ge_avg hF χ (x k ω) (U k ω)
    have hcond := condExp_gap_step_of_sum_lb (ℋ.le k) (hx k hk)
      (discreteMeasurable_next_of_lt hx hxK hk) (hU k hk) hκpos hmerge hsum_lb
    have hcond' : ℙ[(fun ω ↦ gap F (x (k + 1) ω)) | ℋ k] ≤ᵐ[ℙ]
        fun ω ↦ (1 - (1 - ζ) * descentRate μ ρ H κ) * gap F (x k ω) :=
      hcond.trans (Filter.Eventually.of_forall fun ω ↦ le_of_eq (by
        dsimp only; rw [descentRate_def]; field_simp; ring))
    have hgap_int := (hx k hk).integrable_comp (ℙ := ℙ) (ℋ.le k) (gap F)
    have hint_mono := integral_mono_ae integrable_condExp (hgap_int.const_mul _) hcond'
    rwa [integral_condExp (ℋ.le k), integral_const_mul] at hint_mono
  have hmain : ∀ k ≤ K,
      ∫ ω, gap F (x k ω) ∂ℙ ≤
        (1 - (1 - ζ) * descentRate μ ρ H κ) ^ k * ∫ ω, gap F (x 0 ω) ∂ℙ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkK : k < K := hk
      have hκ_pos_nat : 0 < κ := Fin.pos (χ (Classical.arbitrary B))
      obtain ⟨ω, hω⟩ := (heb k hkK).exists
      rw [blockErrorBound_iff] at hω
      have hα_lt := descentRate_lt_one hω.2.1 (hloc k hkK).1 (hloc k hkK).2.1 hκ_pos_nat
      have hα_pos := descentRate_pos hω.1 (hloc k hkK).1 (hloc k hkK).2.1 hκ_pos_nat
      have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hkK))
        (by nlinarith : 0 ≤ 1 - (1 - ζ) * descentRate μ ρ H κ)
      rw [← mul_assoc, ← pow_succ'] at hmul
      exact (hstep_all k hkK).trans hmul
  exact hmain K le_rfl

end ConvergenceRates

/-! ### Block Geometry, Stopping Certificates, and Recorded Run Bounds -/

section GeometryAndRecorded

/-- Finite-domain block error constant `μ_fin` (`eq:finite-mu`). -/
noncomputable def muFin {B : Type*} {X : B → Type*} [Fintype B] [∀ b, Finite (X b)]
    (F : (∀ b, X b) → ℝ) : ℝ := by
  classical
  have : Fintype (∀ b, X b) := Fintype.ofFinite (∀ b, X b)
  let subopt := (Finset.univ : Finset (∀ b, X b)).filter (fun x ↦ 0 < gap F x)
  exact if h : subopt.Nonempty then
    min 1 (subopt.inf' h (fun x ↦ (∑ b : B, bestBlockDecrease F x b) / gap F x))
  else 1

/-- Definitional expansion of `muFin`. -/
theorem muFin_def {B : Type*} {X : B → Type*} [Fintype B] [∀ b, Finite (X b)]
    (F : (∀ b, X b) → ℝ) :
    muFin F =
      let : Fintype (∀ b, X b) := Fintype.ofFinite (∀ b, X b)
      let subopt := @Finset.filter (∀ b, X b) (fun x ↦ 0 < gap F x) (Classical.decPred _)
        Finset.univ
      if h : subopt.Nonempty then
        min 1 (subopt.inf' h (fun x ↦ (∑ b : B, bestBlockDecrease F x b) / gap F x))
      else 1 := by rfl

/-- Under the local-to-global optimality property on a finite product domain, `muFin F` satisfies
`BlockErrorBound F (muFin F) x` everywhere (`prop:geometry`). -/
theorem blockErrorBound_muFin {B : Type*} {X : B → Type*} [Fintype B] [∀ b, Finite (X b)]
    {F : (∀ b, X b) → ℝ} (hloc : ∀ x, (∀ b, bestBlockDecrease F x b = 0) → gap F x = 0) :
    ∀ x, BlockErrorBound F (muFin F) x := by
  classical
  have : Fintype (∀ b, X b) := Fintype.ofFinite (∀ b, X b)
  let subopt := (Finset.univ : Finset (∀ b, X b)).filter (fun x ↦ 0 < gap F x)
  by_cases hsub : ∃ x : ∀ b, X b, 0 < gap F x
  · have hne : subopt.Nonempty := let ⟨x, hx⟩ := hsub; ⟨x, Finset.mem_filter.mpr ⟨by simp, hx⟩⟩
    have hmu_eq : muFin F =
        min 1 (subopt.inf' hne (fun y ↦ (∑ b : B, bestBlockDecrease F y b) / gap F y)) := by
      rw [muFin_def]; dsimp only
      split_ifs with h
      · exact congrArg (min 1) (Finset.inf'_congr h (by ext y; simp [subopt]) fun _ _ ↦ rfl)
      · exact (h ⟨hne.choose, by simpa [subopt] using hne.choose_spec⟩).elim
    have hinf_pos :
        0 < subopt.inf' hne (fun y ↦ (∑ b : B, bestBlockDecrease F y b) / gap F y) := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      have hy_pos := (Finset.mem_filter.mp hy).2
      have ⟨b₀, hb₀⟩ : ∃ b : B, bestBlockDecrease F y b ≠ 0 := by
        by_contra hall; push Not at hall; exact hy_pos.ne' (hloc y hall)
      have hsum_pos := Finset.sum_pos' (fun b _ ↦ bestBlockDecrease_nonneg F y b)
        ⟨b₀, Finset.mem_univ b₀, lt_of_le_of_ne (bestBlockDecrease_nonneg F y b₀) hb₀.symm⟩
      exact div_pos hsum_pos hy_pos
    intro x; rw [blockErrorBound_iff, hmu_eq]
    refine ⟨lt_min zero_lt_one hinf_pos, min_le_left _ _, ?_⟩
    by_cases hx_pos : 0 < gap F x
    · have hx_mem : x ∈ subopt := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_pos⟩
      exact (le_div_iff₀ hx_pos).mp ((min_le_right 1 _).trans (Finset.inf'_le _ hx_mem))
    · have hx_zero : gap F x = 0 := le_antisymm (not_lt.mp hx_pos) (gap_nonneg F x)
      rw [hx_zero, mul_zero]; exact Finset.sum_nonneg fun b _ ↦ bestBlockDecrease_nonneg F x b
  · push Not at hsub
    have hmu_eq : muFin F = 1 := by
      rw [muFin_def]; dsimp only
      split_ifs with h
      · exact absurd (Finset.mem_filter.mp h.choose_spec).2 (not_lt.mpr (hsub h.choose))
      · rfl
    intro x; rw [blockErrorBound_iff, hmu_eq]
    refine ⟨zero_lt_one, le_rfl, ?_⟩
    rw [le_antisymm (hsub x) (gap_nonneg F x), one_mul]
    exact Finset.sum_nonneg fun b _ ↦ bestBlockDecrease_nonneg F x b

/-- Proposition 5 (`prop:geometry`, part 1): on the finite product domain, a uniform block error
bound constant `μ ∈ (0, 1]` exists iff every point with `D_b(x) = 0` for all `b` is globally
optimal. -/
theorem blockErrorBound_exists_iff {B : Type*} {X : B → Type*} [Fintype B] [∀ b, Finite (X b)]
    (F : (∀ b, X b) → ℝ) :
    (∃ μ, ∀ x, BlockErrorBound F μ x) ↔
      (∀ x, (∀ b, bestBlockDecrease F x b = 0) → gap F x = 0) := by
  constructor
  · rintro ⟨μ, hμ⟩ x hzero
    obtain ⟨hμpos, _, hle⟩ := (blockErrorBound_iff F μ x).mp (hμ x)
    simp_rw [hzero, Finset.sum_const_zero] at hle
    nlinarith [gap_nonneg F x]
  · exact fun hloc ↦ ⟨muFin F, blockErrorBound_muFin hloc⟩

/-- Proposition 5 (`prop:geometry`, `eq:stop-exact`): exact stopping certificate. -/
theorem gap_le_stop_exact {B : Type*} {X : B → Type*} [Fintype B] {F : (∀ b, X b) → ℝ}
    {μ : ℝ} {x : ∀ b, X b} (heb : BlockErrorBound F μ x) :
    gap F x ≤ (∑ b : B, bestBlockDecrease F x b) / μ := by
  rw [blockErrorBound_iff] at heb; rw [le_div_iff₀ heb.1, mul_comm]; exact heb.2.2

/-- Proposition 5 (`prop:geometry`, `eq:stop-inexact`, minimizer-point version): stopping
certificate from computable lower bounds `fLower b ≤ surrogateMin L Rhat b x` and
minimizer-point error bounds `δStar b`. -/
theorem gap_le_stop_inexact_of_minimizer {B : Type*} {X : B → Type*} [Fintype B]
    [∀ b, Finite (X b)] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} {μ : ℝ} {x : ∀ b, X b} (heb : BlockErrorBound F μ x)
    (fLower δStar : B → ℝ) (hfLower : ∀ b, fLower b ≤ surrogateMin L Rhat b x)
    (hδStar : ∀ b, ∃ uStar : X b,
      (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ δStar b) :
    gap F x ≤ (∑ b : B, (δStar b - fLower b)) / μ := by
  have hμ_pos := ((blockErrorBound_iff F μ x).mp heb).1
  have hblk : ∀ b : B, bestBlockDecrease F x b ≤ δStar b - fLower b := fun b ↦ by
    linarith [surrogateMin_le_neg_bestBlockDecrease L Rhat (hδStar b), hfLower b]
  exact (gap_le_stop_exact heb).trans
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ ↦ hblk b) hμ_pos.le)

/-- Proposition 5 (`prop:geometry`, `eq:stop-inexact`, uniform version): stopping certificate from
uniform error bounds `δ_b` and computable lower bounds `fLower_b ≤ surrogateMin L Rhat b x`. -/
theorem gap_le_stop_inexact {B : Type*} {X : B → Type*} [Fintype B] [∀ b, Finite (X b)]
    {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ} {Rhat : ∀ b, X b → (∀ b', X b') → ℝ}
    {μ : ℝ} {x : ∀ b, X b} (heb : BlockErrorBound F μ x) (fLower δ : B → ℝ)
    (hfLower : ∀ b, fLower b ≤ surrogateMin L Rhat b x)
    (hunif : ∀ b u, |Rhat b u x - exactCorrection F L b u x| ≤ δ b) :
    gap F x ≤ (∑ b : B, (δ b - fLower b)) / μ :=
  gap_le_stop_inexact_of_minimizer heb fLower δ hfLower fun b ↦
    exists_minimizer_of_unif hunif b

/-- Realized local progress fraction `Q_b := - f̂_b(U_b; x) / (- f̂_b^*)` when `- f̂_b^* > 0`
and `0` otherwise (`dev:prop:recorded`). -/
noncomputable def realizedQuality {B : Type*} {X : B → Type*}
    (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) (b : B) (x U : ∀ b, X b) : ℝ :=
  if 0 < - surrogateMin L Rhat b x then
    (- surrogateChange L Rhat b (U b) x) / (- surrogateMin L Rhat b x)
  else 0

/-- Definitional expansion of `realizedQuality`. -/
theorem realizedQuality_def {B : Type*} {X : B → Type*}
    (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) (b : B) (x U : ∀ b, X b) :
    realizedQuality L Rhat b x U =
      if 0 < - surrogateMin L Rhat b x then
        (- surrogateChange L Rhat b (U b) x) / (- surrogateMin L Rhat b x)
      else 0 := by rfl

/-- Whenever the returned proposal scores no worse than keeping the current block
(`surrogateChange L Rhat b (U b) x ≤ 0`), `realizedQuality L Rhat b x U ∈ [0, 1]`. -/
theorem realizedQuality_mem_Icc {B : Type*} {X : B → Type*}
    (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) (b : B) [Finite (X b)]
    (x U : ∀ b, X b) (hscore : surrogateChange L Rhat b (U b) x ≤ 0) :
    realizedQuality L Rhat b x U ∈ Set.Icc 0 1 := by
  rw [realizedQuality_def]; split_ifs with hpos
  · have hmin := surrogateMin_le L Rhat x (U b)
    exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Epoch descent coefficient `α_k := min {1, (∑ b Q_b D_b(x)) / (κbar Δ(x))}` when `Δ(x) > 0`
and `0` otherwise (`dev:prop:recorded`). -/
noncomputable def recordedAlpha {B : Type*} {X : B → Type*} [Fintype B]
    (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ)
    (x U : ∀ b, X b) (κbar : ℝ) : ℝ :=
  if 0 < gap F x then
    min 1 ((∑ b : B, realizedQuality L Rhat b x U * bestBlockDecrease F x b) / (κbar * gap F x))
  else 0

/-- Definitional expansion of `recordedAlpha`. -/
theorem recordedAlpha_def {B : Type*} {X : B → Type*} [Fintype B]
    (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ)
    (x U : ∀ b, X b) (κbar : ℝ) :
    recordedAlpha F L Rhat x U κbar =
      if 0 < gap F x then
        min 1 ((∑ b : B, realizedQuality L Rhat b x U * bestBlockDecrease F x b) /
          (κbar * gap F x))
      else 0 := by rfl

/-- `recordedAlpha` always lies in `[0, 1]` when `surrogateChange ≤ 0` and `0 < κbar`. -/
theorem recordedAlpha_mem_Icc {B : Type*} {X : B → Type*} [Fintype B] [∀ b, Finite (X b)]
    (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ)
    (x U : ∀ b, X b) {κbar : ℝ} (hκbar : 0 < κbar)
    (hscore : ∀ b, surrogateChange L Rhat b (U b) x ≤ 0) :
    recordedAlpha F L Rhat x U κbar ∈ Set.Icc 0 1 := by
  rw [recordedAlpha_def]; split_ifs with hpos
  · refine ⟨le_min zero_le_one (div_nonneg (Finset.sum_nonneg fun b _ ↦ ?_)
        (mul_pos hκbar hpos).le), min_le_left _ _⟩
    exact mul_nonneg (realizedQuality_mem_Icc L Rhat b x U (hscore b)).1
      (bestBlockDecrease_nonneg F x b)
  · exact ⟨le_rfl, zero_le_one⟩

/-- Epoch recorded error offset `B_k := κbar⁻¹ ∑ b (Q_b e_b^* + e_b^U)` (`dev:prop:recorded`). -/
noncomputable def recordedOffset {B : Type*} {X : B → Type*} [Fintype B]
    (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ)
    (x U : ∀ b, X b) (eStar eU : B → ℝ) (κbar : ℝ) : ℝ :=
  (∑ b : B, (realizedQuality L Rhat b x U * eStar b + eU b)) / κbar

/-- Definitional expansion of `recordedOffset`. -/
theorem recordedOffset_def {B : Type*} {X : B → Type*} [Fintype B]
    (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ)
    (x U : ∀ b, X b) (eStar eU : B → ℝ) (κbar : ℝ) :
    recordedOffset L Rhat x U eStar eU κbar =
      (∑ b : B, (realizedQuality L Rhat b x U * eStar b + eU b)) / κbar := by rfl

/-- Proposition 6 (`dev:prop:recorded`, `dev:eq:recorded`): single-epoch recorded-trajectory gap
bound for any non-worsening merge satisfying the `1 / κbar` verified-gain bound (`0 < κbar`). -/
theorem recorded_step_bound {B : Type*} {X : B → Type*} [Fintype B] [∀ b, Finite (X b)]
    {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ} {Rhat : ∀ b, X b → (∀ b', X b') → ℝ}
    {x xNext U : ∀ b, X b} {eStar eU : B → ℝ} {κbar : ℝ}
    (hgap : 0 < gap F x) (hκbar : 0 < κbar) (hmono : F xNext ≤ F x)
    (hmerge : (∑ b : B, verifiedGain F x b (U b)) / κbar ≤ F x - F xNext)
    (hscore : ∀ b, surrogateChange L Rhat b (U b) x ≤ 0)
    (heStar : ∀ b, ∃ uStar : X b,
      (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ eStar b)
    (heU : ∀ b, |Rhat b (U b) x - exactCorrection F L b (U b) x| ≤ eU b) :
    gap F xNext ≤ min (gap F x)
      ((1 - recordedAlpha F L Rhat x U κbar) * gap F x +
        recordedOffset L Rhat x U eStar eU κbar) := by
  refine le_min (by rw [gap_def, gap_def]; linarith) ?_
  have hblk : ∀ b : B,
      realizedQuality L Rhat b x U * bestBlockDecrease F x b -
        (realizedQuality L Rhat b x U * eStar b + eU b) ≤ verifiedGain F x b (U b) := by
    intro b
    by_cases hDhat : 0 < - surrogateMin L Rhat b x
    · have hDhat_lb : bestBlockDecrease F x b - eStar b ≤ - surrogateMin L Rhat b x := by
        linarith [surrogateMin_le_neg_bestBlockDecrease L Rhat (heStar b)]
      have hQ_eq : realizedQuality L Rhat b x U * (- surrogateMin L Rhat b x) =
          - surrogateChange L Rhat b (U b) x := by
        rw [realizedQuality_def]; split_ifs; exact div_mul_cancel₀ _ hDhat.ne'
      have hmul : realizedQuality L Rhat b x U * bestBlockDecrease F x b -
          realizedQuality L Rhat b x U * eStar b ≤ - surrogateChange L Rhat b (U b) x := by
        simpa [mul_sub, hQ_eq] using
          mul_le_mul_of_nonneg_left hDhat_lb (realizedQuality_mem_Icc L Rhat b x U (hscore b)).1
      linarith [surrogateChange_eq_condChange_add F L Rhat b (U b) x,
        (neg_le_abs _).trans (heU b), neg_condChange_le_verifiedGain F x b (U b)]
    · have hQ_zero : realizedQuality L Rhat b x U = 0 := by
        rw [realizedQuality_def]; split_ifs; rfl
      rw [hQ_zero, zero_mul, zero_mul, zero_add, zero_sub]
      linarith [(abs_nonneg _).trans (heU b), verifiedGain_nonneg F x b (U b)]
  have hsum :
      (∑ b : B, realizedQuality L Rhat b x U * bestBlockDecrease F x b) -
        ∑ b : B, (realizedQuality L Rhat b x U * eStar b + eU b) ≤
        ∑ b : B, verifiedGain F x b (U b) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun b _ ↦ hblk b
  have hα_le : recordedAlpha F L Rhat x U κbar * gap F x ≤
      (∑ b : B, realizedQuality L Rhat b x U * bestBlockDecrease F x b) / κbar := by
    rw [recordedAlpha_def]; split_ifs
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hgap.le).trans_eq ?_
    field_simp [hκbar.ne', hgap.ne']
  have hdiv := div_le_div_of_nonneg_right hsum hκbar.le
  rw [sub_div, ← recordedOffset_def] at hdiv; rw [gap_def] at hα_le
  rw [gap_def, gap_def, sub_mul, one_mul]
  linarith

/-- Proposition 6 (`dev:prop:recorded`), Algorithm 1 (`bestColorMerge`) specialization. -/
theorem recorded_step_bound_bestColorMerge {B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} {x U : ∀ b, X b} {eStar eU : B → ℝ}
    (hgap : 0 < gap F x) (hscore : ∀ b, surrogateChange L Rhat b (U b) x ≤ 0)
    (heStar : ∀ b, ∃ uStar : X b,
      (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ eStar b)
    (heU : ∀ b, |Rhat b (U b) x - exactCorrection F L b (U b) x| ≤ eU b) :
    gap F (bestColorMerge F χ x U) ≤ min (gap F x)
      ((1 - recordedAlpha F L Rhat x U κ) * gap F x +
        recordedOffset L Rhat x U eStar eU κ) := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr (Fin.pos (χ (Classical.arbitrary B)))
  exact recorded_step_bound hgap hκpos (bestColorMerge_loss_le hF χ x U)
    (bestColorMerge_gain_ge_avg hF χ x U) hscore heStar heU

/-- Recorded upper envelope `E_k` along a trajectory (`dev:prop:recorded`). -/
noncomputable def recordedEnvelope {B : Type*} {X : B → Type*} [Fintype B]
    (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (Rhat : ℕ → ∀ b, X b → (∀ b', X b') → ℝ) (x U : ℕ → ∀ b, X b)
    (eStar eU : ℕ → B → ℝ) (κbar : ℕ → ℝ) : ℕ → ℝ
  | 0 => gap F (x 0)
  | k + 1 =>
    let E := recordedEnvelope F L Rhat x U eStar eU κbar k
    if 0 < gap F (x k) then
      let α := recordedAlpha F L (Rhat k) (x k) (U k) (κbar k)
      let B := recordedOffset L (Rhat k) (x k) (U k) (eStar k) (eU k) (κbar k)
      min E ((1 - α) * E + B)
    else E

/-- Base-case identity for `recordedEnvelope`. -/
@[simp]
theorem recordedEnvelope_zero {B : Type*} {X : B → Type*} [Fintype B]
    (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (Rhat : ℕ → ∀ b, X b → (∀ b', X b') → ℝ) (x U : ℕ → ∀ b, X b)
    (eStar eU : ℕ → B → ℝ) (κbar : ℕ → ℝ) :
    recordedEnvelope F L Rhat x U eStar eU κbar 0 = gap F (x 0) := by rfl

/-- Recursive step expansion of `recordedEnvelope`. -/
theorem recordedEnvelope_succ {B : Type*} {X : B → Type*} [Fintype B]
    (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (Rhat : ℕ → ∀ b, X b → (∀ b', X b') → ℝ) (x U : ℕ → ∀ b, X b)
    (eStar eU : ℕ → B → ℝ) (κbar : ℕ → ℝ) (k : ℕ) :
    recordedEnvelope F L Rhat x U eStar eU κbar (k + 1) =
      let E := recordedEnvelope F L Rhat x U eStar eU κbar k
      if 0 < gap F (x k) then
        let α := recordedAlpha F L (Rhat k) (x k) (U k) (κbar k)
        let B := recordedOffset L (Rhat k) (x k) (U k) (eStar k) (eU k) (κbar k)
        min E ((1 - α) * E + B)
      else E := by rfl

/-- Proposition 6 (`dev:prop:recorded`): `gap F (x k) ≤ recordedEnvelope ... k` for every `k`. -/
theorem recorded_envelope_le {B : Type*} {X : B → Type*} [Fintype B] [∀ b, Finite (X b)]
    {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {Rhat : ℕ → ∀ b, X b → (∀ b', X b') → ℝ} {x U : ℕ → ∀ b, X b}
    {eStar eU : ℕ → B → ℝ} {κbar : ℕ → ℝ}
    (hκbar : ∀ k, 0 < κbar k) (hmono : ∀ k, F (x (k + 1)) ≤ F (x k))
    (hmerge : ∀ k, 0 < gap F (x k) →
      (∑ b : B, verifiedGain F (x k) b (U k b)) / κbar k ≤ F (x k) - F (x (k + 1)))
    (hscore : ∀ k, 0 < gap F (x k) → ∀ b, surrogateChange L (Rhat k) b (U k b) (x k) ≤ 0)
    (heStar : ∀ k, 0 < gap F (x k) → ∀ b, ∃ uStar : X b,
      (∀ u, condChange F (x k) b uStar ≤ condChange F (x k) b u) ∧
      |Rhat k b uStar (x k) - exactCorrection F L b uStar (x k)| ≤ eStar k b)
    (heU : ∀ k, 0 < gap F (x k) →
      ∀ b, |Rhat k b (U k b) (x k) - exactCorrection F L b (U k b) (x k)| ≤ eU k b)
    (k : ℕ) :
    gap F (x k) ≤ recordedEnvelope F L Rhat x U eStar eU κbar k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [recordedEnvelope_succ]; dsimp only
    split_ifs with hpos
    · have hstep := recorded_step_bound hpos (hκbar k) (hmono k) (hmerge k hpos)
        (hscore k hpos) (heStar k hpos) (heU k hpos)
      have hα_le := (recordedAlpha_mem_Icc F L (Rhat k) (x k) (U k) (hκbar k) (hscore k hpos)).2
      have hmul := add_le_add_left (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα_le))
        (recordedOffset L (Rhat k) (x k) (U k) (eStar k) (eU k) (κbar k))
      exact hstep.trans (min_le_min ih hmul)
    · have hle_gap : gap F (x (k + 1)) ≤ gap F (x k) := by
        rw [gap_def, gap_def]; linarith [hmono k]
      exact hle_gap.trans ih

end GeometryAndRecorded

end Papers.arxiv_2610_28286

end
