module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyi Zheng, Ying Jin, "Online Selective
   Conformal Prediction with Asymmetric Rules: A Permutation Test Approach", arXiv:2602.10018
   (v1), https://arxiv.org/abs/2602.10018v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Statistics.Resampling.PermutationTest
public import Papers.arxiv_2602_10018.Basic

/-!
# Full-Orbit Selective Permutation P-Values and Conditional Calibration

Defines the full-group selective permutation $p$-values (`selOrbitPValue`,
`selOrbitRandPValue`) over any finite group action `MulAction G 𝒳` and proves exact
finite-sample selection-conditional super-uniformity and randomized calibration under any
`ProbabilityTheory.IsGroupInvariantLaw G P`.

## Main declarations

- `Papers.arxiv_2602_10018.selOrbitRefCard`, `Papers.arxiv_2602_10018.selOrbitGeCount`
- `Papers.arxiv_2602_10018.selOrbitGtCount`, `Papers.arxiv_2602_10018.selOrbitEqCount`
- `Papers.arxiv_2602_10018.selOrbitPValue`, `Papers.arxiv_2602_10018.selOrbitRandPValue`
- `Papers.arxiv_2602_10018.measureReal_selOrbitPValue_le`
- `Papers.arxiv_2602_10018.cond_measureReal_selOrbitPValue_le`
- `Papers.arxiv_2602_10018.measureReal_prod_selOrbitRandPValue_eq`
- `Papers.arxiv_2602_10018.cond_measureReal_prod_selOrbitRandPValue_eq`

## Source correspondence

Supports Section 2.2 (`method.tex`) and Appendix B.1 (`appendix.tex`) of `arXiv:2602.10018v1`
for the full permutation reference set `\Pi_t^\star = \Pi_t` in Theorem `\label{thm: general scc}`.

## Formalization Notes

None in this module; statement discrepancies in downstream sections are documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10018

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

section SelectiveOrbit

variable (G : Type*) [Monoid G] [Fintype G] {𝒳 : Type*} [MulAction G 𝒳]

/-- Full-orbit selective reference cardinality
`#{g : G | g = 1 ∨ sel (g • x) = true}`. The `g = 1` disjunct guarantees positivity even off
the selected region. -/
noncomputable def selOrbitRefCard (sel : 𝒳 → Bool) (x : 𝒳) : ℕ := by
  classical exact (Finset.univ.filter fun g : G ↦ g = 1 ∨ sel (g • x) = true).card

/-- Full-orbit selective upper-tail count
`#{g : G | (g = 1 ∨ sel (g • x) = true) ∧ V x ≤ V (g • x)}`. -/
noncomputable def selOrbitGeCount (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) : ℕ := by
  classical exact (Finset.univ.filter fun g : G ↦
    (g = 1 ∨ sel (g • x) = true) ∧ V x ≤ V (g • x)).card

/-- Full-orbit selective strict upper-tail count
`#{g : G | (g = 1 ∨ sel (g • x) = true) ∧ V x < V (g • x)}`. -/
noncomputable def selOrbitGtCount (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) : ℕ := by
  classical exact (Finset.univ.filter fun g : G ↦
    (g = 1 ∨ sel (g • x) = true) ∧ V x < V (g • x)).card

/-- Full-orbit selective tie count
`#{g : G | (g = 1 ∨ sel (g • x) = true) ∧ V (g • x) = V x}`. -/
noncomputable def selOrbitEqCount (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) : ℕ := by
  classical exact (Finset.univ.filter fun g : G ↦
    (g = 1 ∨ sel (g • x) = true) ∧ V (g • x) = V x).card

/-- Selective full-group permutation $p$-value `selOrbitGeCount / selOrbitRefCard`. -/
noncomputable def selOrbitPValue (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  (selOrbitGeCount G sel V x : ℝ) / (selOrbitRefCard G sel x : ℝ)

/-- Randomized selective full-group permutation $p$-value
`(selOrbitGtCount + u * selOrbitEqCount) / selOrbitRefCard`. -/
noncomputable def selOrbitRandPValue (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) (u : ℝ) : ℝ :=
  ((selOrbitGtCount G sel V x : ℝ) + u * (selOrbitEqCount G sel V x : ℝ)) /
    (selOrbitRefCard G sel x : ℝ)

/-- Definitional equation for `selOrbitRefCard`. -/
theorem selOrbitRefCard_def (sel : 𝒳 → Bool) (x : 𝒳) : selOrbitRefCard G sel x =
    (by classical
      exact (Finset.univ.filter fun g : G ↦ g = 1 ∨ sel (g • x) = true).card) := by
  rfl

/-- Definitional equation for `selOrbitGeCount`. -/
theorem selOrbitGeCount_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) :
    selOrbitGeCount G sel V x = (by classical
      exact (Finset.univ.filter fun g : G ↦
        (g = 1 ∨ sel (g • x) = true) ∧ V x ≤ V (g • x)).card) := by
  rfl

/-- Definitional equation for `selOrbitGtCount`. -/
theorem selOrbitGtCount_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) :
    selOrbitGtCount G sel V x = (by classical
      exact (Finset.univ.filter fun g : G ↦
        (g = 1 ∨ sel (g • x) = true) ∧ V x < V (g • x)).card) := by
  rfl

/-- Definitional equation for `selOrbitEqCount`. -/
theorem selOrbitEqCount_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) :
    selOrbitEqCount G sel V x = (by classical
      exact (Finset.univ.filter fun g : G ↦
        (g = 1 ∨ sel (g • x) = true) ∧ V (g • x) = V x).card) := by
  rfl

/-- Definitional equation for `selOrbitPValue`. -/
theorem selOrbitPValue_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) :
    selOrbitPValue G sel V x =
      (selOrbitGeCount G sel V x : ℝ) / (selOrbitRefCard G sel x : ℝ) := by
  rfl

/-- Definitional equation for `selOrbitRandPValue`. -/
theorem selOrbitRandPValue_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) (u : ℝ) :
    selOrbitRandPValue G sel V x u =
      ((selOrbitGtCount G sel V x : ℝ) + u * (selOrbitEqCount G sel V x : ℝ)) /
        (selOrbitRefCard G sel x : ℝ) := by
  rfl

/-- Positivity of `selOrbitRefCard`. -/
theorem one_le_selOrbitRefCard (sel : 𝒳 → Bool) (x : 𝒳) :
    1 ≤ selOrbitRefCard G sel x := by
  classical
  rw [selOrbitRefCard_def]
  exact Finset.one_le_card.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ 1, Or.inl rfl⟩⟩

end SelectiveOrbit

section SelectiveOrbitProofs

variable (G : Type*) [Group G] [Fintype G] {𝒳 : Type*} [MeasurableSpace 𝒳] [MulAction G 𝒳]
  [MeasurableConstSMul G 𝒳]

/-- Measurability of `selOrbitRefCard`. -/
theorem measurable_selOrbitRefCard {sel : 𝒳 → Bool} (hsel : Measurable sel) :
    Measurable (selOrbitRefCard G sel) := by
  classical
  have hfun : selOrbitRefCard G sel = fun x ↦
      ∑ g : G, if g = 1 ∨ sel (g • x) = true then (1 : ℕ) else 0 := by
    ext x; rw [selOrbitRefCard_def, Finset.card_filter]
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun g _ ↦
    Measurable.ite ?_ measurable_const measurable_const
  by_cases hg : g = 1
  · simp [hg]
  · simp only [hg, false_or]
    exact (hsel.comp (measurable_const_smul g)) (measurableSet_singleton true)

/-- Measurability of `selOrbitPValue`. -/
theorem measurable_selOrbitPValue {sel : 𝒳 → Bool} (hsel : Measurable sel) {V : 𝒳 → ℝ}
    (hV : Measurable V) : Measurable (selOrbitPValue G sel V) := by
  classical
  have hge : Measurable (selOrbitGeCount G sel V) := by
    have hfun : selOrbitGeCount G sel V = fun x ↦
        ∑ g : G, if (g = 1 ∨ sel (g • x) = true) ∧ V x ≤ V (g • x) then (1 : ℕ) else 0 := by
      ext x; rw [selOrbitGeCount_def, Finset.card_filter]
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun g _ ↦
      Measurable.ite ?_ measurable_const measurable_const
    have h1 : MeasurableSet {x : 𝒳 | g = 1 ∨ sel (g • x) = true} := by
      by_cases hg : g = 1
      · simp [hg]
      · simp only [hg, false_or]
        exact (hsel.comp (measurable_const_smul g)) (measurableSet_singleton true)
    exact h1.inter (measurableSet_le hV (hV.comp (measurable_const_smul g)))
  have hp : selOrbitPValue G sel V =
      fun x ↦ (selOrbitGeCount G sel V x : ℝ) / (selOrbitRefCard G sel x : ℝ) := by
    ext x; rw [selOrbitPValue_def]
  rw [hp]
  exact ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hge).div
    ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (measurable_selOrbitRefCard G hsel))

/-- Measurability of `p ↦ selOrbitRandPValue G sel V p.1 p.2`. -/
theorem measurable_selOrbitRandPValue {sel : 𝒳 → Bool} (hsel : Measurable sel) {V : 𝒳 → ℝ}
    (hV : Measurable V) : Measurable fun p : 𝒳 × ℝ ↦ selOrbitRandPValue G sel V p.1 p.2 := by
  classical
  have hgt : Measurable (selOrbitGtCount G sel V) := by
    have hfun : selOrbitGtCount G sel V = fun x ↦
        ∑ g : G, if (g = 1 ∨ sel (g • x) = true) ∧ V x < V (g • x) then (1 : ℕ) else 0 := by
      ext x; rw [selOrbitGtCount_def, Finset.card_filter]
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun g _ ↦
      Measurable.ite ?_ measurable_const measurable_const
    have h1 : MeasurableSet {x : 𝒳 | g = 1 ∨ sel (g • x) = true} := by
      by_cases hg : g = 1
      · simp [hg]
      · simp only [hg, false_or]
        exact (hsel.comp (measurable_const_smul g)) (measurableSet_singleton true)
    exact h1.inter (measurableSet_lt hV (hV.comp (measurable_const_smul g)))
  have heq : Measurable (selOrbitEqCount G sel V) := by
    have hfun : selOrbitEqCount G sel V = fun x ↦
        ∑ g : G, if (g = 1 ∨ sel (g • x) = true) ∧ V (g • x) = V x then (1 : ℕ) else 0 := by
      ext x; rw [selOrbitEqCount_def, Finset.card_filter]
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun g _ ↦
      Measurable.ite ?_ measurable_const measurable_const
    have h1 : MeasurableSet {x : 𝒳 | g = 1 ∨ sel (g • x) = true} := by
      by_cases hg : g = 1
      · simp [hg]
      · simp only [hg, false_or]
        exact (hsel.comp (measurable_const_smul g)) (measurableSet_singleton true)
    exact h1.inter (measurableSet_eq_fun (hV.comp (measurable_const_smul g)) hV)
  have hp : (fun p : 𝒳 × ℝ ↦ selOrbitRandPValue G sel V p.1 p.2) = fun p ↦
      ((selOrbitGtCount G sel V p.1 : ℝ) + p.2 * (selOrbitEqCount G sel V p.1 : ℝ)) /
        (selOrbitRefCard G sel p.1 : ℝ) := by
    ext p; rw [selOrbitRandPValue_def]
  rw [hp]
  exact (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
        (hgt.comp measurable_fst)).add
      (measurable_snd.mul ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
        (heq.comp measurable_fst)))).div
    ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_selOrbitRefCard G hsel).comp measurable_fst))

omit [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳] in
private lemma selOrbit_smul_ref_eq (sel : 𝒳 → Bool) (x : 𝒳) {h : G}
    (hh : sel (h • x) = true) :
    (by classical exact (Finset.univ.filter fun g : G ↦ g = 1 ∨ sel (g • (h • x)) = true)) =
      (by classical
        exact (Finset.univ.filter fun k : G ↦ sel (k • x) = true).image (· * h⁻¹)) := by
  classical
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ← mul_smul]
  constructor
  · rintro (rfl | hg)
    · exact ⟨h, hh, mul_inv_cancel h⟩
    · exact ⟨g * h, hg, mul_inv_cancel_right g h⟩
  · rintro ⟨k, hk, rfl⟩
    right
    simpa [inv_mul_cancel_right] using hk

omit [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳] in
private lemma selOrbitPValue_smul_eq (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) {h : G}
    (hh : sel (h • x) = true) :
    selOrbitPValue G sel V (h • x) =
      (by classical
        let R := Finset.univ.filter fun k : G ↦ sel (k • x) = true
        exact ((R.filter fun k ↦ V (h • x) ≤ V (k • x)).card : ℝ) / (R.card : ℝ)) := by
  classical
  rw [selOrbitPValue_def, selOrbitRefCard_def, selOrbitGeCount_def]
  set R := Finset.univ.filter fun k : G ↦ sel (k • x) = true
  have href :
      (Finset.univ.filter fun g : G ↦ g = 1 ∨ sel (g • (h • x)) = true).card = R.card := by
    rw [selOrbit_smul_ref_eq G sel x hh]
    exact Finset.card_image_of_injective R (mul_left_injective h⁻¹)
  have hge : (Finset.univ.filter fun g : G ↦
      (g = 1 ∨ sel (g • (h • x)) = true) ∧ V (h • x) ≤ V (g • (h • x))).card =
      (R.filter fun k ↦ V (h • x) ≤ V (k • x)).card := by
    refine Finset.card_bij (fun g _ ↦ g * h) ?_ (fun _ _ _ _ heq ↦ mul_right_cancel heq) ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mul_smul, R] at hg ⊢
      refine ⟨?_, hg.2⟩
      rcases hg.1 with rfl | hg1
      · simpa using hh
      · exact hg1
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hk
      refine ⟨k * h⁻¹, ?_, inv_mul_cancel_right k h⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mul_smul, inv_mul_cancel_right]
      exact ⟨Or.inr hk.1, hk.2⟩
  rw [href, hge]

omit [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳] in
private lemma selOrbitRandPValue_smul_eq (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) (u : ℝ) {h : G}
    (hh : sel (h • x) = true) :
    selOrbitRandPValue G sel V (h • x) u =
      (by classical
        let R := Finset.univ.filter fun k : G ↦ sel (k • x) = true
        exact (((R.filter fun k ↦ V (h • x) < V (k • x)).card : ℝ) +
            u * ((R.filter fun k ↦ V (k • x) = V (h • x)).card : ℝ)) / (R.card : ℝ)) := by
  classical
  rw [selOrbitRandPValue_def, selOrbitRefCard_def, selOrbitGtCount_def, selOrbitEqCount_def]
  set R := Finset.univ.filter fun k : G ↦ sel (k • x) = true
  have href :
      (Finset.univ.filter fun g : G ↦ g = 1 ∨ sel (g • (h • x)) = true).card = R.card := by
    rw [selOrbit_smul_ref_eq G sel x hh]
    exact Finset.card_image_of_injective R (mul_left_injective h⁻¹)
  have hgt : (Finset.univ.filter fun g : G ↦
      (g = 1 ∨ sel (g • (h • x)) = true) ∧ V (h • x) < V (g • (h • x))).card =
      (R.filter fun k ↦ V (h • x) < V (k • x)).card := by
    refine Finset.card_bij (fun g _ ↦ g * h) ?_ (fun _ _ _ _ heq ↦ mul_right_cancel heq) ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mul_smul, R] at hg ⊢
      refine ⟨?_, hg.2⟩
      rcases hg.1 with rfl | hg1
      · simpa using hh
      · exact hg1
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hk
      refine ⟨k * h⁻¹, ?_, inv_mul_cancel_right k h⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mul_smul, inv_mul_cancel_right]
      exact ⟨Or.inr hk.1, hk.2⟩
  have heq : (Finset.univ.filter fun g : G ↦
      (g = 1 ∨ sel (g • (h • x)) = true) ∧ V (g • (h • x)) = V (h • x)).card =
      (R.filter fun k ↦ V (k • x) = V (h • x)).card := by
    refine Finset.card_bij (fun g _ ↦ g * h) ?_ (fun _ _ _ _ heq ↦ mul_right_cancel heq) ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mul_smul, R] at hg ⊢
      refine ⟨?_, hg.2⟩
      rcases hg.1 with rfl | hg1
      · simpa using hh
      · exact hg1
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hk
      refine ⟨k * h⁻¹, ?_, inv_mul_cancel_right k h⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mul_smul, inv_mul_cancel_right]
      exact ⟨Or.inr hk.1, hk.2⟩
  rw [href, hgt, heq]

/-- **Full-group selective permutation validity (joint probability form)**: under a `G`-invariant
probability measure `P`, the joint probability that `sel x = true` and `selOrbitPValue ≤ α` is
at most `α * P.real {x | sel x = true}`. -/
theorem measureReal_selOrbitPValue_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {sel : 𝒳 → Bool} (hsel : Measurable sel)
    {V : 𝒳 → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α) :
    P.real {x : 𝒳 | sel x = true ∧ selOrbitPValue G sel V x ≤ α} ≤
      α * P.real {x : 𝒳 | sel x = true} := by
  classical
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  let S_event : Set 𝒳 := {x | sel x = true}
  let E_event : Set 𝒳 := {x | sel x = true ∧ selOrbitPValue G sel V x ≤ α}
  have hS_meas : MeasurableSet S_event := hsel (measurableSet_singleton true)
  have hE_meas : MeasurableSet E_event :=
    hS_meas.inter (measurableSet_le (measurable_selOrbitPValue G hsel hV) measurable_const)
  have hint_E : ∀ h : G, Integrable (((fun x ↦ h • x) ⁻¹' E_event).indicator (1 : 𝒳 → ℝ)) P :=
    fun h ↦ (integrable_const (1 : ℝ)).indicator (hE_meas.preimage (measurable_const_smul h))
  have hint_S : ∀ h : G, Integrable (((fun x ↦ h • x) ⁻¹' S_event).indicator (1 : 𝒳 → ℝ)) P :=
    fun h ↦ (integrable_const (1 : ℝ)).indicator (hS_meas.preimage (measurable_const_smul h))
  have hE_orb : ∀ h : G, P.real ((fun x ↦ h • x) ⁻¹' E_event) = P.real E_event := fun h ↦ by
    rw [Measure.real, ← Measure.map_apply (measurable_const_smul h) hE_meas, hP h, ← Measure.real]
  have hS_orb : ∀ h : G, P.real ((fun x ↦ h • x) ⁻¹' S_event) = P.real S_event := fun h ↦ by
    rw [Measure.real, ← Measure.map_apply (measurable_const_smul h) hS_meas, hP h, ← Measure.real]
  have hpt : ∀ x : 𝒳,
      ∑ h : G, ((fun y ↦ h • y) ⁻¹' E_event).indicator (1 : 𝒳 → ℝ) x ≤
        α * ∑ h : G, ((fun y ↦ h • y) ⁻¹' S_event).indicator (1 : 𝒳 → ℝ) x := fun x ↦ by
    let R := Finset.univ.filter fun k : G ↦ sel (k • x) = true
    have hRHS :
        (∑ h : G, ((fun y ↦ h • y) ⁻¹' S_event).indicator (1 : 𝒳 → ℝ) x) = (R.card : ℝ) := by
      simp [S_event, Set.indicator_apply, R, Finset.sum_boole]
    have hLHS : (∑ h : G, ((fun y ↦ h • y) ⁻¹' E_event).indicator (1 : 𝒳 → ℝ) x) =
        ((R.filter fun h ↦ ((R.filter fun k ↦ V (h • x) ≤ V (k • x)).card : ℝ) ≤
          α * (R.card : ℝ)).card : ℝ) := by
      have hzero : ∀ h : G, ¬ sel (h • x) = true →
          ((fun y ↦ h • y) ⁻¹' E_event).indicator (1 : 𝒳 → ℝ) x = 0 := fun h hnot' ↦ by
        simp [E_event, hnot']
      rw [← Finset.sum_filter_of_ne (p := fun h : G ↦ sel (h • x) = true)
        (fun h _ hne ↦ by by_contra hnot; exact hne (hzero h hnot))]
      simp only [Finset.sum_boole, Set.indicator_apply, Pi.one_apply, Set.mem_preimage, E_event,
        Set.mem_ofPred_eq]
      congr 2
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R]
      constructor
      · rintro ⟨hh, -, hmem⟩
        have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨h, by simpa [R]⟩)
        rw [selOrbitPValue_smul_eq G sel V x hh, div_le_iff₀ hRpos] at hmem
        exact ⟨hh, hmem⟩
      · rintro ⟨hh, hmem⟩
        have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨h, by simpa [R]⟩)
        refine ⟨hh, hh, ?_⟩
        rw [selOrbitPValue_smul_eq G sel V x hh, div_le_iff₀ hRpos]
        exact hmem
    rw [hLHS, hRHS]
    exact card_subset_self_rank_le R (fun k ↦ V (k • x)) (mul_nonneg hα (Nat.cast_nonneg _))
  have hLHS_int : (Fintype.card G : ℝ) * P.real E_event =
      ∫ x, (∑ h : G, ((fun y ↦ h • y) ⁻¹' E_event).indicator (1 : 𝒳 → ℝ) x) ∂P := by
    rw [show (Fintype.card G : ℝ) * P.real E_event =
          ∑ h : G, P.real ((fun y ↦ h • y) ⁻¹' E_event) by simp [hE_orb],
      Finset.sum_congr rfl fun h _ ↦ (integral_indicator_one (hE_meas.preimage
        (measurable_const_smul h))).symm,
      ← integral_finsetSum Finset.univ fun h _ ↦ hint_E h]
  have hRHS_int : (Fintype.card G : ℝ) * (α * P.real S_event) =
      ∫ x, (α * ∑ h : G, ((fun y ↦ h • y) ⁻¹' S_event).indicator (1 : 𝒳 → ℝ) x) ∂P := by
    rw [show (Fintype.card G : ℝ) * (α * P.real S_event) =
          α * ∑ h : G, P.real ((fun y ↦ h • y) ⁻¹' S_event) by simp [hS_orb]; ring,
      Finset.sum_congr rfl fun h _ ↦ (integral_indicator_one (hS_meas.preimage
        (measurable_const_smul h))).symm,
      ← integral_finsetSum Finset.univ fun h _ ↦ hint_S h, ← integral_const_mul]
  have hint_mono := integral_mono (integrable_finsetSum Finset.univ fun h _ ↦ hint_E h)
    ((integrable_finsetSum Finset.univ fun h _ ↦ hint_S h).const_mul α) hpt
  rw [← hLHS_int, ← hRHS_int] at hint_mono
  exact le_of_mul_le_mul_left hint_mono hGpos

/-- **Conditional full-group selective permutation validity**: whenever
`P {x | sel x = true} ≠ 0`, `P[|{x | sel x = true}].real {x | selOrbitPValue G sel V x ≤ α} ≤ α`.
-/
theorem cond_measureReal_selOrbitPValue_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {sel : 𝒳 → Bool} (hsel : Measurable sel)
    {V : 𝒳 → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α)
    (hpos : P {x : 𝒳 | sel x = true} ≠ 0) :
    (P[|{x : 𝒳 | sel x = true}]).real {x : 𝒳 | selOrbitPValue G sel V x ≤ α} ≤ α := by
  have hS_meas : MeasurableSet {x : 𝒳 | sel x = true} := hsel (measurableSet_singleton true)
  have hS_pos : 0 < P.real {x : 𝒳 | sel x = true} :=
    ENNReal.toReal_pos hpos (measure_ne_top P _)
  rw [Measure.real, ProbabilityTheory.cond_apply hS_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Set.inter_comm, ← Measure.real, ← Measure.real, inv_mul_le_iff₀ hS_pos, mul_comm]
  simpa [Set.ofPred_and, Set.inter_comm] using measureReal_selOrbitPValue_le G hP hsel hV hα

/-- **Full-group selective randomized permutation exact uniformity (joint probability form)**:
for `α ∈ [0, 1]`,
`(P.prod (uniformMeasure 0 1)).real {p | sel p.1 = true ∧ selOrbitRandPValue ≤ α}
  = α * P.real {x | sel x = true}`. -/
theorem measureReal_prod_selOrbitRandPValue_eq {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {sel : 𝒳 → Bool} (hsel : Measurable sel)
    {V : 𝒳 → ℝ} (hV : Measurable V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (P.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : 𝒳 × ℝ | sel p.1 = true ∧ selOrbitRandPValue G sel V p.1 p.2 ≤ α} =
      α * P.real {x : 𝒳 | sel x = true} := by
  classical
  let U := TauCeti.Probability.uniformMeasure 0 1
  let S_event : Set 𝒳 := {x | sel x = true}
  let E_event : Set (𝒳 × ℝ) := {p | sel p.1 = true ∧ selOrbitRandPValue G sel V p.1 p.2 ≤ α}
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hS_meas : MeasurableSet S_event := hsel (measurableSet_singleton true)
  have hE_meas : MeasurableSet E_event :=
    (hS_meas.preimage measurable_fst).inter
      (measurableSet_le (measurable_selOrbitRandPValue G hsel hV) measurable_const)
  have hterm : ∀ h : G, (P.prod U).real E_event =
      ∫ x, U.real {u : ℝ | (h • x, u) ∈ E_event} ∂P := fun h ↦ by
    have hm : Measurable (Prod.map (fun x : 𝒳 ↦ h • x) (id : ℝ → ℝ)) :=
      (measurable_const_smul h).prodMap measurable_id
    have hswap : (P.prod U).map (Prod.map (fun x ↦ h • x) id) = P.prod U := by
      rw [← Measure.map_prod_map P U (measurable_const_smul h) measurable_id, hP h,
        Measure.map_id]
    rw [Measure.real, ← hswap, Measure.map_apply hm hE_meas,
      Measure.prod_apply (hE_meas.preimage hm),
      ← integral_toReal (measurable_measure_prodMk_left (hE_meas.preimage hm)).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top U _)]
    rfl
  have hint_E : ∀ h : G, Integrable (fun x ↦ U.real {u : ℝ | (h • x, u) ∈ E_event}) P :=
    fun h ↦ by
      have hm : Measurable fun x ↦ U.real {u : ℝ | (h • x, u) ∈ E_event} :=
        (measurable_measure_prodMk_left
          (hE_meas.preimage ((measurable_const_smul h).prodMap measurable_id))).ennreal_toReal
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hint_S : ∀ h : G, Integrable (((fun y ↦ h • y) ⁻¹' S_event).indicator (1 : 𝒳 → ℝ)) P :=
    fun h ↦ (integrable_const (1 : ℝ)).indicator (hS_meas.preimage (measurable_const_smul h))
  have hS_orb : ∀ h : G, P.real ((fun y ↦ h • y) ⁻¹' S_event) = P.real S_event := fun h ↦ by
    rw [Measure.real, ← Measure.map_apply (measurable_const_smul h) hS_meas, hP h, ← Measure.real]
  have hpt : ∀ x : 𝒳,
      ∑ h : G, U.real {u : ℝ | (h • x, u) ∈ E_event} =
        α * ∑ h : G, ((fun y ↦ h • y) ⁻¹' S_event).indicator (1 : 𝒳 → ℝ) x := fun x ↦ by
    let R := Finset.univ.filter fun k : G ↦ sel (k • x) = true
    have hRHS :
        (∑ h : G, ((fun y ↦ h • y) ⁻¹' S_event).indicator (1 : 𝒳 → ℝ) x) = (R.card : ℝ) := by
      simp [S_event, Set.indicator_apply, R, Finset.sum_boole]
    have hLHS : ∑ h : G, U.real {u : ℝ | (h • x, u) ∈ E_event} =
        ∑ h ∈ R, U.real {u : ℝ | ((R.filter fun k ↦ V (h • x) < V (k • x)).card : ℝ) +
          u * ((R.filter fun k ↦ V (k • x) = V (h • x)).card : ℝ) ≤ α * (R.card : ℝ)} := by
      have hzero : ∀ h : G, ¬ sel (h • x) = true →
          U.real {u : ℝ | (h • x, u) ∈ E_event} = 0 := fun h hnot' ↦ by
        have hempty : {u : ℝ | (h • x, u) ∈ E_event} = ∅ := by
          ext u
          simp [E_event, hnot']
        simp [hempty]
      rw [← Finset.sum_filter_of_ne (p := fun h : G ↦ sel (h • x) = true)
        (fun h _ hne ↦ by by_contra hnot; exact hne (hzero h hnot))]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hh' : sel (h • x) = true := (Finset.mem_filter.1 hh).2
      have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨h, hh⟩)
      congr 1
      ext u
      simp only [E_event, Set.mem_ofPred_eq, hh', true_and]
      rw [selOrbitRandPValue_smul_eq G sel V x u hh', div_le_iff₀ hRpos]
    rw [hLHS, hRHS]
    exact sum_subset_uniformMeasure_rand_eq R (fun k ↦ V (k • x)) hα0 hα1
  have hLHS_int : (Fintype.card G : ℝ) * (P.prod U).real E_event =
      ∫ x, (∑ h : G, U.real {u : ℝ | (h • x, u) ∈ E_event}) ∂P := by
    rw [show (Fintype.card G : ℝ) * (P.prod U).real E_event =
          ∑ h : G, ∫ x, U.real {u : ℝ | (h • x, u) ∈ E_event} ∂P by simp [← hterm],
      ← integral_finsetSum Finset.univ fun h _ ↦ hint_E h]
  have hRHS_int : (Fintype.card G : ℝ) * (α * P.real S_event) =
      ∫ x, (α * ∑ h : G, ((fun y ↦ h • y) ⁻¹' S_event).indicator (1 : 𝒳 → ℝ) x) ∂P := by
    rw [show (Fintype.card G : ℝ) * (α * P.real S_event) =
          α * ∑ h : G, P.real ((fun y ↦ h • y) ⁻¹' S_event) by simp [hS_orb]; ring,
      Finset.sum_congr rfl fun h _ ↦ (integral_indicator_one (hS_meas.preimage
        (measurable_const_smul h))).symm,
      ← integral_finsetSum Finset.univ fun h _ ↦ hint_S h, ← integral_const_mul]
  have hint_eq :
      (∫ x, (∑ h : G, U.real {u : ℝ | (h • x, u) ∈ E_event}) ∂P) =
        ∫ x, (α * ∑ h : G, ((fun y ↦ h • y) ⁻¹' S_event).indicator (1 : 𝒳 → ℝ) x) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [← hLHS_int, ← hRHS_int] at hint_eq
  simpa [E_event, S_event, U] using mul_left_cancel₀ hGpos.ne' hint_eq

/-- **Conditional full-group selective randomized permutation exact calibration**:
whenever `P {x | sel x = true} ≠ 0` and `α ∈ [0, 1]`,
`((P[|{x | sel x = true}]).prod (uniformMeasure 0 1)).real {p | selOrbitRandPValue ≤ α} = α`. -/
theorem cond_measureReal_prod_selOrbitRandPValue_eq {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {sel : 𝒳 → Bool} (hsel : Measurable sel)
    {V : 𝒳 → ℝ} (hV : Measurable V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hpos : P {x : 𝒳 | sel x = true} ≠ 0) :
    ((P[|{x : 𝒳 | sel x = true}]).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : 𝒳 × ℝ | selOrbitRandPValue G sel V p.1 p.2 ≤ α} = α := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let S : Set 𝒳 := {x | sel x = true}
  let E : Set (𝒳 × ℝ) := {p | selOrbitRandPValue G sel V p.1 p.2 ≤ α}
  have hS_meas : MeasurableSet S := hsel (measurableSet_singleton true)
  have hS_pos : 0 < P.real S := ENNReal.toReal_pos hpos (measure_ne_top P _)
  have hprod : (P[|S]).prod U = (P.prod U)[|S ×ˢ Set.univ] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left,
      Measure.prod_prod, measure_univ, mul_one]
    conv_lhs => rw [← Measure.restrict_univ (μ := U)]
    rw [Measure.prod_restrict]
  have hPU_apply : ((P.prod U)[|S ×ˢ Set.univ]).real E =
      (P.prod U).real (E ∩ (S ×ˢ Set.univ)) / P.real S := by
    rw [Measure.real_def, ProbabilityTheory.cond_apply (hS_meas.prod MeasurableSet.univ),
      ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm,
      Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def, ← Measure.real_def,
      div_eq_inv_mul]
  have hset : E ∩ (S ×ˢ Set.univ) =
      {p : 𝒳 × ℝ | sel p.1 = true ∧ selOrbitRandPValue G sel V p.1 p.2 ≤ α} := by
    ext ⟨x, u⟩
    simp [E, S, and_comm]
  rw [hprod, hPU_apply, hset, measureReal_prod_selOrbitRandPValue_eq G hP hsel hV hα0 hα1]
  exact mul_div_cancel_right₀ α hS_pos.ne'

end SelectiveOrbitProofs

end Papers.arxiv_2602_10018
