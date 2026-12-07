module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProductMeasure

/-!
# Sliding-Window Sighting Process and Stopping Time

This module defines the binomial tail bounds (Appendix C.4, Lemma C.7), the i.i.d. Bernoulli
sighting process `sightingMeasure` on `ℕ → Bool`, the sliding window `sightingWindow` of length
`W`, the window sighting count `windowSightings`, the 1-indexed admission stopping time
`admissionTime`, the false-inclusion probability `falseInclusionProb`, the expected admission
delay `expectedDelayENNReal` / `expectedDelayReal` (including finiteness when `1 ≤ k ≤ W` and
`0 < (π : ℝ)`), and the expected admission loss `admissionLossENNReal` / `admissionLossReal`
from Section 4.3 and Appendix C.4 of Zexuan Liu, Yuning Yang, and Tiancheng Zhao,
*Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2610_11007

private lemma measureReal_map_apply'
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply hf hs, ← measureReal_def]

/-! ### Binomial Tail Inequality -/

private lemma setBernoulli_Iio_subset_real
    (n : ℕ) (y : unitInterval) {A : Finset ℕ} (hA : A ⊆ Finset.range n) :
    (ProbabilityTheory.setBernoulli (Set.Iio n) y).real {s : Set ℕ | (A : Set ℕ) ⊆ s} =
      (y : ℝ) ^ A.card := by
  rw [measureReal_def, ProbabilityTheory.setBernoulli_apply',
    show ((fun p : ℕ → Prop ↦ {i | p i}) ⁻¹' {s : Set ℕ | (A : Set ℕ) ⊆ s}) =
      (A : Set ℕ).pi (fun _ ↦ {True}) by ext p; simp [Set.subset_def],
    Measure.infinitePi_pi (fun i ↦ bernoulliMeasure (i ∈ Set.Iio n) False y)
      (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_congr rfl fun a ha ↦ bernoulliMeasure_apply_of_mem_of_notMem y
      MeasurableSet.of_discrete (propext ⟨fun _ ↦ trivial, fun _ ↦ Finset.mem_range.mp (hA ha)⟩)
      (by simp),
    Finset.prod_const, ENNReal.toReal_pow, ENNReal.coe_toReal, unitInterval.coe_toNNReal]

/-- Upper tail bound for a binomial distribution in terms of a binomial coefficient:
`Bin(n, y).real {m | j ≤ m} ≤ (n.choose j : ℝ) * (y : ℝ) ^ j`. -/
theorem binomial_tail_le_choose_mul_pow (n j : ℕ) (y : unitInterval) :
    (ProbabilityTheory.binomial n y).real {m | j ≤ m} ≤ (n.choose j : ℝ) * (y : ℝ) ^ j := by
  rw [ProbabilityTheory.binomial, measureReal_def,
    ProbabilityTheory.map_ncard_setBernoulli_apply (Set.Iio n) y {m | j ≤ m}, ← measureReal_def]
  set F : Finset (Finset ℕ) := (Finset.range n).powersetCard j
  have hcov :
      {t : Set ℕ | t ⊆ Set.Iio n ∧ t.ncard ∈ {m | j ≤ m}} ⊆
        ⋃ A ∈ F, {s : Set ℕ | (A : Set ℕ) ⊆ s} := by
    rintro s ⟨hsub, hj⟩; have hsfin : s.Finite := (Set.finite_Iio n).subset hsub
    set S : Finset ℕ := hsfin.toFinset
    have hScard : S.card = s.ncard := by
      have hcoe : (S : Set ℕ) = s := hsfin.coe_toFinset; rw [← hcoe, Set.ncard_coe_finset]
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (hScard ▸ hj)
    have hSn : S ⊆ Finset.range n :=
      fun x hx ↦ Finset.mem_range.mpr (hsub (hsfin.mem_toFinset.mp hx))
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hAS.trans hSn, hAcard⟩)
      fun x hxA ↦ hsfin.mem_toFinset.mp (hAS hxA)
  have hle1 :=
    measureReal_mono hcov (measure_ne_top (ProbabilityTheory.setBernoulli (Set.Iio n) y) _)
  have hle2 := measureReal_biUnion_finset_le F
    (fun A : Finset ℕ ↦ {s : Set ℕ | (A : Set ℕ) ⊆ s})
    (μ := ProbabilityTheory.setBernoulli (Set.Iio n) y)
  have hsum :
      ∑ A ∈ F,
          (ProbabilityTheory.setBernoulli (Set.Iio n) y).real {s : Set ℕ | (A : Set ℕ) ⊆ s} =
        (n.choose j : ℝ) * (y : ℝ) ^ j := by
    rw [Finset.sum_congr rfl fun A hA ↦ by
      have hmem := Finset.mem_powersetCard.mp hA
      rw [setBernoulli_Iio_subset_real n y hmem.1, hmem.2],
      Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range]
  exact (hle1.trans hle2).trans_eq hsum

/-- Algebraic upper bound on a binomial monomial:
`(n.choose j : ℝ) * (y : ℝ) ^ j ≤ ((n : ℝ) * (y : ℝ)) ^ j / (j.factorial : ℝ)`. -/
theorem binomial_tail_le_pow_div_factorial (n j : ℕ) (y : unitInterval) :
    (n.choose j : ℝ) * (y : ℝ) ^ j ≤ ((n : ℝ) * (y : ℝ)) ^ j / (j.factorial : ℝ) := by
  have hnat_le : n.choose j * j.factorial ≤ n ^ j := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n j
  have hnat : ((n.choose j * j.factorial : ℕ) : ℝ) ≤ ((n ^ j : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat_le
  push_cast at hnat
  have hchoose : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr hnat
  exact (mul_le_mul_of_nonneg_right hchoose (pow_nonneg y.2.1 j)).trans_eq (by ring)

/-- Factorial upper tail bound for a binomial distribution:
`Bin(n, y).real {m | j ≤ m} ≤ ((n : ℝ) * (y : ℝ)) ^ j / (j.factorial : ℝ)`. -/
theorem binomial_tail_le_mul_pow_div_factorial (n j : ℕ) (y : unitInterval) :
    (ProbabilityTheory.binomial n y).real {m | j ≤ m} ≤
      ((n : ℝ) * (y : ℝ)) ^ j / (j.factorial : ℝ) :=
  (binomial_tail_le_choose_mul_pow n j y).trans (binomial_tail_le_pow_div_factorial n j y)

/-! ### Sliding-Window Sighting Process and Stopping Time -/

/-- Product Bernoulli sighting measure on infinite binary session sequences `ℕ → Bool` with
per-session sighting probability `π`. -/
noncomputable def sightingMeasure (π : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false π)

/-- Definitional unfolding lemma for `sightingMeasure`. -/
theorem sightingMeasure_def (π : unitInterval) :
    sightingMeasure π = Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false π) := rfl

instance isProbabilityMeasure_sightingMeasure (π : unitInterval) :
    IsProbabilityMeasure (sightingMeasure π) := by rw [sightingMeasure_def]; infer_instance

/-- Cylinder probability of a finite set of true (`A`) and false (`B`) sighting outcomes under
`sightingMeasure π`. -/
theorem sightingMeasure_real_cylinder
    (π : unitInterval) {A B : Finset ℕ} (hAB : Disjoint A B) :
    (sightingMeasure π).real
        {ω : ℕ → Bool | (∀ i ∈ A, ω i = true) ∧ (∀ j ∈ B, ω j = false)} =
      (π : ℝ) ^ A.card * (1 - (π : ℝ)) ^ B.card := by
  have hset :
      {ω : ℕ → Bool | (∀ i ∈ A, ω i = true) ∧ (∀ j ∈ B, ω j = false)} =
        ((A ∪ B : Finset ℕ) : Set ℕ).pi (fun i ↦ if i ∈ A then {true} else {false}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    refine ⟨?_, fun h ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
    · rintro ⟨hA, hB⟩ i (hi | hi)
      · rw [ite_eq_left hi]; exact hA i hi
      · rw [ite_eq_right (Finset.disjoint_right.mp hAB hi)]; exact hB i hi
    · have hi' := h i (Or.inl hi); rwa [ite_eq_left hi] at hi'
    · have hj' := h j (Or.inr hj); rwa [ite_eq_right (Finset.disjoint_right.mp hAB hj)] at hj'
  rw [measureReal_def, hset, sightingMeasure_def,
    Measure.infinitePi_pi (fun _ ↦ bernoulliMeasure true false π)
      (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_union hAB]
  have hcongrA :
      ∏ i ∈ A, bernoulliMeasure true false π (if i ∈ A then ({true} : Set Bool) else {false}) =
        ∏ _i ∈ A, (unitInterval.toNNReal π : ℝ≥0∞) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [ite_eq_left hi]
      exact bernoulliMeasure_apply_of_mem_of_notMem π MeasurableSet.of_discrete
        (Set.mem_singleton true) (by simp)
  have hcongrB :
      ∏ j ∈ B, bernoulliMeasure true false π (if j ∈ A then ({true} : Set Bool) else {false}) =
        ∏ _j ∈ B, (unitInterval.toNNReal (σ π) : ℝ≥0∞) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [ite_eq_right (Finset.disjoint_right.mp hAB hj)]
      exact bernoulliMeasure_apply_of_notMem_of_mem π MeasurableSet.of_discrete
        (by simp) (Set.mem_singleton false)
  rw [hcongrA, hcongrB, Finset.prod_const, Finset.prod_const, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- Probability that no sighting occurs on a finite set `B` of sessions under
`sightingMeasure π`. -/
theorem sightingMeasure_real_allFalse (π : unitInterval) (B : Finset ℕ) :
    (sightingMeasure π).real {ω : ℕ → Bool | ∀ j ∈ B, ω j = false} =
      (1 - (π : ℝ)) ^ B.card := by
  simpa using sightingMeasure_real_cylinder π (Finset.disjoint_empty_left B)

/-- Prepend a Boolean value `b` at index `0` to an infinite Boolean sequence `ω`. -/
def consBool (b : Bool) (ω : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => ω n

@[simp]
theorem consBool_zero (b : Bool) (ω : ℕ → Bool) : consBool b ω 0 = b := rfl

@[simp]
theorem consBool_succ (b : Bool) (ω : ℕ → Bool) (n : ℕ) : consBool b ω (n + 1) = ω n := rfl

private lemma sightingMeasure_consBool
    (π : unitInterval) {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    sightingMeasure π E =
      (unitInterval.toNNReal π : ℝ≥0∞) * sightingMeasure π {ω | consBool true ω ∈ E} +
        (unitInterval.toNNReal (σ π) : ℝ≥0∞) * sightingMeasure π {ω | consBool false ω ∈ E} := by
  let eOpt : Option ℕ ≃ ℕ :=
    { toFun := fun x ↦ match x with | none => 0 | some m => m + 1
      invFun := fun n ↦ match n with | 0 => none | m + 1 => some m
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  let split : (ℕ → Bool) → Bool × (ℕ → Bool) := fun ω ↦ (ω 0, fun m ↦ ω (m + 1))
  have hsplit_meas : Measurable split :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m + 1))
  have hmap_split :
      (sightingMeasure π).map split = (bernoulliMeasure true false π).prod (sightingMeasure π) := by
    have hcomp : split = (fun x : Option ℕ → Bool ↦ (x none, fun m ↦ x (some m))) ∘
        (fun ω (x : Option ℕ) ↦ ω (eOpt x)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), sightingMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj eOpt.injective,
      TauCeti.MeasureTheory.Measure.infinitePi_map_none_some]
  let unsplit : Bool × (ℕ → Bool) → (ℕ → Bool) := fun p ↦ consBool p.1 p.2
  have hunsplit_meas : Measurable unsplit := measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => exact measurable_fst
    | succ m => exact (measurable_pi_apply m).comp measurable_snd
  have hpre_eq : split ⁻¹' (unsplit ⁻¹' E) = E := by
    ext ω; have hcons : unsplit (split ω) = ω := by ext n; cases n <;> rfl
    simp only [Set.mem_preimage, hcons]
  have hmeas_pre : MeasurableSet (unsplit ⁻¹' E) := hE.preimage hunsplit_meas
  rw [← (by rw [Measure.map_apply hsplit_meas hmeas_pre, hpre_eq] :
      (sightingMeasure π).map split (unsplit ⁻¹' E) = sightingMeasure π E),
    hmap_split, Measure.prod_apply hmeas_pre, bernoulliMeasure_def, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [ENNReal.smul_def, smul_eq_mul, unsplit]; rfl

/-- First-step conditioning formula for `sightingMeasure` via `consBool`. -/
theorem sightingMeasure_real_consBool
    (π : unitInterval) {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    (sightingMeasure π).real E =
      (π : ℝ) * (sightingMeasure π).real {ω | consBool true ω ∈ E} +
        (1 - (π : ℝ)) * (sightingMeasure π).real {ω | consBool false ω ∈ E} := by
  rw [measureReal_def, sightingMeasure_consBool π hE,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    ← measureReal_def, ← measureReal_def]

/-- Probability of a constant prefix of length `m` followed by a shifted event `G` under
`sightingMeasure π`. -/
theorem sightingMeasure_real_prefix_and_shift
    (π : unitInterval) (c : Bool) (m : ℕ) {G : Set (ℕ → Bool)} (hG : MeasurableSet G) :
    (sightingMeasure π).real {ω : ℕ → Bool | (∀ j < m, ω j = c) ∧ (fun t ↦ ω (m + t)) ∈ G} =
      (if c then (π : ℝ) else 1 - (π : ℝ)) ^ m * (sightingMeasure π).real G := by
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    let E : Set (ℕ → Bool) :=
      {ω : ℕ → Bool | (∀ j < m + 1, ω j = c) ∧ (fun t ↦ ω (m + 1 + t)) ∈ G}
    have hE_meas : MeasurableSet E := by
      rw [show E = (⋂ j ∈ Finset.range (m + 1), {ω : ℕ → Bool | ω j = c}) ∩
        ((fun (ω : ℕ → Bool) t ↦ ω (m + 1 + t)) ⁻¹' G) by ext ω; simp [E]]
      exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range (m + 1))) fun j _ ↦
        (measurableSet_singleton c).preimage (measurable_pi_apply j)).inter
        (hG.preimage (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (m + 1 + t)))
    have hstep :
        ∀ b : Bool,
          {ω : ℕ → Bool | consBool b ω ∈ E} =
            if b = c then
              {ω : ℕ → Bool | (∀ j < m, ω j = c) ∧ (fun t ↦ ω (m + t)) ∈ G}
            else ∅ := by
      intro b; by_cases hbc : b = c
      · subst hbc; rw [ite_eq_left rfl]; ext ω; simp only [E, Set.mem_ofPred_eq]
        rw [show (fun t ↦ consBool b ω (m + 1 + t)) = fun t ↦ ω (m + t) by
          ext t; rw [show m + 1 + t = (m + t) + 1 by omega]; rfl]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ ?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ ?_, h2⟩⟩
        · simpa using h1 (j + 1) (Nat.succ_lt_succ hj)
        · cases j with | zero => simp | succ j' => exact h1 j' (Nat.lt_of_succ_lt_succ hj)
      · rw [ite_eq_right hbc]; ext ω
        simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h0 _; exact hbc (h0 0 (Nat.succ_pos m))
    change (sightingMeasure π).real E =
      (if c then (π : ℝ) else 1 - (π : ℝ)) ^ (m + 1) * (sightingMeasure π).real G
    rw [sightingMeasure_real_consBool π hE_meas, hstep true, hstep false]
    cases c <;> simp [ih] <;> ring

/-- The 0-indexed sliding window of up to `W` sessions ending at session index `u` (corresponding
to 1-indexed sessions `t - W + 1, ..., t` intersected with `{1, 2, ...}` for `t = u + 1`). -/
def sightingWindow (W u : ℕ) : Finset ℕ := Finset.Icc (u + 1 - W) u

/-- Definitional unfolding lemma for `sightingWindow`. -/
theorem sightingWindow_def (W u : ℕ) :
    sightingWindow W u = Finset.Icc (u + 1 - W) u := rfl

/-- Membership characterization for `sightingWindow`. -/
@[simp, grind =]
theorem mem_sightingWindow_iff {W u s : ℕ} :
    s ∈ sightingWindow W u ↔ u + 1 - W ≤ s ∧ s ≤ u := by
  rw [sightingWindow_def, Finset.mem_Icc]

/-- The sliding window at any session contains at most `W` sessions. -/
theorem card_sightingWindow_le (W u : ℕ) : (sightingWindow W u).card ≤ W := by
  rw [sightingWindow_def, Nat.card_Icc]; omega

/-- Any sliding window ending before `n` is contained in `Finset.range n`. -/
theorem sightingWindow_subset_range {W u n : ℕ} (hun : u < n) :
    sightingWindow W u ⊆ Finset.range n := fun s hs ↦ by
  rw [mem_sightingWindow_iff] at hs; exact Finset.mem_range.mpr (by omega)

/-- When `1 ≤ W`, session `u` belongs to its own sliding window. -/
theorem self_mem_sightingWindow {W : ℕ} (hW : 1 ≤ W) (u : ℕ) :
    u ∈ sightingWindow W u := by rw [mem_sightingWindow_iff]; omega

/-- Number of candidate sightings falling in the sliding window of length `W` ending at 0-indexed
session `u`. -/
def windowSightings (W : ℕ) (ω : ℕ → Bool) (u : ℕ) : ℕ :=
  ∑ s ∈ sightingWindow W u, if ω s then 1 else 0

/-- Definitional unfolding lemma for `windowSightings`. -/
theorem windowSightings_def (W : ℕ) (ω : ℕ → Bool) (u : ℕ) :
    windowSightings W ω u = ∑ s ∈ sightingWindow W u, if ω s then 1 else 0 := rfl

/-- The window sighting count is bounded above by the cardinality of the window. -/
theorem windowSightings_le_card (W : ℕ) (ω : ℕ → Bool) (u : ℕ) :
    windowSightings W ω u ≤ (sightingWindow W u).card := by
  rw [windowSightings_def]
  calc
    ∑ s ∈ sightingWindow W u, (if ω s then 1 else 0)
      ≤ ∑ _s ∈ sightingWindow W u, 1 := Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega
    _ = (sightingWindow W u).card := by simp

/-- The window sighting count is at most the window size `W`. -/
theorem windowSightings_le_window (W : ℕ) (ω : ℕ → Bool) (u : ℕ) :
    windowSightings W ω u ≤ W :=
  (windowSightings_le_card W ω u).trans (card_sightingWindow_le W u)

/-- For fixed `W` and `u`, `ω ↦ windowSightings W ω u` is measurable. -/
theorem measurable_windowSightings (W u : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦ windowSightings W ω u) := by
  simp_rw [windowSightings_def]
  exact Finset.measurable_sum (sightingWindow W u) fun s _ ↦
    Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply s))
      measurable_const measurable_const

/-- The 1-indexed admission stopping time $\tau_k \in \mathbb{N}^\infty$: the first session
$t = u + 1 \ge 1$ at which at least $k$ sightings fall inside the sliding window of length $W$,
taking value `⊤` if no such session occurs. -/
noncomputable def admissionTime (k W : ℕ) (ω : ℕ → Bool) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ u : ℕ, t = (u + 1 : ℕ∞) ∧ k ≤ windowSightings W ω u}

/-- Definitional unfolding lemma for `admissionTime`. -/
theorem admissionTime_def (k W : ℕ) (ω : ℕ → Bool) :
    admissionTime k W ω =
      sInf {t : ℕ∞ | ∃ u : ℕ, t = (u + 1 : ℕ∞) ∧ k ≤ windowSightings W ω u} := rfl

/-- The admission time is always at least `1`. -/
theorem one_le_admissionTime (k W : ℕ) (ω : ℕ → Bool) :
    (1 : ℕ∞) ≤ admissionTime k W ω := by
  rw [admissionTime_def]; refine le_sInf ?_; rintro t ⟨u, rfl, -⟩; exact_mod_cast Nat.succ_pos u

/-- When `k = 0`, admission occurs immediately at session `1`. -/
@[simp]
theorem admissionTime_zero (W : ℕ) (ω : ℕ → Bool) :
    admissionTime 0 W ω = 1 :=
  le_antisymm (by rw [admissionTime_def]; exact sInf_le ⟨0, rfl, Nat.zero_le _⟩)
    (one_le_admissionTime 0 W ω)

/-- Characterization of `admissionTime k W ω ≤ (T : ℕ∞)` in terms of 0-indexed sessions. -/
theorem admissionTime_le_natCast_iff (k W T : ℕ) (ω : ℕ → Bool) :
    admissionTime k W ω ≤ (T : ℕ∞) ↔ ∃ u : ℕ, u + 1 ≤ T ∧ k ≤ windowSightings W ω u := by
  rw [admissionTime_def]
  set S : Set ℕ∞ := {t : ℕ∞ | ∃ u : ℕ, t = (u + 1 : ℕ∞) ∧ k ≤ windowSightings W ω u}
  refine ⟨fun hs ↦ ?_, fun ⟨u, huT, hku⟩ ↦
    (sInf_le (⟨u, rfl, hku⟩ : (u + 1 : ℕ∞) ∈ S)).trans (by exact_mod_cast huT)⟩
  have hne : S.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty.mp hempty, sInf_empty] at hs
    exact (ENat.natCast_lt_top T).not_ge hs
  obtain ⟨u, hu_eq, hku⟩ := csInf_mem hne
  have hle : ((u + 1 : ℕ) : ℕ∞) ≤ (T : ℕ∞) := by
    rw [show ((u + 1 : ℕ) : ℕ∞) = (u + 1 : ℕ∞) by push_cast; rfl, ← hu_eq]
    exact hs
  exact ⟨u, Nat.cast_le.mp hle, hku⟩

/-- Characterization of `(n : ℕ∞) < admissionTime k W ω` in terms of the first `n` windows. -/
theorem natCast_lt_admissionTime_iff (k W n : ℕ) (ω : ℕ → Bool) :
    (n : ℕ∞) < admissionTime k W ω ↔ ∀ u ∈ Finset.range n, windowSightings W ω u < k := by
  rw [← not_le, admissionTime_le_natCast_iff]; push Not
  simp only [Finset.mem_range, Nat.lt_iff_add_one_le]

/-- When the window length `W` is strictly smaller than `k`, admission never occurs. -/
theorem admissionTime_eq_top_of_window_lt {k W : ℕ} (hWk : W < k) (ω : ℕ → Bool) :
    admissionTime k W ω = ⊤ := by
  rw [admissionTime_def, show {t : ℕ∞ | ∃ u : ℕ, t = (u + 1 : ℕ∞) ∧ k ≤ windowSightings W ω u} =
    ∅ by ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]; intro u _ hku; have hle := windowSightings_le_window W ω u; omega, sInf_empty]

/-- For every horizon `T`, the false-inclusion event `{ω | admissionTime k W ω ≤ (T : ℕ∞)}` is
measurable. -/
theorem measurableSet_admissionTime_le (k W T : ℕ) :
    MeasurableSet {ω : ℕ → Bool | admissionTime k W ω ≤ (T : ℕ∞)} := by
  rw [show {ω : ℕ → Bool | admissionTime k W ω ≤ (T : ℕ∞)} =
    ⋃ u ∈ Finset.range T, {ω : ℕ → Bool | k ≤ windowSightings W ω u} by
    ext ω; simp only [Set.mem_ofPred_eq, admissionTime_le_natCast_iff, Set.mem_iUnion,
      Finset.mem_range, Nat.lt_iff_add_one_le, exists_prop]]
  exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range T)) fun u _ ↦
    measurableSet_le measurable_const (measurable_windowSightings W u)

/-- For every `n : ℕ`, the event `{ω | (n : ℕ∞) < admissionTime k W ω}` is measurable. -/
theorem measurableSet_natCast_lt_admissionTime (k W n : ℕ) :
    MeasurableSet {ω : ℕ → Bool | (n : ℕ∞) < admissionTime k W ω} := by
  rw [show {ω : ℕ → Bool | (n : ℕ∞) < admissionTime k W ω} =
    {ω : ℕ → Bool | admissionTime k W ω ≤ (n : ℕ∞)}ᶜ by ext ω; simp]
  exact (measurableSet_admissionTime_le k W n).compl

/-- The stopping time `admissionTime k W` is measurable. -/
theorem measurable_admissionTime (k W : ℕ) : Measurable (admissionTime k W) := by
  refine measurable_to_countable' fun t ↦ ?_
  induction t using ENat.recTopCoe with
  | top =>
    rw [show admissionTime k W ⁻¹' {⊤} =
      (⋃ T : ℕ, {ω : ℕ → Bool | admissionTime k W ω ≤ (T : ℕ∞)})ᶜ by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      refine ⟨fun htop T hle ↦ (ENat.natCast_lt_top T).not_ge (htop ▸ hle), fun hnot ↦ ?_⟩
      by_contra hne; obtain ⟨T, hT⟩ := ENat.ne_top_iff_exists.mp hne; exact hnot T (by rw [← hT])]
    exact (MeasurableSet.iUnion fun T ↦ measurableSet_admissionTime_le k W T).compl
  | coe n =>
    cases n with
    | zero =>
      rw [show ((0 : ℕ) : ℕ∞) = 0 from rfl, show admissionTime k W ⁻¹' {(0 : ℕ∞)} = ∅ by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro h0; have h1 := one_le_admissionTime k W ω; rw [h0] at h1; exact absurd h1 (by decide)]
      exact MeasurableSet.empty
    | succ m =>
      rw [show admissionTime k W ⁻¹' {((m + 1 : ℕ) : ℕ∞)} =
        {ω : ℕ → Bool | admissionTime k W ω ≤ ((m + 1 : ℕ) : ℕ∞)} \
          {ω : ℕ → Bool | admissionTime k W ω ≤ (m : ℕ∞)} by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨h ▸ le_rfl, fun hle ↦ ?_⟩,
          fun ⟨hle, hnle⟩ ↦ le_antisymm hle (Order.add_one_le_of_lt (lt_of_not_ge hnle))⟩
        exact (by exact_mod_cast Nat.lt_succ_self m : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞)).not_ge
          (h ▸ hle)]
      exact (measurableSet_admissionTime_le k W (m + 1)).diff (measurableSet_admissionTime_le k W m)

/-- False-inclusion probability $P_{\mathrm{FI}}(k) = \Pr_\varepsilon(\tau_k \le T)$ for a
spurious candidate with per-session sighting rate `ε`, threshold `k`, window `W`, and horizon `T`.
-/
noncomputable def falseInclusionProb (ε : unitInterval) (k W T : ℕ) : ℝ :=
  (sightingMeasure ε).real {ω : ℕ → Bool | admissionTime k W ω ≤ (T : ℕ∞)}

/-- Definitional unfolding lemma for `falseInclusionProb`. -/
theorem falseInclusionProb_def (ε : unitInterval) (k W T : ℕ) :
    falseInclusionProb ε k W T =
      (sightingMeasure ε).real {ω : ℕ → Bool | admissionTime k W ω ≤ (T : ℕ∞)} := rfl

/-- The false-inclusion probability is nonnegative. -/
theorem falseInclusionProb_nonneg (ε : unitInterval) (k W T : ℕ) :
    0 ≤ falseInclusionProb ε k W T := measureReal_nonneg

/-- The false-inclusion probability is at most `1`. -/
theorem falseInclusionProb_le_one (ε : unitInterval) (k W T : ℕ) :
    falseInclusionProb ε k W T ≤ 1 :=
  (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

/-- Expected admission delay $\mathbb{E}_\pi[\tau_k]$ in `ℝ≥0∞` for a real candidate with
per-session sighting rate `π`, threshold `k`, and window `W`. -/
noncomputable def expectedDelayENNReal (π : unitInterval) (k W : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (admissionTime k W ω : ℝ≥0∞) ∂(sightingMeasure π)

/-- Definitional unfolding lemma for `expectedDelayENNReal`. -/
theorem expectedDelayENNReal_def (π : unitInterval) (k W : ℕ) :
    expectedDelayENNReal π k W =
      ∫⁻ ω, (admissionTime k W ω : ℝ≥0∞) ∂(sightingMeasure π) := rfl

private lemma lintegral_enat_eq_tsum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {τ : Ω → ℕ∞} (hτ : Measurable τ) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ = ∑' n : ℕ, μ {ω | (n : ℕ∞) < τ ω} := by
  have hpoint :
      ∀ ω, (τ ω : ℝ≥0∞) = ∑' n : ℕ, {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω; induction hval : τ ω using ENat.recTopCoe with
    | top =>
      rw [show (fun n : ℕ ↦ {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
        fun _ ↦ (1 : ℝ≥0∞) by ext n; rw [Set.indicator_of_mem]; simp [hval],
        ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]; rfl
    | coe m =>
      have hfin :
          ∑' n : ℕ, {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
            ∑ n ∈ Finset.range m,
              {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
        refine tsum_eq_sum fun n hn ↦ ?_
        rw [Set.indicator_of_notMem]; simp only [Set.mem_ofPred_eq, hval, not_lt]
        exact Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hn))
      rw [hfin, Finset.sum_congr rfl fun n hn ↦ by
        rw [Set.indicator_of_mem]; simp only [Set.mem_ofPred_eq, hval]
        exact Nat.cast_lt.mpr (Finset.mem_range.mp hn),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; rfl
  simp_rw [lintegral_congr hpoint]
  have hmeas :
      ∀ n : ℕ, AEMeasurable
        (fun ω ↦ {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) μ := fun n ↦
    (measurable_const.indicator
      ((MeasurableSet.of_discrete (s := Set.Ioi (n : ℕ∞))).preimage hτ)).aemeasurable
  rw [lintegral_tsum hmeas]
  exact tsum_congr fun n ↦
    lintegral_indicator_one ((MeasurableSet.of_discrete (s := Set.Ioi (n : ℕ∞))).preimage hτ)

/-- Tail-sum representation of `expectedDelayENNReal`. -/
theorem expectedDelayENNReal_eq_tsum (π : unitInterval) (k W : ℕ) :
    expectedDelayENNReal π k W =
      ∑' n : ℕ, (sightingMeasure π) {ω : ℕ → Bool | (n : ℕ∞) < admissionTime k W ω} := by
  rw [expectedDelayENNReal_def]
  exact lintegral_enat_eq_tsum (sightingMeasure π) (measurable_admissionTime k W)

/-- When `1 ≤ k ≤ W` and `0 < (π : ℝ)`, the expected admission delay is finite. -/
theorem expectedDelayENNReal_ne_top
    (π : unitInterval) (hπ : 0 < (π : ℝ)) {k W : ℕ} (hk : 1 ≤ k) (hkW : k ≤ W) :
    expectedDelayENNReal π k W ≠ ⊤ := by
  have hW : 1 ≤ W := hk.trans hkW
  let r : ℝ := 1 - (π : ℝ) ^ W
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ π.2.1 π.2.2)
  have hr_lt_one : r < 1 := sub_lt_self 1 (pow_pos hπ W)
  let B : ℕ → Set (ℕ → Bool) :=
    fun m ↦ {ω : ℕ → Bool | ∀ b < m, ∃ j < W, ω (b * W + j) = false}
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m ↦ by
    rw [show B m = ⋂ b ∈ Finset.range m, ⋃ j ∈ Finset.range W,
      (fun ω : ℕ → Bool ↦ ω (b * W + j)) ⁻¹' {false} by ext ω; simp [B]]
    exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range m)) fun b _ ↦
      MeasurableSet.biUnion (Finset.countable_toSet (Finset.range W)) fun j _ ↦
        (measurableSet_singleton false).preimage (measurable_pi_apply (b * W + j))
  have hB_prob : ∀ m : ℕ, (sightingMeasure π).real (B m) = r ^ m := by
    intro m; induction m with
    | zero => rw [show B 0 = Set.univ by ext ω; simp [B], probReal_univ, pow_zero]
    | succ m ih =>
      let S_shift : Set (ℕ → Bool) := {ω : ℕ → Bool | (fun t ↦ ω (W + t)) ∈ B m}
      let S_true : Set (ℕ → Bool) :=
        {ω : ℕ → Bool | (∀ j < W, ω j = true) ∧ (fun t ↦ ω (W + t)) ∈ B m}
      have hshift_meas : Measurable (fun (ω : ℕ → Bool) t ↦ ω (W + t)) :=
        measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (W + t)
      have hS_shift_prob : (sightingMeasure π).real S_shift = (sightingMeasure π).real (B m) := by
        change (sightingMeasure π).real ((fun (ω : ℕ → Bool) t ↦ ω (W + t)) ⁻¹' B m) = _
        rw [← measureReal_map_apply' hshift_meas (hB_meas m), sightingMeasure_def,
          Measure.map_infinitePi_infinitePi_of_inj (add_right_injective W)]
      have hunion : S_shift = B (m + 1) ∪ S_true := by
        ext ω; simp only [S_shift, B, S_true, Set.mem_ofPred_eq, Set.mem_union]
        refine ⟨fun h ↦ ?_, fun h b hb ↦ ?_⟩
        · by_cases h0 : ∃ j < W, ω j = false
          · refine Or.inl fun b hb ↦ ?_
            cases b with
            | zero => simpa using h0
            | succ b' =>
              obtain ⟨j, hj, hval⟩ := h b' (Nat.lt_of_succ_lt_succ hb)
              exact ⟨j, hj, by rwa [show (b' + 1) * W + j = W + (b' * W + j) by ring]⟩
          · push Not at h0; exact Or.inr ⟨fun j hj ↦ Bool.eq_true_of_not_eq_false (h0 j hj), h⟩
        · rcases h with h | ⟨-, h⟩
          · obtain ⟨j, hj, hval⟩ := h (b + 1) (Nat.succ_lt_succ hb)
            exact ⟨j, hj, by rwa [show (b + 1) * W + j = W + (b * W + j) by ring] at hval⟩
          · exact h b hb
      have hdisj : Disjoint (B (m + 1)) S_true := by
        rw [Set.disjoint_left]; intro ω h1 h2
        obtain ⟨j, hj, hfalse⟩ := h1 0 (Nat.succ_pos m); simp only [zero_mul, zero_add] at hfalse
        exact absurd (hfalse ▸ h2.1 j hj) Bool.false_ne_true
      have hS_true_meas : MeasurableSet S_true := by
        rw [show S_true = (⋂ j ∈ Finset.range W, (fun ω : ℕ → Bool ↦ ω j) ⁻¹' {true}) ∩
          ((fun (ω : ℕ → Bool) t ↦ ω (W + t)) ⁻¹' B m) by ext ω; simp [S_true]]
        exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range W)) fun j _ ↦
          (measurableSet_singleton true).preimage (measurable_pi_apply j)).inter
          ((hB_meas m).preimage hshift_meas)
      have hS_true_prob :
          (sightingMeasure π).real S_true = (π : ℝ) ^ W * (sightingMeasure π).real (B m) := by
        simpa [S_true] using sightingMeasure_real_prefix_and_shift π true W (hB_meas m)
      have hadd := measureReal_union (μ := sightingMeasure π) hdisj hS_true_meas
      rw [← hunion, hS_shift_prob, hS_true_prob, ih] at hadd; rw [pow_succ']; dsimp [r]; linarith
  have htail_bound :
      ∀ m : ℕ,
        (sightingMeasure π).real {ω : ℕ → Bool | ((m * W : ℕ) : ℕ∞) < admissionTime k W ω} ≤
          r ^ m := by
    intro m
    have hsub : {ω : ℕ → Bool | ((m * W : ℕ) : ℕ∞) < admissionTime k W ω} ⊆ B m := by
      intro ω hω b hb; dsimp only [Set.mem_ofPred_eq] at hω; rw [natCast_lt_admissionTime_iff] at hω
      let u : ℕ := (b + 1) * W - 1
      have hu1 : u + 1 = (b + 1) * W := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hW)
      have hwin_lt := hω u (Finset.mem_range.mpr (by
        have hmul : (b + 1) * W ≤ m * W := Nat.mul_le_mul_right W hb; omega))
      by_contra hno; push Not at hno
      have hmul_eq : (b + 1) * W = b * W + W := by ring
      have hall : ∀ s ∈ sightingWindow W u, ω s = true := fun s hs ↦ by
        rw [mem_sightingWindow_iff] at hs
        have hlt_W : s - b * W < W := by omega
        exact (show b * W + (s - b * W) = s by omega) ▸
          Bool.eq_true_of_not_eq_false (hno (s - b * W) hlt_W)
      have hcard_eq : (sightingWindow W u).card = W := by
        rw [sightingWindow_def, Nat.card_Icc]; omega
      have hcount : windowSightings W ω u = W := by
        rw [windowSightings_def, Finset.sum_congr rfl fun s hs ↦ ite_eq_left (hall s hs),
          Finset.sum_const, smul_eq_mul, mul_one, hcard_eq]
      omega
    exact (measureReal_mono hsub (measure_ne_top (sightingMeasure π) _)).trans_eq (hB_prob m)
  let f : ℕ → ℝ :=
    fun n ↦ (sightingMeasure π).real {ω : ℕ → Bool | (n : ℕ∞) < admissionTime k W ω}
  let g : ℕ → ℝ := fun n ↦ r ^ (n / W)
  have hf_le_g : ∀ n : ℕ, f n ≤ g n := fun n ↦
    (measureReal_mono (fun _ hω ↦ lt_of_le_of_lt (Nat.cast_le.mpr (Nat.div_mul_le_self n W))
      (by simpa only [Set.mem_ofPred_eq] using hω))
      (measure_ne_top (sightingMeasure π) _)).trans (htail_bound (n / W))
  have hg_sum : Summable g := by
    have hsum_mul :
        ∀ N : ℕ, ∑ n ∈ Finset.range (N * W), g n = (W : ℝ) * ∑ q ∈ Finset.range N, r ^ q := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih]
        have hrem : ∑ rem ∈ Finset.range W, g (N * W + rem) = (W : ℝ) * r ^ N := by
          have hcongr :
              ∑ rem ∈ Finset.range W, g (N * W + rem) = ∑ _rem ∈ Finset.range W, r ^ N :=
            Finset.sum_congr rfl fun rem hrem ↦ by
              dsimp [g]; rw [mul_comm N W, Nat.mul_add_div hW,
                Nat.div_eq_of_lt (Finset.mem_range.mp hrem), add_zero]
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hrem, Finset.sum_range_succ, mul_add]
    refine summable_of_sum_range_le (c := (W : ℝ) / (1 - r)) (fun n ↦ pow_nonneg hr_nonneg _)
      fun N ↦ ?_
    have hmono_sum : ∑ n ∈ Finset.range N, g n ≤ ∑ n ∈ Finset.range (N * W), g n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_mul_of_pos_right N hW))
        fun _ _ _ ↦ pow_nonneg hr_nonneg _
    have hgeom : ∑ q ∈ Finset.range N, r ^ q ≤ 1 / (1 - r) := by
      rw [one_div]; exact sum_le_hasSum (Finset.range N) (fun _ _ ↦ pow_nonneg hr_nonneg _)
        (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one)
    calc
      ∑ n ∈ Finset.range N, g n ≤ ∑ n ∈ Finset.range (N * W), g n := hmono_sum
      _ = (W : ℝ) * ∑ q ∈ Finset.range N, r ^ q := hsum_mul N
      _ ≤ (W : ℝ) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg W)
      _ = (W : ℝ) / (1 - r) := by ring
  have hf_sum : Summable f := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hf_le_g hg_sum
  have htsum_eq : expectedDelayENNReal π k W = ENNReal.ofReal (∑' n : ℕ, f n) := by
    rw [expectedDelayENNReal_eq_tsum,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hf_sum]
    exact tsum_congr fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [htsum_eq]; exact ENNReal.ofReal_ne_top

/-- Expected admission delay $\mathbb{E}_\pi[\tau_k]$ in `ℝ` for a real candidate with
per-session sighting rate `π`, threshold `k`, and window `W`. -/
noncomputable def expectedDelayReal (π : unitInterval) (k W : ℕ) : ℝ :=
  (expectedDelayENNReal π k W).toReal

/-- Definitional unfolding lemma for `expectedDelayReal`. -/
theorem expectedDelayReal_def (π : unitInterval) (k W : ℕ) :
    expectedDelayReal π k W = (expectedDelayENNReal π k W).toReal := rfl

/-- The real expected admission delay is nonnegative. -/
theorem expectedDelayReal_nonneg (π : unitInterval) (k W : ℕ) :
    0 ≤ expectedDelayReal π k W := ENNReal.toReal_nonneg

/-- When `expectedDelayENNReal π k W` is finite, `ENNReal.ofReal (expectedDelayReal π k W)` equals
`expectedDelayENNReal π k W`. -/
theorem ofReal_expectedDelayReal
    {π : unitInterval} {k W : ℕ} (hfin : expectedDelayENNReal π k W ≠ ⊤) :
    ENNReal.ofReal (expectedDelayReal π k W) = expectedDelayENNReal π k W :=
  ENNReal.ofReal_toReal hfin

/-- Expected admission loss $\mathcal{L}(k) = \Lambda_F P_{\mathrm{FI}}(k) +
c_D \mathbb{E}_\pi[\tau_k]$ in `ℝ≥0∞`. -/
noncomputable def admissionLossENNReal
    (π ε : unitInterval) (W T : ℕ) (Λ_F c_D : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Λ_F * falseInclusionProb ε k W T) +
    ENNReal.ofReal c_D * expectedDelayENNReal π k W

/-- Definitional unfolding lemma for `admissionLossENNReal`. -/
theorem admissionLossENNReal_def
    (π ε : unitInterval) (W T : ℕ) (Λ_F c_D : ℝ) (k : ℕ) :
    admissionLossENNReal π ε W T Λ_F c_D k =
      ENNReal.ofReal (Λ_F * falseInclusionProb ε k W T) +
        ENNReal.ofReal c_D * expectedDelayENNReal π k W := rfl

/-- Expected admission loss $\mathcal{L}(k) = \Lambda_F P_{\mathrm{FI}}(k) +
c_D \mathbb{E}_\pi[\tau_k]$ in `ℝ`. -/
noncomputable def admissionLossReal
    (π ε : unitInterval) (W T : ℕ) (Λ_F c_D : ℝ) (k : ℕ) : ℝ :=
  Λ_F * falseInclusionProb ε k W T + c_D * expectedDelayReal π k W

/-- Definitional unfolding lemma for `admissionLossReal`. -/
theorem admissionLossReal_def
    (π ε : unitInterval) (W T : ℕ) (Λ_F c_D : ℝ) (k : ℕ) :
    admissionLossReal π ε W T Λ_F c_D k =
      Λ_F * falseInclusionProb ε k W T + c_D * expectedDelayReal π k W := rfl

/-- When the costs are nonnegative and the expected delay is finite, `admissionLossENNReal`
coincides with `ENNReal.ofReal` of `admissionLossReal`. -/
theorem admissionLossENNReal_eq_ofReal
    {π ε : unitInterval} {W T k : ℕ} {Λ_F c_D : ℝ}
    (hΛF : 0 ≤ Λ_F) (hcD : 0 ≤ c_D) (hfin : expectedDelayENNReal π k W ≠ ⊤) :
    admissionLossENNReal π ε W T Λ_F c_D k =
      ENNReal.ofReal (admissionLossReal π ε W T Λ_F c_D k) := by
  rw [admissionLossENNReal_def, admissionLossReal_def,
    ENNReal.ofReal_add (mul_nonneg hΛF (falseInclusionProb_nonneg ε k W T))
      (mul_nonneg hcD (expectedDelayReal_nonneg π k W)),
    ENNReal.ofReal_mul hcD, ofReal_expectedDelayReal hfin]

end Papers.arxiv_2610_11007
