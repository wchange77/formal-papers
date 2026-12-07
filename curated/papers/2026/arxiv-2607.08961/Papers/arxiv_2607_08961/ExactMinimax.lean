module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berkay Anahtarci, "NL-PAC: Specification
   Ambiguity and Certified Minimax Risk Floors in LLM-Mediated Supervision", arXiv:2607.08961
   (v1), https://arxiv.org/abs/2607.08961v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2607_08961.MultiplicityDefs

import Mathlib.MeasureTheory.Order.Lattice

/-!
# Exact Blind Minimax Values, Placement Bounds, and Coherent-Reading Bridge for NL-PAC

This module formalizes the exact blind-channel minimax theory, multiplicity-to-overlap placement
relations, and coherent-reading bridge for NL-PAC:
1. **Finite cyclic selector family and exact core minimax**: `cyclicPeriod`, `cyclicSelector`,
   `blindMinimaxValue_admissibleCore_eq`, and `deployed_exact_minimax`.
2. **Placement of $V^\star_\tau$ and neighborhood bracket**: `exactBlindValue_bounds`,
   `overlapMass_sub_exactBlindValue`, `exactBlindValue_eq_half_overlapMass_iff`, and
   `minimaxSampleRisk_admissibilityClass_bracket`.
3. **Coherent-reading subclass and bridge**: `inducedReadingLabeling`, `coherentReadingSubclass`,
   `promptCoherentReadingSubclass`, `IsSimplexOn`, `readingMixtureLaw`, `IsEtaUniformlyCovering`,
   `sInf_mixture_classifierKernelRisk_eq`, `coherent_bridge_upper`, and `coherent_bridge`.

## Main declarations

- `Papers.arxiv_2607_08961.cyclicPeriod`, `Papers.arxiv_2607_08961.cyclicSelector`,
  `Papers.arxiv_2607_08961.cyclicSelector_mem_admissibleCore`,
  `Papers.arxiv_2607_08961.cyclicSelector_uniform_average`,
  `Papers.arxiv_2607_08961.blindMinimaxValue_admissibleCore_eq`,
  `Papers.arxiv_2607_08961.deployed_exact_minimax`: least-favorable cyclic selector family and
  exact minimax value $V^\star_\tau$ on $\mathsf{Sel}_\tau$.
- `Papers.arxiv_2607_08961.exactBlindValue_bounds`,
  `Papers.arxiv_2607_08961.overlapMass_sub_exactBlindValue`,
  `Papers.arxiv_2607_08961.exactBlindValue_eq_half_overlapMass_iff`,
  `Papers.arxiv_2607_08961.minimaxSampleRisk_admissibilityClass_bracket`: sandwich bounds, gap
  identity, binary-overlap equality characterization, and $\zeta$-neighborhood minimax bracket.
- `Papers.arxiv_2607_08961.inducedReadingLabeling`,
  `Papers.arxiv_2607_08961.coherentReadingSubclass`,
  `Papers.arxiv_2607_08961.classDiameter_coherentReadingSubclass_le`,
  `Papers.arxiv_2607_08961.IsEtaUniformlyCovering`,
  `Papers.arxiv_2607_08961.sInf_mixture_classifierKernelRisk_eq`,
  `Papers.arxiv_2607_08961.coherent_bridge_upper`,
  `Papers.arxiv_2607_08961.coherent_bridge`: coherent-reading subclass, plurality Bayes risk,
  and two-sided $(\eta, \zeta)$ bridge to $V^\star_\tau$.

## Source correspondence

Corresponds to Section 3.2, Section 3.3, Section 4.4, and
Appendix B.2 of `arXiv:2607.08961v1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_08961

variable {ι α X Y Tok S_NL Clause : Type*}

private lemma probReal_le_one_exact [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {s : Set α} : μ.real s ≤ 1 := (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma measureReal_ne_singleton [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (y : Y) :
    μ.real {y' : Y | y' ≠ y} = 1 - μ.real {y} := by
  have hadd := measureReal_add_measureReal_compl (MeasurableSet.singleton y) (μ := μ)
  have hc : ({y} : Set Y)ᶜ = {y' : Y | y' ≠ y} := rfl; rw [probReal_univ, hc] at hadd; linarith

private lemma sum_measureReal_singleton [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] : ∑ y : Y, μ.real {y} = 1 := by
  classical
  have hdisj : ((Finset.univ : Finset Y) : Set Y).PairwiseDisjoint (fun y : Y ↦ ({y} : Set Y)) :=
    fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab
  have hunion : (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) = Set.univ := by ext z; simp
  have hsum := measureReal_biUnion_finset hdisj (fun y _ ↦ MeasurableSet.singleton y) (μ := μ)
  rw [hunion, probReal_univ] at hsum; exact hsum.symm

private lemma integrable_kernel_err_exact [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y] (P : Measure X) [IsProbabilityMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] {f : X → Y} (hf : Measurable f) :
    Integrable (fun x : X ↦ (κ x).real {y : Y | y ≠ f x}) P := by
  cases nonempty_fintype Y; classical
  have heq : (fun x : X ↦ (κ x).real {y : Y | y ≠ f x}) =
      fun x ↦ ∑ y : Y, {x' : X | f x' = y}.indicator (fun x' ↦ (κ x').real ({y}ᶜ)) x := by
    ext x; rw [Finset.sum_eq_single (f x)]
    · rw [Set.indicator_of_mem (rfl : x ∈ {x' : X | f x' = f x})]; rfl
    · exact fun y _ hy ↦ Set.indicator_of_notMem (fun (h : f x = y) ↦ hy h.symm) _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hm : Measurable (fun x : X ↦ (κ x).real {y : Y | y ≠ f x}) := heq ▸
    Finset.measurable_sum Finset.univ fun y _ ↦
      ((κ.measurable_coe (MeasurableSet.singleton y).compl).ennreal_toReal).indicator
        (hf (MeasurableSet.singleton y))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with x; rw [Real.norm_of_nonneg measureReal_nonneg]; exact probReal_le_one_exact

private lemma pointwise_weighted_err [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (s : Finset ι) {w : ι → ℝ} (hw1 : ∑ i ∈ s, w i = 1) (fam : ι → X → Y)
    (μ : Measure Y) [IsProbabilityMeasure μ] (x : X) :
    ∑ i ∈ s, w i * μ.real {y : Y | y ≠ fam i x} = 1 - ∑ y : Y, μ.real {y} *
      ∑ i ∈ s, @ite ℝ (fam i x = y) (Classical.propDecidable _) (w i) 0 := by
  classical
  simp_rw [measureReal_ne_singleton μ, mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hw1]; congr 1
  have hsplit : ∀ i ∈ s, w i * μ.real {fam i x} =
      ∑ y : Y, if fam i x = y then w i * μ.real {y} else 0 := fun i _ ↦ by
    rw [Finset.sum_eq_single (fam i x)]
    · simp
    · exact fun y _ hy ↦ ite_eq_right fun h ↦ hy h.symm
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hiy : fam i x = y <;> simp [hiy, mul_comm]

private lemma weighted_classifierKernelRisk_eq [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] (P : Measure X) [IsProbabilityMeasure P]
    (s : Finset ι) {w : ι → ℝ} (hw1 : ∑ i ∈ s, w i = 1)
    {fam : ι → X → Y} (hfam : ∀ i ∈ s, Measurable (fam i)) (κ : Kernel X Y) [IsMarkovKernel κ] :
    ∑ i ∈ s, w i * classifierKernelRisk P κ (fam i) =
      ∫ x, (1 - ∑ y : Y, (κ x).real {y} *
        ∑ i ∈ s, @ite ℝ (fam i x = y) (Classical.propDecidable _) (w i) 0) ∂P := by
  simp_rw [classifierKernelRisk_def, ← integral_const_mul]
  rw [← integral_finsetSum s fun i hi ↦
    (integrable_kernel_err_exact P κ (hfam i hi)).const_mul (w i)]
  exact integral_congr_ae (ae_of_all P fun x ↦ pointwise_weighted_err s hw1 fam (κ x) x)

private lemma weighted_classifierKernelRisk_ge [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y] (P : Measure X) [IsProbabilityMeasure P]
    (s : Finset ι) {w : ι → ℝ} (hw1 : ∑ i ∈ s, w i = 1)
    {fam : ι → X → Y} (hfam : ∀ i ∈ s, Measurable (fam i)) {bound : X → ℝ}
    (hb_int : Integrable bound P)
    (hmatch : ∀ x y, (∑ i ∈ s, @ite ℝ (fam i x = y) (Classical.propDecidable _) (w i) 0) ≤ bound x)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    ∫ x, (1 - bound x) ∂P ≤ ∑ i ∈ s, w i * classifierKernelRisk P κ (fam i) := by
  cases nonempty_fintype Y; rw [weighted_classifierKernelRisk_eq P s hw1 hfam κ]
  have hint := integrable_finsetSum s fun i hi ↦
    (integrable_kernel_err_exact P κ (hfam i hi)).const_mul (w i)
  refine integral_mono ((integrable_const (1 : ℝ)).sub hb_int)
    (hint.congr (ae_of_all P fun x ↦ pointwise_weighted_err s hw1 fam (κ x) x)) fun x ↦ ?_
  have hle : ∑ y : Y, (κ x).real {y} *
      (∑ i ∈ s, @ite ℝ (fam i x = y) (Classical.propDecidable _) (w i) 0) ≤
      (∑ y : Y, (κ x).real {y}) * bound x := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hmatch x y) measureReal_nonneg
  rw [sum_measureReal_singleton (κ x), one_mul] at hle; linarith

private lemma integrable_one_sub_inv_multiplicity [MeasurableSpace X] [Fintype Y]
    (P : Measure X) [IsProbabilityMeasure P] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    (τ : ℝ) : Integrable (fun x : X ↦ 1 - 1 / (admissibleMultiplicity π τ x : ℝ)) P := by
  have hm : Measurable (fun x : X ↦ 1 - 1 / (admissibleMultiplicity π τ x : ℝ)) := by
    simpa only [one_sub_inv_admissibleMultiplicity_eq] using
      measurable_multiplicityScore_admissibleSet hπ τ
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with x
  have h1 : (1 : ℝ) ≤ (admissibleMultiplicity π τ x : ℝ) := by
    exact_mod_cast one_le_admissibleMultiplicity π τ x
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h1 (by positivity)))]
  exact sub_le_self 1 (by positivity)

private lemma integrable_inv_multiplicity [MeasurableSpace X] [Fintype Y]
    (P : Measure X) [IsProbabilityMeasure P] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    (τ : ℝ) : Integrable (fun x : X ↦ 1 / (admissibleMultiplicity π τ x : ℝ)) P :=
  ((integrable_const (1 : ℝ)).sub (integrable_one_sub_inv_multiplicity P hπ τ)).congr
    (ae_of_all P fun _ ↦ by simp [Pi.sub_apply])

private lemma measureReal_notMem_lt_of_mem_admissibilityClass [MeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (P : Measure X) [IsProbabilityMeasure P] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ ζ : ℝ} {f : X → Y} (hf : f ∈ admissibilityClass P π τ ζ) :
    P.real {x : X | f x ∉ admissibleSet π τ x} < ζ := by
  obtain ⟨hfm, hcov⟩ := mem_admissibilityClass_iff.mp hf
  have hadd := measureReal_add_measureReal_compl
    (measurableSet_mem_admissibleSet_comp hπ τ hfm) (μ := P)
  have hc : {x : X | f x ∈ admissibleSet π τ x}ᶜ = {x : X | f x ∉ admissibleSet π τ x} := rfl
  rw [probReal_univ, hc] at hadd; linarith

private lemma card_filter_mod_eq {k L q r : ℕ} (hk : 0 < k) (hL : L = k * q) (hr : r < k) :
    ((Finset.univ : Finset (Fin L)).filter (fun i : Fin L ↦ (i : ℕ) % k = r)).card = q := by
  have hbij : ((Finset.univ : Finset (Fin q)).card) =
      ((Finset.univ : Finset (Fin L)).filter (fun i : Fin L ↦ (i : ℕ) % k = r)).card := by
    refine Finset.card_bij (fun (j : Fin q) _ ↦ (⟨r + k * (j : ℕ), by
      calc r + k * (j : ℕ) < k + k * (j : ℕ) := Nat.add_lt_add_right hr _
        _ = k * ((j : ℕ) + 1) := by ring
        _ ≤ k * q := Nat.mul_le_mul_left k j.isLt
        _ = L := hL.symm⟩ : Fin L))
      (fun j _ ↦ by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])
      (fun j₁ _ j₂ _ heq ↦ Fin.ext
        (Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel (congr_arg Fin.val heq)))) fun i hi ↦ ?_
    have hmod : (i : ℕ) % k = r := (Finset.mem_filter.mp hi).2
    have hlt : k * ((i : ℕ) / k) < k * q := lt_of_le_of_lt (Nat.mul_div_le (i : ℕ) k) (hL ▸ i.isLt)
    refine ⟨⟨(i : ℕ) / k, (Nat.mul_lt_mul_left hk).mp hlt⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp only; rw [← hmod, Nat.mod_add_div]
  simpa using hbij.symm

/-! ### Finite cyclic selector family and exact blind-channel minimax -/

section CyclicSelectorsAndExactMinimax

/-- Least common multiple period $L := \mathrm{lcm}(1, \dots, |\mathcal{Y}|)$. -/
def cyclicPeriod (Y : Type*) [Fintype Y] : ℕ := (Finset.Icc 1 (Fintype.card Y)).lcm id

lemma cyclicPeriod_def (Y : Type*) [Fintype Y] :
    cyclicPeriod Y = (Finset.Icc 1 (Fintype.card Y)).lcm id := by unfold cyclicPeriod; rfl

/-- The cyclic period $L = \mathrm{lcm}(1, \dots, |\mathcal{Y}|)$ is strictly positive. -/
theorem cyclicPeriod_pos (Y : Type*) [Fintype Y] : 0 < cyclicPeriod Y := by
  rw [cyclicPeriod_def, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  exact fun _ hk ↦ Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1

/-- Every integer $1 \le k \le |\mathcal{Y}|$ divides `cyclicPeriod Y`. -/
theorem dvd_cyclicPeriod [Fintype Y] {k : ℕ} (hk1 : 1 ≤ k) (hkC : k ≤ Fintype.card Y) :
    k ∣ cyclicPeriod Y := by
  rw [cyclicPeriod_def]; exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkC⟩)

/-- Cyclic admissible selector $f^{(i)}(x)$ picking index $(i : \mathbb{N}) \bmod k(x)$ in
$\bar A_\tau(x)$ sorted by $\le$. -/
noncomputable def cyclicSelector [LinearOrder Y] [Fintype Y]
    (y₀ : Y) (π : Y → X → ℝ) (τ : ℝ) (i : Fin (cyclicPeriod Y)) (x : X) : Y :=
  (((repairedAdmissibleSet y₀ π τ x).sort (· ≤ ·))[(i : ℕ) % admissibleMultiplicity π τ x]?).getD y₀

lemma cyclicSelector_def [LinearOrder Y] [Fintype Y]
    (y₀ : Y) (π : Y → X → ℝ) (τ : ℝ) (i : Fin (cyclicPeriod Y)) (x : X) :
    cyclicSelector y₀ π τ i x = (((repairedAdmissibleSet y₀ π τ x).sort
      (· ≤ ·))[(i : ℕ) % admissibleMultiplicity π τ x]?).getD y₀ := by unfold cyclicSelector; rfl

private lemma cyclicSelector_mem_repaired [LinearOrder Y] [Fintype Y]
    (y₀ : Y) (π : Y → X → ℝ) (τ : ℝ) (i : Fin (cyclicPeriod Y)) (x : X) :
    cyclicSelector y₀ π τ i x ∈ repairedAdmissibleSet y₀ π τ x := by
  let S := (repairedAdmissibleSet y₀ π τ x).sort (· ≤ ·)
  have hlen : S.length = admissibleMultiplicity π τ x := by
    simp [S, Finset.length_sort, card_repairedAdmissibleSet]
  have hlt : (i : ℕ) % admissibleMultiplicity π τ x < S.length := by
    rw [hlen]; exact Nat.mod_lt (i : ℕ)
      (lt_of_lt_of_le Nat.zero_lt_one (one_le_admissibleMultiplicity π τ x))
  rw [cyclicSelector_def]
  change (S[(i : ℕ) % admissibleMultiplicity π τ x]?).getD y₀ ∈ repairedAdmissibleSet y₀ π τ x
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)

/-- Every member of the finite cyclic selector family belongs to $\mathsf{Sel}_\tau$. -/
theorem cyclicSelector_mem_admissibleCore [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] (P : Measure X) (y₀ : Y) {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) (i : Fin (cyclicPeriod Y)) :
    cyclicSelector y₀ π τ i ∈ admissibleCore P π τ := by
  refine ⟨fun s _ ↦ ?_, ?_⟩
  · let sel : Finset Y → Y := fun A ↦
      (((if A.Nonempty then A else {y₀}).sort (· ≤ ·))[(i : ℕ) % max A.card 1]?).getD y₀
    have hpre : cyclicSelector y₀ π τ i ⁻¹' s = {x : X | sel (admissibleSet π τ x) ∈ s} := by
      ext x; simp [cyclicSelector_def, repairedAdmissibleSet_def, admissibleMultiplicity_def, sel]
    exact hpre ▸ measurableSet_admissibleSet_prop hπ τ fun A ↦ sel A ∈ s
  · filter_upwards [isAdmissibleNonemptyAE_iff.mp hne] with x hx
    have hrep : repairedAdmissibleSet y₀ π τ x = admissibleSet π τ x := by
      rw [repairedAdmissibleSet_def, ite_eq_left hx]
    exact hrep ▸ cyclicSelector_mem_repaired y₀ π τ i x

/-- Uniformly averaging `cyclicSelector y₀ π τ i x` over `i : Fin (cyclicPeriod Y)` places exact
mass $1/k(x)$ on each label $y \in \bar A_\tau(x)$ and $0$ outside $\bar A_\tau(x)$. -/
theorem cyclicSelector_uniform_average [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (y₀ : Y) (π : Y → X → ℝ) (τ : ℝ) (x : X) (y : Y) :
    (1 / (cyclicPeriod Y : ℝ)) *
        ∑ i : Fin (cyclicPeriod Y), (if cyclicSelector y₀ π τ i x = y then (1 : ℝ) else 0) =
      if y ∈ repairedAdmissibleSet y₀ π τ x then
        1 / (admissibleMultiplicity π τ x : ℝ) else 0 := by
  let B := repairedAdmissibleSet y₀ π τ x; let S := B.sort (· ≤ ·)
  let k := admissibleMultiplicity π τ x; let L := cyclicPeriod Y
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (one_le_admissibleMultiplicity π τ x)
  have hlen : S.length = k := by simp [S, B, k, Finset.length_sort, card_repairedAdmissibleSet]
  obtain ⟨q, hLq⟩ := dvd_cyclicPeriod (one_le_admissibleMultiplicity π τ x)
    (admissibleMultiplicity_le_card π τ x)
  have hL_pos : 0 < L := cyclicPeriod_pos Y
  have hq_pos : 0 < q := by
    by_contra hq0; have hq_eq : q = 0 := by omega
    have : L = 0 := by simpa [L, k, hq_eq] using hLq
    omega
  by_cases hy : y ∈ B
  · rw [ite_eq_left hy]
    obtain ⟨r, hr_len, hry⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hy)
    have hiff : ∀ i : Fin L, cyclicSelector y₀ π τ i x = y ↔ (i : ℕ) % k = r := fun i ↦ by
      have hmod_lt : (i : ℕ) % k < S.length := by rw [hlen]; exact Nat.mod_lt (i : ℕ) hk_pos
      rw [cyclicSelector_def]; change (S[(i : ℕ) % k]?).getD y₀ = y ↔ (i : ℕ) % k = r
      rw [List.getElem?_eq_getElem hmod_lt, Option.getD_some, ← hry]
      exact (B.sort_nodup (· ≤ ·)).getElem_inj_iff
    simp_rw [hiff]; rw [Finset.sum_boole, card_filter_mod_eq hk_pos hLq (hlen ▸ hr_len)]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hL_cast : (L : ℝ) = (k : ℝ) * (q : ℝ) := by exact_mod_cast hLq
    change (1 / (L : ℝ)) * (q : ℝ) = 1 / (k : ℝ); rw [hL_cast]; field_simp [hk_ne, hq_ne]
  · rw [ite_eq_right hy]
    have hzero : ∀ i : Fin L, (if cyclicSelector y₀ π τ i x = y then (1 : ℝ) else 0) = 0 :=
      fun i ↦ ite_eq_right fun (heq : cyclicSelector y₀ π τ i x = y) ↦
        hy (heq ▸ cyclicSelector_mem_repaired y₀ π τ i x)
    simp [L, hzero]

/-- Worst-case risk of `uniformAdmissibleKernel` over $\mathsf{Sel}_\tau$ equals $V^\star_\tau$. -/
theorem sSup_classifierKernelRisk_uniformAdmissibleKernel_eq [MeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y] (P : Measure X) (y₀ : Y)
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) {τ : ℝ}
    (hne : IsAdmissibleNonemptyAE P π τ) :
    sSup ((fun f : X → Y ↦ classifierKernelRisk P (uniformAdmissibleKernel y₀ hπ τ) f) ''
      admissibleCore P π τ) = exactBlindValue P π τ := by
  have : Nonempty Y := ⟨y₀⟩
  let linY : LinearOrder Y := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective
  have hf₀ := cyclicSelector_mem_admissibleCore P y₀ hπ hne ⟨0, cyclicPeriod_pos Y⟩
  have himg : ((fun f : X → Y ↦ classifierKernelRisk P (uniformAdmissibleKernel y₀ hπ τ) f) ''
      admissibleCore P π τ) = {exactBlindValue P π τ} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨f, hf, hr⟩ ↦ hr ▸ classifierKernelRisk_uniformAdmissibleKernel_eq P y₀ hπ τ hf,
      fun hr ↦ hr ▸ ⟨_, hf₀, classifierKernelRisk_uniformAdmissibleKernel_eq P y₀ hπ τ hf₀⟩⟩
  rw [himg, csSup_singleton]

/-- **Exact blind minimax over the admissible core**: under `IsAdmissibilityMeasurable π` and
`IsAdmissibleNonemptyAE P π τ`, $V_{\mathrm{blind}}(\mathsf{Sel}_\tau) = V^\star_\tau$. -/
theorem blindMinimaxValue_admissibleCore_eq [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) {τ : ℝ}
    (hne : IsAdmissibleNonemptyAE P π τ) :
    blindMinimaxValue P (admissibleCore P π τ) = exactBlindValue P π τ := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let linY : LinearOrder Y := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective
  refine le_antisymm ((blindMinimaxValue_le_of_classifier P (admissibleCore P π τ)
    (uniformAdmissibleKernel y₀ hπ τ)).trans_eq
    (sSup_classifierKernelRisk_uniformAdmissibleKernel_eq P y₀ hπ hne)) ?_
  refine le_blindMinimaxValue P (admissibleCore P π τ) fun κ hκ ↦ ?_
  let L := cyclicPeriod Y; have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (cyclicPeriod_pos Y)
  have hbdd := bddAbove_classifierKernelRisk_image P κ
    fun _ (hf : _ ∈ admissibleCore P π τ) ↦ (mem_admissibleCore_iff.mp hf).1
  have hsum1 : ∑ _i ∈ (Finset.univ : Finset (Fin L)), (1 / (L : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hL_pos.ne']
  have hlow := weighted_classifierKernelRisk_ge P Finset.univ hsum1
    (fun i _ ↦ (cyclicSelector_mem_admissibleCore P y₀ hπ hne i).1)
    (integrable_inv_multiplicity P hπ τ) (fun x y ↦ ?_) κ
  · rw [← exactBlindValue_def] at hlow
    have hle : ∑ i ∈ (Finset.univ : Finset (Fin L)),
        (1 / (L : ℝ)) * classifierKernelRisk P κ (cyclicSelector y₀ π τ i) ≤
        (∑ _i ∈ (Finset.univ : Finset (Fin L)), (1 / (L : ℝ))) *
          sSup ((fun f : X → Y ↦ classifierKernelRisk P κ f) '' admissibleCore P π τ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (le_csSup hbdd ⟨_, cyclicSelector_mem_admissibleCore P y₀ hπ hne i, rfl⟩) (by positivity)
    rw [hsum1, one_mul] at hle; exact hlow.trans hle
  · have hconv : (∑ i ∈ (Finset.univ : Finset (Fin L)),
        @ite ℝ (cyclicSelector y₀ π τ i x = y) (Classical.propDecidable _) (1 / (L : ℝ)) 0) =
        (1 / (cyclicPeriod Y : ℝ)) *
          ∑ i : Fin (cyclicPeriod Y), (if cyclicSelector y₀ π τ i x = y then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hiy : cyclicSelector y₀ π τ i x = y <;> simp [L, hiy]
    rw [hconv, cyclicSelector_uniform_average y₀ π τ x y]; split_ifs <;> [exact le_rfl; positivity]

/-- **Exact blind-channel minimax over admissible selections**: when `oneLaw` is target-blind on
$\mathsf{Sel}_\tau$, for every sample size $m \in \mathbb{N}$ the minimax sample risk equals
$V^\star_\tau$ and is attained by `dataFreeLearner (uniformAdmissibleKernel y₀ hπ τ)`. -/
theorem deployed_exact_minimax [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) {τ : ℝ}
    (hne : IsAdmissibleNonemptyAE P π τ)
    (hblind : IsTargetBlindOn oneLaw (admissibleCore P π τ)) (m : ℕ) :
    minimaxSampleRisk P oneLaw (admissibleCore P π τ) m = exactBlindValue P π τ ∧
      ∀ y₀ : Y, sSup ((fun f : X → Y ↦ learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f)
        (dataFreeLearner (uniformAdmissibleKernel y₀ hπ τ)) f) ''
        admissibleCore P π τ) = exactBlindValue P π τ :=
  ⟨by rw [minimaxSampleRisk_eq_blindMinimaxValue P oneLaw
        (fun _ hf ↦ (mem_admissibleCore_iff.mp hf).1) hblind m,
        blindMinimaxValue_admissibleCore_eq P hπ hne],
   fun y₀ ↦ by
     simp_rw [learnerRisk_dataFreeLearner]
     exact sSup_classifierKernelRisk_uniformAdmissibleKernel_eq P y₀ hπ hne⟩

end CyclicSelectorsAndExactMinimax

/-! ### Placement of the exact blind value and neighborhood minimax bracket -/

section PlacementAndNeighborhoodBounds

private lemma two_le_multiplicity_iff [Fintype Y] (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    2 ≤ admissibleMultiplicity π τ x ↔ 2 ≤ (admissibleSet π τ x).card := by
  rw [admissibleMultiplicity_def]; omega

private lemma half_indicator_le_one_sub_inv [Fintype Y] (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    (1 / 2 : ℝ) * ({x' : X | 2 ≤ (admissibleSet π τ x').card}.indicator (1 : X → ℝ) x) ≤
      1 - 1 / (admissibleMultiplicity π τ x : ℝ) := by
  by_cases hx : x ∈ {x' : X | 2 ≤ (admissibleSet π τ x').card}
  · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    have h2 : (2 : ℝ) ≤ (admissibleMultiplicity π τ x : ℝ) := by
      exact_mod_cast (two_le_multiplicity_iff π τ x).mpr hx
    linarith [one_div_le_one_div_of_le zero_lt_two h2]
  · rw [Set.indicator_of_notMem hx, mul_zero]
    have h1 : (1 : ℝ) ≤ (admissibleMultiplicity π τ x : ℝ) := by
      exact_mod_cast one_le_admissibleMultiplicity π τ x
    exact sub_nonneg.mpr (div_le_one_of_le₀ h1 (by positivity))

/-- **Sandwich bounds for $V^\star_\tau$**: with $C = |\mathcal{Y}|$,
$\frac{1}{2} D^\star_\tau \le V^\star_\tau \le (1 - 1/C) D^\star_\tau$. -/
theorem exactBlindValue_bounds [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    (τ : ℝ) : (1 / 2 : ℝ) * overlapMass P π τ ≤ exactBlindValue P π τ ∧
      exactBlindValue P π τ ≤ (1 - 1 / (Fintype.card Y : ℝ)) * overlapMass P π τ := by
  let B : Set X := {x : X | 2 ≤ (admissibleSet π τ x).card}
  have hBm : MeasurableSet B := measurableSet_admissibleSet_prop hπ τ fun A ↦ 2 ≤ A.card
  have hintB : Integrable (B.indicator (1 : X → ℝ)) P := (integrable_const (1 : ℝ)).indicator hBm
  have hintV := integrable_one_sub_inv_multiplicity P hπ τ
  rw [overlapMass_def, ← integral_indicator_one hBm, ← integral_const_mul, ← integral_const_mul,
    exactBlindValue_def]
  refine ⟨integral_mono (hintB.const_mul _) hintV (half_indicator_le_one_sub_inv π τ),
    integral_mono hintV (hintB.const_mul _) fun x ↦ ?_⟩
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    have hk_pos : (0 : ℝ) < (admissibleMultiplicity π τ x : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_admissibleMultiplicity π τ x)
    have hC : (admissibleMultiplicity π τ x : ℝ) ≤ (Fintype.card Y : ℝ) := by
      exact_mod_cast admissibleMultiplicity_le_card π τ x
    linarith [one_div_le_one_div_of_le hk_pos hC]
  · rw [Set.indicator_of_notMem hx, mul_zero]
    have hk_lt : ¬ 2 ≤ admissibleMultiplicity π τ x := by rwa [two_le_multiplicity_iff]
    have hk1 : admissibleMultiplicity π τ x = 1 := by
      have := one_le_admissibleMultiplicity π τ x; omega
    simp [hk1]

/-- **Overlap-to-exact-value gap identity**:
$D^\star_\tau - V^\star_\tau = \mathbb{E}_{x \sim P}[\mathbf{1}\{k(x) \ge 2\} / k(x)]$. -/
theorem overlapMass_sub_exactBlindValue [MeasurableSpace X] [Fintype Y]
    (P : Measure X) [IsProbabilityMeasure P] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    (τ : ℝ) : overlapMass P π τ - exactBlindValue P π τ =
      ∫ x, {x' : X | 2 ≤ admissibleMultiplicity π τ x'}.indicator
        (fun x' ↦ 1 / (admissibleMultiplicity π τ x' : ℝ)) x ∂P := by
  let B : Set X := {x' : X | 2 ≤ admissibleMultiplicity π τ x'}
  have hB_eq : B = {x' : X | 2 ≤ (admissibleSet π τ x').card} := by
    ext x; exact two_le_multiplicity_iff π τ x
  have hBm : MeasurableSet B := hB_eq ▸ measurableSet_admissibleSet_prop hπ τ fun A ↦ 2 ≤ A.card
  rw [overlapMass_def, ← hB_eq, ← integral_indicator_one hBm, exactBlindValue_def,
    sub_eq_iff_eq_add]
  have hsum := integral_add ((integrable_inv_multiplicity P hπ τ).indicator hBm)
    (integrable_one_sub_inv_multiplicity P hπ τ)
  refine (integral_congr_ae (ae_of_all P fun x ↦ ?_)).trans hsum
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply]; ring
  · have hk_not : ¬ 2 ≤ admissibleMultiplicity π τ x := hx
    have hk1 : admissibleMultiplicity π τ x = 1 := by
      have := one_le_admissibleMultiplicity π τ x; omega
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, hk1]; norm_num

/-- **Binary-overlap equality characterization**: $V^\star_\tau = \frac{1}{2} D^\star_\tau$ if and
only if $k(x) \le 2$ for $P$-almost every $x$. -/
theorem exactBlindValue_eq_half_overlapMass_iff [MeasurableSpace X] [Fintype Y]
    (P : Measure X) [IsProbabilityMeasure P] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    (τ : ℝ) : exactBlindValue P π τ = (1 / 2 : ℝ) * overlapMass P π τ ↔
      ∀ᵐ x ∂P, admissibleMultiplicity π τ x ≤ 2 := by
  let B : Set X := {x : X | 2 ≤ (admissibleSet π τ x).card}
  have hBm : MeasurableSet B := measurableSet_admissibleSet_prop hπ τ fun A ↦ 2 ≤ A.card
  let lhsFun : X → ℝ := fun x ↦ (1 / 2 : ℝ) * B.indicator (1 : X → ℝ) x
  let rhsFun : X → ℝ := fun x ↦ 1 - 1 / (admissibleMultiplicity π τ x : ℝ)
  have hint_lhs : ∫ x, lhsFun x ∂P = (1 / 2 : ℝ) * overlapMass P π τ := by
    dsimp only [lhsFun]; rw [integral_const_mul, integral_indicator_one hBm, overlapMass_def]
  have hint_rhs : ∫ x, rhsFun x ∂P = exactBlindValue P π τ := (exactBlindValue_def P π τ).symm
  rw [← hint_rhs, ← hint_lhs, eq_comm, integral_eq_iff_of_ae_le (f := lhsFun) (g := rhsFun)
    (((integrable_const (1 : ℝ)).indicator hBm).const_mul _)
    (integrable_one_sub_inv_multiplicity P hπ τ) (ae_of_all P (half_indicator_le_one_sub_inv π τ))]
  refine Filter.eventually_congr (ae_of_all P fun x ↦ ?_); dsimp only [lhsFun, rhsFun]
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    have hk2 : 2 ≤ admissibleMultiplicity π τ x := (two_le_multiplicity_iff π τ x).mpr hx
    have hk_pos : (0 : ℝ) < (admissibleMultiplicity π τ x : ℝ) := by
      exact_mod_cast (by omega : 0 < admissibleMultiplicity π τ x)
    refine ⟨fun h ↦ ?_, fun hle2 ↦ by rw [le_antisymm hle2 hk2]; norm_num⟩
    have hinv : 1 / (admissibleMultiplicity π τ x : ℝ) = 1 / 2 := by linarith
    have hcast : (admissibleMultiplicity π τ x : ℝ) = 2 := by
      field_simp [hk_pos.ne'] at hinv; linarith
    exact_mod_cast hcast.le
  · have hk_not : ¬ 2 ≤ admissibleMultiplicity π τ x := by rwa [two_le_multiplicity_iff]
    have hk1 : admissibleMultiplicity π τ x = 1 := by
      have := one_le_admissibleMultiplicity π τ x; omega
    rw [Set.indicator_of_notMem hx, mul_zero, hk1]; norm_num

/-- **Tolerance-neighborhood minimax bracket**: under target blindness on $\mathsf{Sel}_\tau$,
$V^\star_\tau \le R_m(\mathcal{F}_{\tau,\zeta}) \le V^\star_\tau + \zeta$ uniformly in $m$. -/
theorem minimaxSampleRisk_admissibilityClass_bracket [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ)
    {ζ : ℝ} (hζ : 0 < ζ) (hblind : IsTargetBlindOn oneLaw (admissibleCore P π τ)) (m : ℕ) :
    exactBlindValue P π τ ≤ minimaxSampleRisk P oneLaw (admissibilityClass P π τ ζ) m ∧
      minimaxSampleRisk P oneLaw (admissibilityClass P π τ ζ) m ≤ exactBlindValue P π τ + ζ := by
  refine ⟨?_, ?_⟩
  · rw [← (deployed_exact_minimax P oneLaw hπ hne hblind m).1]
    exact minimaxSampleRisk_mono P oneLaw (admissibleCore_subset_admissibilityClass P hπ τ hζ)
      (fun _ hf ↦ (mem_admissibilityClass_iff.mp hf).1) m
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine (minimaxSampleRisk_le_of_learner P oneLaw (admissibilityClass P π τ ζ) m
      (dataFreeLearner (uniformAdmissibleKernel y₀ hπ τ))).trans
      (Real.sSup_le ?_ (by linarith [exactBlindValue_nonneg P π τ]))
    rintro _ ⟨f, hf, rfl⟩; dsimp only; rw [learnerRisk_dataFreeLearner]
    linarith [classifierKernelRisk_uniformAdmissibleKernel_le P y₀ hπ τ
        (mem_admissibilityClass_iff.mp hf).1,
      measureReal_notMem_lt_of_mem_admissibilityClass P hπ hf]

end PlacementAndNeighborhoodBounds

/-! ### Coherent-reading subclass, $\eta$-uniform coverage, and coherent-reading bridge -/

section CoherentReadingBridge

/-- Top-ranked labeling $f_a(x) := \arg\max_{y \in \mathcal{Y}} \text{score}(y, x)$ breaking ties
by $\le$ on $\mathcal{Y}$. -/
noncomputable def inducedReadingLabeling [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (score : Y → X → ℝ) (x : X) : Y :=
  (((Finset.univ : Finset Y).sort (rankRel score x))[0]?).getD
    (Finset.univ.min' Finset.univ_nonempty)

lemma inducedReadingLabeling_def [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (score : Y → X → ℝ) (x : X) : inducedReadingLabeling score x =
      (((Finset.univ : Finset Y).sort (rankRel score x))[0]?).getD
        (Finset.univ.min' Finset.univ_nonempty) := by unfold inducedReadingLabeling; rfl

private lemma rankRel_inducedReadingLabeling [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (score : Y → X → ℝ) (x : X) (y : Y) :
    rankRel score x (inducedReadingLabeling score x) y := by
  let S := (Finset.univ : Finset Y).sort (rankRel score x)
  have hlen : 0 < S.length := by simpa [S, Finset.length_sort] using Fintype.card_pos
  obtain ⟨j, hj_len, rfl⟩ :=
    List.mem_iff_getElem.mp ((Finset.mem_sort (rankRel score x)).mpr (Finset.mem_univ y))
  rw [inducedReadingLabeling_def]
  change rankRel score x ((S[0]?).getD (Finset.univ.min' Finset.univ_nonempty)) S[j]
  rw [List.getElem?_eq_getElem hlen, Option.getD_some]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact Or.inr ⟨rfl, le_rfl⟩
  · exact (List.pairwise_iff_getElem.mp ((Finset.univ : Finset Y).pairwise_sort (rankRel score x)))
      0 j hlen hj_len hj_pos

/-- `inducedReadingLabeling` maximizes `score · x` over all $y \in \mathcal{Y}$. -/
theorem score_le_inducedReadingLabeling [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (score : Y → X → ℝ) (x : X) (y : Y) :
    score y x ≤ score (inducedReadingLabeling score x) x := by
  rcases rankRel_inducedReadingLabeling score x y with hlt | ⟨heq, _⟩ <;> [exact hlt.le; linarith]

/-- Ties in `inducedReadingLabeling` are resolved by the smallest label under $\le$. -/
theorem inducedReadingLabeling_le_of_score_eq [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (score : Y → X → ℝ) (x : X) {y : Y}
    (hy : score y x = score (inducedReadingLabeling score x) x) :
    inducedReadingLabeling score x ≤ y := by
  rcases rankRel_inducedReadingLabeling score x y with hlt | ⟨_, hle⟩ <;> [linarith; exact hle]

/-- Whenever `IsAdmissibilityMeasurable score`, `inducedReadingLabeling score` is measurable. -/
theorem measurable_inducedReadingLabeling [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] [Nonempty Y] {score : Y → X → ℝ} (hscore : IsAdmissibilityMeasurable score) :
    Measurable (inducedReadingLabeling score) := by
  classical
  have hiff : ∀ x y, inducedReadingLabeling score x = y ↔ ∀ z : Y, rankRel score x y z :=
    fun x y ↦ ⟨fun h z ↦ h ▸ rankRel_inducedReadingLabeling score x z, fun hz ↦
      Std.Antisymm.antisymm _ _ (rankRel_inducedReadingLabeling score x y)
        (hz (inducedReadingLabeling score x))⟩
  have hrank : ∀ y z : Y, MeasurableSet {x : X | rankRel score x y z} := fun y z ↦ by
    have hmy : Measurable (score y) := (isAdmissibilityMeasurable_iff.mp hscore) y
    have hmz : Measurable (score z) := (isAdmissibilityMeasurable_iff.mp hscore) z
    have heq : {x : X | rankRel score x y z} = {x : X | score y x ≤ score z x}ᶜ ∪
        (({x : X | score y x ≤ score z x} ∩ {x : X | score z x ≤ score y x}) ∩
          {x : X | y ≤ z}) := by
      ext x; simp only [rankRel_def, mem_ofPred_eq, mem_union, mem_compl_iff, not_le,
        mem_inter_iff, @le_antisymm_iff ℝ _]
    exact heq ▸ (measurableSet_le hmy hmz).compl.union
      (((measurableSet_le hmy hmz).inter (measurableSet_le hmz hmy)).inter
        (MeasurableSet.const (y ≤ z)))
  intro s _
  have hunion : inducedReadingLabeling score ⁻¹' s =
      ⋃ y ∈ (Finset.univ : Finset Y).filter (· ∈ s), ⋂ z : Y, {x : X | rankRel score x y z} := by
    ext x; simp [← hiff]
  exact hunion ▸ Finset.measurableSet_biUnion _ fun y _ ↦ MeasurableSet.iInter (hrank y)

/-- Specialization to generative prompt-appended clauses $\iota(f_{\mathrm{NL}}, a)$. -/
theorem measurable_inducedReadingLabeling_appendClause [MeasurableSpace Tok]
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] [Nonempty Y] (llm : Kernel (List Tok) (List Tok))
    (verbalizer : Kernel (List Tok) Y) (prompt : S_NL → X → List Tok)
    (appendClause : S_NL → Clause → S_NL) (fNL : S_NL) (a : Clause)
    (hprompt : Measurable (prompt (appendClause fNL a))) :
    Measurable
      (inducedReadingLabeling (admissibilityScore llm verbalizer prompt (appendClause fNL a))) :=
  measurable_inducedReadingLabeling
    (isAdmissibilityMeasurable_of_measurable_prompt llm verbalizer prompt (appendClause fNL a)
      hprompt)

/-- The coherent-reading subclass $\mathcal{F}^{\mathrm{read}}_{\tau,\zeta} := \{f_a : a \in
\mathcal{R}_{\mathrm{read}}\} \cap \mathcal{F}_{\tau,\zeta}$. -/
noncomputable def coherentReadingSubclass [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] [Nonempty Y] (P : Measure X) (π : Y → X → ℝ) (τ ζ : ℝ) (R_read : Finset Clause)
    (clauseScore : Clause → Y → X → ℝ) : Set (X → Y) :=
  ((fun a : Clause ↦ inducedReadingLabeling (clauseScore a)) '' (R_read : Set Clause)) ∩
    admissibilityClass P π τ ζ

lemma coherentReadingSubclass_def [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] [Nonempty Y] (P : Measure X) (π : Y → X → ℝ) (τ ζ : ℝ) (R_read : Finset Clause)
    (clauseScore : Clause → Y → X → ℝ) :
    coherentReadingSubclass P π τ ζ R_read clauseScore =
      ((fun a : Clause ↦ inducedReadingLabeling (clauseScore a)) '' (R_read : Set Clause)) ∩
        admissibilityClass P π τ ζ := by unfold coherentReadingSubclass; rfl

@[simp, grind =]
lemma mem_coherentReadingSubclass_iff [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] [Nonempty Y] {P : Measure X} {π : Y → X → ℝ} {τ ζ : ℝ}
    {R_read : Finset Clause} {clauseScore : Clause → Y → X → ℝ} {f : X → Y} :
    f ∈ coherentReadingSubclass P π τ ζ R_read clauseScore ↔
      (∃ a ∈ R_read, inducedReadingLabeling (clauseScore a) = f) ∧
        f ∈ admissibilityClass P π τ ζ := by simp [coherentReadingSubclass_def]

/-- Prompt-conditioned specialization $\mathcal{F}^{\mathrm{read}}_{\tau,\zeta}(f_{\mathrm{NL}})$
via `admissibilityScore` and `appendClause`. -/
noncomputable def promptCoherentReadingSubclass [MeasurableSpace Tok] [MeasurableSpace X]
    [MeasurableSpace Y] [LinearOrder Y] [Fintype Y] [Nonempty Y] (P : Measure X)
    (llm : Kernel (List Tok) (List Tok)) (verbalizer : Kernel (List Tok) Y)
    (prompt : S_NL → X → List Tok) (appendClause : S_NL → Clause → S_NL)
    (fNL : S_NL) (τ ζ : ℝ) (R_read : Finset Clause) : Set (X → Y) :=
  coherentReadingSubclass P (admissibilityScore llm verbalizer prompt fNL) τ ζ R_read
    (fun a ↦ admissibilityScore llm verbalizer prompt (appendClause fNL a))

lemma promptCoherentReadingSubclass_def [MeasurableSpace Tok] [MeasurableSpace X]
    [MeasurableSpace Y] [LinearOrder Y] [Fintype Y] [Nonempty Y] (P : Measure X)
    (llm : Kernel (List Tok) (List Tok)) (verbalizer : Kernel (List Tok) Y)
    (prompt : S_NL → X → List Tok) (appendClause : S_NL → Clause → S_NL)
    (fNL : S_NL) (τ ζ : ℝ) (R_read : Finset Clause) :
    promptCoherentReadingSubclass P llm verbalizer prompt appendClause fNL τ ζ R_read =
      coherentReadingSubclass P (admissibilityScore llm verbalizer prompt fNL) τ ζ R_read
        (fun a ↦ admissibilityScore llm verbalizer prompt (appendClause fNL a)) := by
  unfold promptCoherentReadingSubclass; rfl

/-- The coherent-reading subclass is contained in $\mathcal{F}_{\tau,\zeta}$. -/
theorem coherentReadingSubclass_subset_admissibilityClass [MeasurableSpace X] [MeasurableSpace Y]
    [LinearOrder Y] [Fintype Y] [Nonempty Y] (P : Measure X) (π : Y → X → ℝ) (τ ζ : ℝ)
    (R_read : Finset Clause) (clauseScore : Clause → Y → X → ℝ) :
    coherentReadingSubclass P π τ ζ R_read clauseScore ⊆ admissibilityClass P π τ ζ :=
  Set.inter_subset_right

/-- Enlarging $\mathcal{R}_{\mathrm{read}}$ monotonically enlarges `coherentReadingSubclass`. -/
theorem coherentReadingSubclass_mono [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] [Nonempty Y] (P : Measure X) (π : Y → X → ℝ) (τ ζ : ℝ)
    {R₁ R₂ : Finset Clause} (hR : R₁ ⊆ R₂) (clauseScore : Clause → Y → X → ℝ) :
    coherentReadingSubclass P π τ ζ R₁ clauseScore ⊆
      coherentReadingSubclass P π τ ζ R₂ clauseScore := by
  rw [coherentReadingSubclass_def, coherentReadingSubclass_def]
  exact Set.inter_subset_inter_left _ (Set.image_mono (Finset.coe_subset.mpr hR))

/-- **Scope bound on the coherent-reading diameter**:
$\mathrm{diam}_P(\mathcal{F}^{\mathrm{read}}_{\tau,\zeta}) \le \mathrm{diam}_{\tau,\zeta}(P) \le
D^\star_\tau + 2\zeta$. -/
theorem classDiameter_coherentReadingSubclass_le [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ)
    (R_read : Finset Clause) (clauseScore : Clause → Y → X → ℝ) :
    classDiameter P (coherentReadingSubclass P π τ ζ R_read clauseScore) ≤
        admissibilityDiameter P π τ ζ ∧
      classDiameter P (coherentReadingSubclass P π τ ζ R_read clauseScore) ≤
        overlapMass P π τ + 2 * ζ := by
  have h1 : classDiameter P (coherentReadingSubclass P π τ ζ R_read clauseScore) ≤
      admissibilityDiameter P π τ ζ := admissibilityDiameter_def P π τ ζ ▸ classDiameter_mono P
    (coherentReadingSubclass_subset_admissibilityClass P π τ ζ R_read clauseScore)
  exact ⟨h1, h1.trans (admissibilityDiameter_bracket P hπ hne hζ).2⟩

/-- Probability simplex predicate $\lambda \in \Delta(\mathcal{C})$ on a finite family. -/
def IsSimplexOn (C : Finset α) (lam : α → ℝ) : Prop := (∀ f ∈ C, 0 ≤ lam f) ∧ ∑ f ∈ C, lam f = 1

lemma isSimplexOn_def (C : Finset α) (lam : α → ℝ) :
    IsSimplexOn C lam = ((∀ f ∈ C, 0 ≤ lam f) ∧ ∑ f ∈ C, lam f = 1) := by unfold IsSimplexOn; rfl

@[simp, grind =]
lemma isSimplexOn_iff {C : Finset α} {lam : α → ℝ} :
    IsSimplexOn C lam ↔ (∀ f ∈ C, 0 ≤ lam f) ∧ ∑ f ∈ C, lam f = 1 := by rw [isSimplexOn_def]

/-- Induced label mixture distribution $\mu_x^\lambda(y) := \sum_{f \in \mathcal{C} : f(x) = y}
\lambda(f)$ at input $x$. -/
noncomputable def readingMixtureLaw (C : Finset (X → Y)) (lam : (X → Y) → ℝ) (x : X) (y : Y) :
    ℝ := by classical exact ∑ f ∈ C.filter (fun f ↦ f x = y), lam f

lemma readingMixtureLaw_def (C : Finset (X → Y)) (lam : (X → Y) → ℝ) (x : X) (y : Y) :
    readingMixtureLaw C lam x y = by
      classical exact ∑ f ∈ C.filter (fun f ↦ f x = y), lam f := by
  unfold readingMixtureLaw; rfl

private lemma readingMixtureLaw_nonneg {C : Finset (X → Y)} {lam : (X → Y) → ℝ}
    (hnonneg : ∀ f ∈ C, 0 ≤ lam f) (x : X) (y : Y) : 0 ≤ readingMixtureLaw C lam x y := by
  classical
  rw [readingMixtureLaw_def]
  exact Finset.sum_nonneg fun f hf ↦ hnonneg f (Finset.mem_of_mem_filter f hf)

/-- At every input $x$, $\sum_{y \in \mathcal{Y}} \mu_x^\lambda(y) = \sum_{f \in \mathcal{C}}
\lambda(f)$. -/
theorem sum_readingMixtureLaw_eq [Fintype Y] (C : Finset (X → Y)) (lam : (X → Y) → ℝ) (x : X) :
    ∑ y : Y, readingMixtureLaw C lam x y = ∑ f ∈ C, lam f := by
  classical
  simp_rw [readingMixtureLaw_def]
  exact Finset.sum_fiberwise_of_maps_to (fun f (_ : f ∈ C) ↦ Finset.mem_univ (f x)) lam

private lemma measurable_readingMixtureLaw [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {C : Finset (X → Y)} (hCm : ∀ f ∈ C, Measurable f)
    (lam : (X → Y) → ℝ) (y : Y) : Measurable (fun x : X ↦ readingMixtureLaw C lam x y) := by
  classical
  have heq : (fun x : X ↦ readingMixtureLaw C lam x y) =
      fun x ↦ ∑ f ∈ C, {x' : X | f x' = y}.indicator (fun _ ↦ lam f) x := by
    ext x; rw [readingMixtureLaw_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun f _ ↦ by by_cases hfx : f x = y <;> simp [hfx]
  exact heq ▸ Finset.measurable_sum C fun f hf ↦
    measurable_const.indicator ((hCm f hf) (MeasurableSet.singleton y))

private lemma integrable_max_readingMixtureLaw [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    {C : Finset (X → Y)} (hCm : ∀ f ∈ C, Measurable f) {lam : (X → Y) → ℝ}
    (hlam : IsSimplexOn C lam) :
    Integrable (fun x : X ↦ ((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
      (Finset.univ_nonempty.image _)) P := by
  obtain ⟨hnonneg, hsum1⟩ := isSimplexOn_iff.mp hlam
  have heq : (fun x : X ↦ ((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
      (Finset.univ_nonempty.image _)) =
      Finset.univ.sup' Finset.univ_nonempty (fun y x ↦ readingMixtureLaw C lam x y) := by
    ext x; rw [Finset.max'_eq_sup', Finset.sup'_image, Finset.sup'_apply]; rfl
  have hm := heq ▸ Finset.measurable_sup' Finset.univ_nonempty
    fun y _ ↦ measurable_readingMixtureLaw hCm lam y
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with x; obtain ⟨y₀⟩ := ‹Nonempty Y›
  rw [Real.norm_of_nonneg ((readingMixtureLaw_nonneg hnonneg x y₀).trans
    (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ y₀))))]
  refine Finset.max'_le _ _ _ fun r hr ↦ ?_; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hr
  exact (Finset.single_le_sum (fun y' _ ↦ readingMixtureLaw_nonneg hnonneg x y')
    (Finset.mem_univ y)).trans_eq (by rw [sum_readingMixtureLaw_eq, hsum1])

/-- **$\eta$-uniform coverage**: a finite family $\mathcal{C}$ is $\eta$-uniformly covering for
$\mathsf{Sel}_\tau$ if some prior $\lambda^\star \in \Delta(\mathcal{C})$ has expected modal excess
$\mathbb{E}_{x \sim P}[\max_{y \in \mathcal{Y}} \mu_x^{\lambda^\star}(y) - 1/k(x)] \le \eta$. -/
def IsEtaUniformlyCovering [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) (C : Finset (X → Y)) (η : ℝ) : Prop :=
  ∃ lam : (X → Y) → ℝ, IsSimplexOn C lam ∧
    ∫ x, (((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
        (Finset.univ_nonempty.image _) - 1 / (admissibleMultiplicity π τ x : ℝ)) ∂P ≤ η

lemma isEtaUniformlyCovering_def [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) (C : Finset (X → Y)) (η : ℝ) :
    IsEtaUniformlyCovering P π τ C η = (∃ lam : (X → Y) → ℝ, IsSimplexOn C lam ∧
      ∫ x, (((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
          (Finset.univ_nonempty.image _) - 1 / (admissibleMultiplicity π τ x : ℝ)) ∂P ≤ η) := by
  unfold IsEtaUniformlyCovering; rfl

private lemma mixture_risk_ge_bayes [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    {C : Finset (X → Y)} (hCm : ∀ f ∈ C, Measurable f) {lam : (X → Y) → ℝ}
    (hlam : IsSimplexOn C lam) (κ : Kernel X Y) [IsMarkovKernel κ] :
    ∫ x, (1 - ((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
        (Finset.univ_nonempty.image _)) ∂P ≤
      ∑ f ∈ C, lam f * classifierKernelRisk P κ f :=
  weighted_classifierKernelRisk_ge P C (isSimplexOn_iff.mp hlam).2 hCm
    (integrable_max_readingMixtureLaw P hCm hlam) (fun x y ↦ by
      have heq : (∑ f ∈ C, @ite ℝ (f x = y) (Classical.propDecidable _) (lam f) 0) =
          readingMixtureLaw C lam x y := by rw [readingMixtureLaw_def, Finset.sum_filter]
      rw [heq]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))) κ

/-- **Plurality Bayes risk identity**: for any prior $\lambda \in \Delta(\mathcal{C})$ on a finite
family $\mathcal{C}$ of measurable labelings, the minimum $\lambda$-average risk over all Markov
classifiers equals $\mathbb{E}_{x \sim P}[1 - \max_{y \in \mathcal{Y}} \mu_x^\lambda(y)]$. -/
theorem sInf_mixture_classifierKernelRisk_eq [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    {C : Finset (X → Y)} (hCm : ∀ f ∈ C, Measurable f) {lam : (X → Y) → ℝ}
    (hlam : IsSimplexOn C lam) :
    sInf ((fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦
      ∑ f ∈ C, lam f * classifierKernelRisk P κ.1 f) '' Set.univ) =
        ∫ x, (1 - ((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
          (Finset.univ_nonempty.image _)) ∂P := by
  classical
  obtain ⟨hnonneg, hsum1⟩ := isSimplexOn_iff.mp hlam
  let linY : LinearOrder Y := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective
  let score : Y → X → ℝ := fun y x ↦ readingMixtureLaw C lam x y
  let hStar : X → Y := inducedReadingLabeling score
  have hhStar : Measurable hStar := measurable_inducedReadingLabeling
    (isAdmissibilityMeasurable_iff.mpr fun y ↦ measurable_readingMixtureLaw hCm lam y)
  refine le_antisymm ?_ ?_
  · have hle : sInf ((fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦
        ∑ f ∈ C, lam f * classifierKernelRisk P κ.1 f) '' Set.univ) ≤
          ∑ f ∈ C, lam f * classifierKernelRisk P (Kernel.deterministic hStar hhStar) f :=
      csInf_le ⟨0, fun _ ⟨κ, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun f hf ↦
        mul_nonneg (hnonneg f hf) (classifierKernelRisk_nonneg P κ.1 f)⟩
        ⟨⟨Kernel.deterministic hStar hhStar, inferInstance⟩, Set.mem_univ _, rfl⟩
    refine hle.trans_eq ?_
    rw [weighted_classifierKernelRisk_eq P C hsum1 hCm (Kernel.deterministic hStar hhStar)]
    refine integral_congr_ae (ae_of_all P fun x ↦ ?_); dsimp only; congr 1
    rw [Finset.sum_eq_single (hStar x)]
    · have h1 : (Kernel.deterministic hStar hhStar x).real {hStar x} = 1 := by
        simp [Kernel.deterministic_apply, Measure.real_def]
      have hmax : readingMixtureLaw C lam x (hStar x) =
          ((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
            (Finset.univ_nonempty.image _) :=
        le_antisymm (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (hStar x))))
          (Finset.max'_le _ _ _ fun r hr ↦ by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hr
            exact score_le_inducedReadingLabeling score x y)
      rw [h1, one_mul, ← hmax, readingMixtureLaw_def, Finset.sum_filter]
    · intro y _ hy
      have h0 : (Kernel.deterministic hStar hhStar x).real {y} = 0 := by
        simp [Kernel.deterministic_apply, Measure.real_def,
          Measure.dirac_apply' _ (MeasurableSet.singleton y), Ne.symm hy]
      rw [h0, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine le_csInf ⟨_, ⟨⟨Kernel.const X (Measure.dirac y₀), inferInstance⟩,
      Set.mem_univ _, rfl⟩⟩ fun _ ⟨κ, _, hr⟩ ↦ hr ▸ ?_
    exact @mixture_risk_ge_bayes X Y _ _ _ _ _ P _ C hCm lam hlam κ.1 κ.2

/-- **Coherent-reading upper bound (blind form)**: for any finite nonempty family
$\mathcal{C} \subseteq \mathcal{F}_{\tau,\zeta}$,
$V_{\mathrm{blind}}(\mathcal{C}) \le V^\star_\tau + \zeta$. -/
theorem coherent_bridge_blind_upper [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ ζ : ℝ)
    {C : Finset (X → Y)} (hCne : C.Nonempty)
    (hCsub : (C : Set (X → Y)) ⊆ admissibilityClass P π τ ζ) :
    blindMinimaxValue P (C : Set (X → Y)) ≤ exactBlindValue P π τ + ζ := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine (blindMinimaxValue_le_of_classifier P (C : Set (X → Y))
    (uniformAdmissibleKernel y₀ hπ τ)).trans (csSup_le ((Finset.coe_nonempty.mpr hCne).image _) ?_)
  rintro _ ⟨f, hfC, rfl⟩
  linarith [classifierKernelRisk_uniformAdmissibleKernel_le P y₀ hπ τ
      (mem_admissibilityClass_iff.mp (hCsub hfC)).1,
    measureReal_notMem_lt_of_mem_admissibilityClass P hπ (hCsub hfC)]

/-- **Coherent-reading upper bound (sample-size-$m$ form)**: for any finite nonempty family
$\mathcal{C} \subseteq \mathcal{F}_{\tau,\zeta}$ and target-blind channel on $\mathcal{C}$,
$R_m(\mathcal{C}) \le V^\star_\tau + \zeta$ for every $m \in \mathbb{N}$. -/
theorem coherent_bridge_upper [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ ζ : ℝ)
    {C : Finset (X → Y)} (hCne : C.Nonempty)
    (hCsub : (C : Set (X → Y)) ⊆ admissibilityClass P π τ ζ)
    (hblind : IsTargetBlindOn oneLaw (C : Set (X → Y))) (m : ℕ) :
    minimaxSampleRisk P oneLaw (C : Set (X → Y)) m ≤ exactBlindValue P π τ + ζ := by
  rw [minimaxSampleRisk_eq_blindMinimaxValue P oneLaw
    (fun _ hf ↦ (mem_admissibilityClass_iff.mp (hCsub hf)).1) hblind m]
  exact coherent_bridge_blind_upper P hπ τ ζ hCne hCsub

/-- **Coherent-reading bridge (blind form)**: if a finite nonempty family
$\mathcal{C} \subseteq \mathcal{F}_{\tau,\zeta}$ is $\eta$-uniformly covering for
$\mathsf{Sel}_\tau$, then $V^\star_\tau - \eta \le V_{\mathrm{blind}}(\mathcal{C}) \le
V^\star_\tau + \zeta$ and $|V^\star_\tau - V_{\mathrm{blind}}(\mathcal{C})| \le
\max\{\eta, \zeta\}$. -/
theorem coherent_bridge_blind [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ ζ η : ℝ)
    {C : Finset (X → Y)} (hCne : C.Nonempty)
    (hCsub : (C : Set (X → Y)) ⊆ admissibilityClass P π τ ζ)
    (hcov : IsEtaUniformlyCovering P π τ C η) :
    exactBlindValue P π τ - η ≤ blindMinimaxValue P (C : Set (X → Y)) ∧
      blindMinimaxValue P (C : Set (X → Y)) ≤ exactBlindValue P π τ + ζ ∧
      |exactBlindValue P π τ - blindMinimaxValue P (C : Set (X → Y))| ≤ max η ζ := by
  have hup := coherent_bridge_blind_upper P hπ τ ζ hCne hCsub
  have hCm : ∀ f ∈ C, Measurable f := fun f hf ↦ (mem_admissibilityClass_iff.mp (hCsub hf)).1
  have hlow : exactBlindValue P π τ - η ≤ blindMinimaxValue P (C : Set (X → Y)) := by
    obtain ⟨lam, hlam, hgap⟩ := hcov
    obtain ⟨hnonneg, hsum1⟩ := isSimplexOn_iff.mp hlam
    refine le_blindMinimaxValue P (C : Set (X → Y)) fun κ hκ ↦ ?_
    have hbdd := bddAbove_classifierKernelRisk_image P κ fun f (hf : f ∈ (C : Set _)) ↦ hCm f hf
    have hmix_le : ∑ f ∈ C, lam f * classifierKernelRisk P κ f ≤
        (∑ f ∈ C, lam f) * sSup ((fun g : X → Y ↦ classifierKernelRisk P κ g) '' (C : Set _)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun f hf ↦
        mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨f, hf, rfl⟩) (hnonneg f hf)
    rw [hsum1, one_mul] at hmix_le
    have hbayes := mixture_risk_ge_bayes P hCm hlam κ
    have hint_gap := (integrable_max_readingMixtureLaw P hCm hlam).sub
      (integrable_inv_multiplicity P hπ τ)
    have hdecomp : ∫ x, (1 - ((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
          (Finset.univ_nonempty.image _)) ∂P = exactBlindValue P π τ -
        ∫ x, (((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
            (Finset.univ_nonempty.image _) - 1 / (admissibleMultiplicity π τ x : ℝ)) ∂P := by
      rw [exactBlindValue_def, eq_sub_iff_add_eq]
      have hint_lhs : Integrable (fun x : X ↦ 1 -
          ((Finset.univ : Finset Y).image (readingMixtureLaw C lam x)).max'
            (Finset.univ_nonempty.image _)) P :=
        (integrable_const (1 : ℝ)).sub (integrable_max_readingMixtureLaw P hCm hlam)
      exact (integral_add hint_lhs hint_gap).symm.trans
        (integral_congr_ae (ae_of_all P fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring))
    linarith
  exact ⟨hlow, hup, abs_le.mpr ⟨by linarith [le_max_right η ζ], by linarith [le_max_left η ζ]⟩⟩

/-- **Coherent-reading bridge (sample-size-$m$ form)**: under target blindness on a finite
nonempty $\eta$-uniformly covering family $\mathcal{C} \subseteq \mathcal{F}_{\tau,\zeta}$, for
every sample size $m \in \mathbb{N}$ the minimax sample risk $R_m(\mathcal{C})$ agrees with
$V^\star_\tau$ up to $\max\{\eta, \zeta\}$. -/
theorem coherent_bridge [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ ζ η : ℝ)
    {C : Finset (X → Y)} (hCne : C.Nonempty)
    (hCsub : (C : Set (X → Y)) ⊆ admissibilityClass P π τ ζ)
    (hblind : IsTargetBlindOn oneLaw (C : Set (X → Y)))
    (hcov : IsEtaUniformlyCovering P π τ C η) (m : ℕ) :
    exactBlindValue P π τ - η ≤ minimaxSampleRisk P oneLaw (C : Set (X → Y)) m ∧
      minimaxSampleRisk P oneLaw (C : Set (X → Y)) m ≤ exactBlindValue P π τ + ζ ∧
      |exactBlindValue P π τ - minimaxSampleRisk P oneLaw (C : Set (X → Y)) m| ≤ max η ζ := by
  rw [minimaxSampleRisk_eq_blindMinimaxValue P oneLaw
    (fun _ hf ↦ (mem_admissibilityClass_iff.mp (hCsub hf)).1) hblind m]
  exact coherent_bridge_blind P hπ τ ζ η hCne hCsub hcov

end CoherentReadingBridge

end Papers.arxiv_2607_08961

end
