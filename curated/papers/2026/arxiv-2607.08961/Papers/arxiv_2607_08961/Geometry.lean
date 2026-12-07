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

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2607_08961.Channels

/-!
# Model-Admissible Labeling Geometry for NL-PAC

This module formalizes the thresholded admissibility sets, overlap mass, tolerance neighborhood,
almost-everywhere admissible core, maximal-spread selector pair, representation theorem, and
bracket tightness for NL-PAC:

1. **Admissible sets and overlap mass**: $A_\tau(x) = \{y \in \mathcal{Y} : \pi(y, x) \ge \tau\}$,
   almost-everywhere nonemptiness, overlap mass $D^\star_\tau = \Pr_{x \sim P}[|A_\tau(x)| \ge 2]$,
   threshold monotonicity, and vanishing overlap for $\tau > 1/2$.
2. **Tolerance class, admissible core, and diameter**: $\mathcal{F}_{\tau,\zeta}$,
   $\mathsf{Sel}_\tau$, $\mathrm{diam}_{\tau,\zeta}(P)$, and distance $d_P(u, \mathsf{Sel}_\tau)$.
3. **Maximal-spread selector pair**: ranked top-two admissible labels $(f_\tau^+, f_\tau^-)$
   lying in $\mathsf{Sel}_\tau$ and disagreeing on $\{x : |A_\tau(x)| \ge 2\}$ with disagreement
   $d_P(f_\tau^+, f_\tau^-) = D^\star_\tau$.
4. **Representation and tightness**: $\mathcal{F}_{\tau,\zeta}$ is the open $\zeta$-neighborhood of
   $\mathsf{Sel}_\tau$ in $d_P$, $\mathrm{diam}_P(\mathsf{Sel}_\tau) = D^\star_\tau$,
   $D^\star_\tau \le \mathrm{diam}_{\tau,\zeta}(P) \le D^\star_\tau + 2\zeta$, and both bracket
   endpoints are sharp under atomless singleton mass $\ge 2\zeta$ and atomic mass $\ge \zeta$.

## Main declarations

- `Papers.arxiv_2607_08961.admissibleSet`,
  `Papers.arxiv_2607_08961.IsAdmissibleNonemptyAE`,
  `Papers.arxiv_2607_08961.overlapMass`,
  `Papers.arxiv_2607_08961.overlapMass_anti`,
  `Papers.arxiv_2607_08961.overlapMass_eq_zero_of_one_half_lt`: thresholded admissible sets,
  overlap mass, and threshold behavior.
- `Papers.arxiv_2607_08961.admissibilityClass`,
  `Papers.arxiv_2607_08961.admissibleCore`,
  `Papers.arxiv_2607_08961.admissibilityDiameter`,
  `Papers.arxiv_2607_08961.distToCore`: tolerance class, core, diameter, and core distance.
- `Papers.arxiv_2607_08961.maximalSpreadPlus`,
  `Papers.arxiv_2607_08961.maximalSpreadMinus`,
  `Papers.arxiv_2607_08961.maximalSpread_mem_core`,
  `Papers.arxiv_2607_08961.disagreement_maximalSpread_eq`: maximal-spread pair and identity.
- `Papers.arxiv_2607_08961.admissibilityClass_eq_distToCore_lt`,
  `Papers.arxiv_2607_08961.classDiameter_admissibleCore_eq`,
  `Papers.arxiv_2607_08961.admissibilityDiameter_bracket`,
  `Papers.arxiv_2607_08961.admissibilityDiameter_eq_upper_of_isAtomless`,
  `Papers.arxiv_2607_08961.admissibilityDiameter_eq_lower_of_isPurelyAtomic`:
  representation theorem and bracket tightness.

## Source correspondence

Corresponds to Section 2.2 and Appendix B.1 of `arXiv:2607.08961v1`:
- `\label{def:admissible_set}` — `admissibleSet`
- `\label{a:finite_Y}` — `IsAdmissibleNonemptyAE`, `isAdmissibleNonemptyAE_of_le_inv_card`
- `\label{def:overlap_mass}` — `overlapMass`
- `\label{rem:tau}` — `admissibleSet_subset_of_le`, `overlapMass_anti`,
  `overlapMass_eq_zero_of_one_half_lt`
- `\label{def:ambiguity_set}` (ii), (iii) — `admissibilityClass`, `admissibleCore`,
  `admissibilityDiameter`
- `\label{def:maximal_spread}` — `rankRel`, `maximalSpreadPlus`, `maximalSpreadMinus`
- `\label{lem:diameter_elicited}` — `maximalSpread_mem_core`, `disagreement_maximalSpread_eq`
- `\label{thm:representation}` — `admissibilityClass_eq_distToCore_lt`,
  `classDiameter_admissibleCore_eq`, `admissibilityDiameter_bracket`
- `\label{prop:bracket_tightness}` — `admissibilityDiameter_eq_upper_of_isAtomless`,
  `admissibilityDiameter_eq_lower_of_isPurelyAtomic`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2607_08961

private lemma probReal_le_one' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} :
    μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma measureReal_sub_le_diff {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsFiniteMeasure P] (s t : Set α) :
    P.real s - P.real t ≤ P.real (s \ t) := by
  have hle : P.real s ≤ P.real (s \ t) + P.real t :=
    (measureReal_mono (Set.subset_sdiff_union s t)).trans (measureReal_union_le _ _)
  linarith

private lemma measurableSet_eq_fun_discrete {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y]
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : X | f x = g x} := by
  cases nonempty_fintype Y
  have heq : {x : X | f x = g x} = ⋃ y : Y, {x : X | f x = y} ∩ {x : X | g x = y} := by
    ext x
    simp [eq_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun y ↦
    (hf (MeasurableSet.singleton y)).inter (hg (MeasurableSet.singleton y))

/-! ### Admissible label sets and overlap mass -/

section AdmissibleSets

/-- The admissible label set $A_\tau(x) := \{y \in \mathcal{Y} : \pi(y, x) \ge \tau\}$ at
threshold $\tau$. -/
noncomputable def admissibleSet {X Y : Type*} [Fintype Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) : Finset Y :=
  Finset.univ.filter (fun y ↦ τ ≤ π y x)

/-- Definitional unfolding of `admissibleSet`. -/
lemma admissibleSet_def {X Y : Type*} [Fintype Y] (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    admissibleSet π τ x = Finset.univ.filter (fun y ↦ τ ≤ π y x) := rfl

/-- Membership characterization for `admissibleSet`. -/
@[simp, grind =]
lemma mem_admissibleSet {X Y : Type*} [Fintype Y] {π : Y → X → ℝ} {τ : ℝ} {x : X} {y : Y} :
    y ∈ admissibleSet π τ x ↔ τ ≤ π y x := by
  simp [admissibleSet_def]

/-- Admissible label sets contract monotonically as the threshold $\tau$ increases. -/
lemma admissibleSet_subset_of_le {X Y : Type*} [Fintype Y]
    (π : Y → X → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (x : X) :
    admissibleSet π τ₂ x ⊆ admissibleSet π τ₁ x := by
  intro y hy
  rw [mem_admissibleSet] at hy ⊢
  exact hτ.trans hy

/-- Under `IsAdmissibilityMeasurable π`, membership $y \in A_\tau(x)$ defines a measurable event. -/
lemma measurableSet_mem_admissibleSet {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) (y : Y) :
    MeasurableSet {x : X | y ∈ admissibleSet π τ x} := by
  simp only [mem_admissibleSet]
  exact measurableSet_le measurable_const ((isAdmissibilityMeasurable_iff.mp hπ) y)

/-- Under `IsAdmissibilityMeasurable π`, any predicate on the finite admissible set $A_\tau(x)$
defines a measurable subset of $\mathcal{X}$. -/
lemma measurableSet_admissibleSet_prop {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) (P : Finset Y → Prop) :
    MeasurableSet {x : X | P (admissibleSet π τ x)} := by
  classical
  have hfiber : ∀ A : Finset Y, MeasurableSet {x : X | admissibleSet π τ x = A} := by
    intro A
    have heq : {x : X | admissibleSet π τ x = A} =
        (⋂ y ∈ A, {x : X | y ∈ admissibleSet π τ x}) ∩
          (⋂ y ∈ (Finset.univ \ A), {x : X | y ∉ admissibleSet π τ x}) := by
      ext x
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
      rw [Finset.ext_iff]
      constructor
      · intro hA
        exact ⟨fun y hy ↦ (hA y).mpr hy,
          fun y hy hmem ↦ (Finset.mem_sdiff.mp hy).2 ((hA y).mp hmem)⟩
      · rintro ⟨h1, h2⟩ y
        exact ⟨fun hy ↦ by_contra fun hn ↦ h2 y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hn⟩) hy,
          fun hy ↦ h1 y hy⟩
    rw [heq]
    exact (Finset.measurableSet_biInter A fun y _ ↦ measurableSet_mem_admissibleSet hπ τ y).inter
      (Finset.measurableSet_biInter (Finset.univ \ A)
        fun y _ ↦ (measurableSet_mem_admissibleSet hπ τ y).compl)
  have hunion : {x : X | P (admissibleSet π τ x)} =
      ⋃ A ∈ (Finset.univ : Finset (Finset Y)).filter P,
        {x : X | admissibleSet π τ x = A} := by
    ext x
    simp
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun A _ ↦ hfiber A

/-- Almost-everywhere nonemptiness of the admissible label sets $A_\tau(x)$. -/
def IsAdmissibleNonemptyAE {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) : Prop :=
  ∀ᵐ x ∂P, (admissibleSet π τ x).Nonempty

/-- Definitional unfolding of `IsAdmissibleNonemptyAE`. -/
lemma isAdmissibleNonemptyAE_def {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) :
    IsAdmissibleNonemptyAE P π τ = (∀ᵐ x ∂P, (admissibleSet π τ x).Nonempty) := rfl

/-- Equivalence characterization of `IsAdmissibleNonemptyAE`. -/
@[simp, grind =]
lemma isAdmissibleNonemptyAE_iff {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    {P : Measure X} {π : Y → X → ℝ} {τ : ℝ} :
    IsAdmissibleNonemptyAE P π τ ↔ ∀ᵐ x ∂P, (admissibleSet π τ x).Nonempty := Iff.rfl

/-- Whenever $\sum_{y \in \mathcal{Y}} \pi(y, x) = 1$ and $\tau \le 1 / |\mathcal{Y}|$, the
admissible set $A_\tau(x)$ is nonempty at every $x$. -/
lemma admissibleSet_nonempty_of_le_inv_card {X Y : Type*} [Fintype Y] [Nonempty Y]
    {π : Y → X → ℝ} (hsum : ∀ x, ∑ y : Y, π y x = 1)
    {τ : ℝ} (hτ : τ ≤ (1 : ℝ) / Fintype.card Y) (x : X) :
    (admissibleSet π τ x).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hlt : ∀ y : Y, π y x < (1 : ℝ) / Fintype.card Y := by
    intro y
    have hnot : y ∉ admissibleSet π τ x := hne ▸ Finset.notMem_empty y
    rw [mem_admissibleSet, not_le] at hnot
    exact hnot.trans_le hτ
  have hsum_lt : ∑ y : Y, π y x < ∑ _y : Y, ((1 : ℝ) / Fintype.card Y) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hlt y
  have hc_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
    div_self hc_ne] at hsum_lt
  linarith [hsum x]

/-- Whenever $\sum_{y \in \mathcal{Y}} \pi(y, x) = 1$ and $\tau \le 1 / |\mathcal{Y}|$,
`IsAdmissibleNonemptyAE P π τ` holds automatically. -/
theorem isAdmissibleNonemptyAE_of_le_inv_card {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [Nonempty Y] (P : Measure X)
    {π : Y → X → ℝ} (hsum : ∀ x, ∑ y : Y, π y x = 1)
    {τ : ℝ} (hτ : τ ≤ (1 : ℝ) / Fintype.card Y) :
    IsAdmissibleNonemptyAE P π τ :=
  ae_of_all P (admissibleSet_nonempty_of_le_inv_card hsum hτ)

/-- The admissible-overlap mass $D^\star_\tau := \Pr_{x \sim P}[|A_\tau(x)| \ge 2]$. -/
noncomputable def overlapMass {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) : ℝ :=
  P.real {x : X | 2 ≤ (admissibleSet π τ x).card}

/-- Definitional unfolding of `overlapMass`. -/
lemma overlapMass_def {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) :
    overlapMass P π τ = P.real {x : X | 2 ≤ (admissibleSet π τ x).card} := rfl

/-- Overlap mass is nonnegative. -/
lemma overlapMass_nonneg {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) :
    0 ≤ overlapMass P π τ :=
  measureReal_nonneg

/-- Under a probability measure, overlap mass is at most $1$. -/
lemma overlapMass_le_one {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) [IsProbabilityMeasure P] (π : Y → X → ℝ) (τ : ℝ) :
    overlapMass P π τ ≤ 1 :=
  probReal_le_one'

/-- Overlap mass is antitone in the threshold $\tau$: $\tau_1 \le \tau_2 \implies
D^\star_{\tau_2} \le D^\star_{\tau_1}$. -/
theorem overlapMass_anti {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) [IsFiniteMeasure P] (π : Y → X → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    overlapMass P π τ₂ ≤ overlapMass P π τ₁ := by
  have hsub : {x : X | 2 ≤ (admissibleSet π τ₂ x).card} ⊆
      {x : X | 2 ≤ (admissibleSet π τ₁ x).card} :=
    fun x hx ↦ hx.trans (Finset.card_le_card (admissibleSet_subset_of_le π hτ x))
  exact measureReal_mono hsub

/-- When $\pi(\cdot, x)$ is a probability distribution and $\tau > 1/2$, at most one label can be
admissible at $x$. -/
lemma card_admissibleSet_le_one_of_one_half_lt {X Y : Type*} [Fintype Y]
    {π : Y → X → ℝ} (hnonneg : ∀ y x, 0 ≤ π y x) (hsum : ∀ x, ∑ y : Y, π y x = 1)
    {τ : ℝ} (hτ : (1 : ℝ) / 2 < τ) (x : X) :
    (admissibleSet π τ x).card ≤ 1 := by
  classical
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := Finset.one_lt_card_iff.mp hgt
  rw [mem_admissibleSet] at hy₁ hy₂
  have hpair : π y₁ x + π y₂ x ≤ ∑ y : Y, π y x := by
    have hsub : ({y₁, y₂} : Finset Y) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hnonneg y x
    rwa [Finset.sum_pair hne] at hle
  linarith [hsum x]

/-- When $\pi(\cdot, x)$ is a probability distribution at every $x$ and $\tau > 1/2$, the
admissible-overlap mass vanishes: $D^\star_\tau = 0$. -/
theorem overlapMass_eq_zero_of_one_half_lt {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) {π : Y → X → ℝ} (hnonneg : ∀ y x, 0 ≤ π y x)
    (hsum : ∀ x, ∑ y : Y, π y x = 1) {τ : ℝ} (hτ : (1 : ℝ) / 2 < τ) :
    overlapMass P π τ = 0 := by
  have hempty : {x : X | 2 ≤ (admissibleSet π τ x).card} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_le_of_lt (card_admissibleSet_le_one_of_one_half_lt hnonneg hsum hτ x) Nat.one_lt_two
  rw [overlapMass_def, hempty, measureReal_empty]

end AdmissibleSets

/-! ### Model-admissible class, core, diameter, and distance to core -/

section ClassAndCore

/-- The model-admissible labeling class $\mathcal{F}_{\tau,\zeta}$ of measurable labelings
satisfying $\Pr_{x \sim P}[f(x) \in A_\tau(x)] > 1 - \zeta$. -/
def admissibilityClass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ ζ : ℝ) : Set (X → Y) :=
  {f : X → Y | Measurable f ∧ 1 - ζ < P.real {x : X | f x ∈ admissibleSet π τ x}}

/-- Definitional unfolding of `admissibilityClass`. -/
lemma admissibilityClass_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ ζ : ℝ) :
    admissibilityClass P π τ ζ =
      {f : X → Y | Measurable f ∧ 1 - ζ < P.real {x : X | f x ∈ admissibleSet π τ x}} := rfl

/-- Membership characterization for `admissibilityClass`. -/
@[simp, grind =]
lemma mem_admissibilityClass_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    {P : Measure X} {π : Y → X → ℝ} {τ ζ : ℝ} {f : X → Y} :
    f ∈ admissibilityClass P π τ ζ ↔
      Measurable f ∧ 1 - ζ < P.real {x : X | f x ∈ admissibleSet π τ x} := Iff.rfl

/-- The almost-everywhere admissible core $\mathsf{Sel}_\tau$ of measurable labelings satisfying
$f(x) \in A_\tau(x)$ for $P$-almost every $x$. -/
def admissibleCore {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) : Set (X → Y) :=
  {f : X → Y | Measurable f ∧ ∀ᵐ x ∂P, f x ∈ admissibleSet π τ x}

/-- Definitional unfolding of `admissibleCore`. -/
lemma admissibleCore_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) :
    admissibleCore P π τ =
      {f : X → Y | Measurable f ∧ ∀ᵐ x ∂P, f x ∈ admissibleSet π τ x} := rfl

/-- Membership characterization for `admissibleCore`. -/
@[simp, grind =]
lemma mem_admissibleCore_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    {P : Measure X} {π : Y → X → ℝ} {τ : ℝ} {f : X → Y} :
    f ∈ admissibleCore P π τ ↔ Measurable f ∧ ∀ᵐ x ∂P, f x ∈ admissibleSet π τ x := Iff.rfl

/-- Under `IsAdmissibilityMeasurable π`, membership $f(x) \in A_\tau(x)$ is measurable for every
measurable labeling $f : \mathcal{X} \to \mathcal{Y}$. -/
lemma measurableSet_mem_admissibleSet_comp {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ)
    {f : X → Y} (hf : Measurable f) :
    MeasurableSet {x : X | f x ∈ admissibleSet π τ x} := by
  have heq : {x : X | f x ∈ admissibleSet π τ x} =
      ⋃ y : Y, {x : X | f x = y} ∩ {x : X | y ∈ admissibleSet π τ x} := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun y ↦
    (hf (MeasurableSet.singleton y)).inter (measurableSet_mem_admissibleSet hπ τ y)

/-- Every core selection belongs to the tolerance class $\mathcal{F}_{\tau,\zeta}$ for every
$\zeta > 0$. -/
theorem admissibleCore_subset_admissibilityClass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    admissibleCore P π τ ⊆ admissibilityClass P π τ ζ := by
  intro f ⟨hf, hae⟩
  refine ⟨hf, ?_⟩
  have hS : MeasurableSet {x : X | f x ∈ admissibleSet π τ x} :=
    measurableSet_mem_admissibleSet_comp hπ τ hf
  have hnull : P {x : X | f x ∉ admissibleSet π τ x} = 0 := ae_iff.mp hae
  have hcomp : {x : X | f x ∈ admissibleSet π τ x}ᶜ =
      {x : X | f x ∉ admissibleSet π τ x} := rfl
  have hreal : P.real {x : X | f x ∈ admissibleSet π τ x} = 1 := by
    have hadd := measureReal_add_measureReal_compl hS (μ := P)
    rw [hcomp, Measure.real_def P {x : X | f x ∉ admissibleSet π τ x}, hnull,
      ENNReal.toReal_zero, add_zero, probReal_univ] at hadd
    exact hadd
  linarith

/-- The almost-everywhere admissible core equals the intersection
$\bigcap_{\zeta > 0} \mathcal{F}_{\tau,\zeta}$. -/
theorem admissibleCore_eq_iInter {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) :
    admissibleCore P π τ = ⋂ ζ > (0 : ℝ), admissibilityClass P π τ ζ := by
  ext f
  simp only [mem_admissibleCore_iff, mem_iInter, mem_admissibilityClass_iff]
  constructor
  · intro hf ζ hζ
    exact admissibleCore_subset_admissibilityClass P hπ τ hζ hf
  · intro h
    obtain ⟨hf, _⟩ := h 1 zero_lt_one
    refine ⟨hf, ?_⟩
    have hS : MeasurableSet {x : X | f x ∈ admissibleSet π τ x} :=
      measurableSet_mem_admissibleSet_comp hπ τ hf
    have hcompl_le : ∀ n : ℕ,
        P.real {x : X | f x ∉ admissibleSet π τ x} ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hmem := (h (1 / ((n : ℝ) + 1)) hpos).2
      have hadd := measureReal_add_measureReal_compl hS (μ := P)
      rw [probReal_univ] at hadd
      have hcomp : {x : X | f x ∈ admissibleSet π τ x}ᶜ =
          {x : X | f x ∉ admissibleSet π τ x} := rfl
      rw [hcomp] at hadd
      linarith
    have hzero : P.real {x : X | f x ∉ admissibleSet π τ x} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      by_contra hpos
      rw [not_le] at hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      linarith [hcompl_le n]
    rw [ae_iff, Measure.real_def] at *
    exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top _ _)

/-- The model-admissible diameter $\mathrm{diam}_{\tau,\zeta}(P) :=
\mathrm{diam}_P(\mathcal{F}_{\tau,\zeta})$. -/
noncomputable def admissibilityDiameter {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ ζ : ℝ) : ℝ :=
  classDiameter P (admissibilityClass P π τ ζ)

/-- Definitional unfolding of `admissibilityDiameter`. -/
lemma admissibilityDiameter_def {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ ζ : ℝ) :
    admissibilityDiameter P π τ ζ = classDiameter P (admissibilityClass P π τ ζ) := rfl

/-- Model-admissible diameter is nonnegative. -/
lemma admissibilityDiameter_nonneg {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ ζ : ℝ) :
    0 ≤ admissibilityDiameter P π τ ζ :=
  classDiameter_nonneg P (admissibilityClass P π τ ζ)

/-- Under a probability measure, model-admissible diameter is at most $1$. -/
lemma admissibilityDiameter_le_one {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) [IsProbabilityMeasure P] (π : Y → X → ℝ) (τ ζ : ℝ) :
    admissibilityDiameter P π τ ζ ≤ 1 :=
  classDiameter_le_one P (admissibilityClass P π τ ζ)

/-- The disagreement distance $d_P(u, \mathsf{Sel}_\tau) := \inf_{v \in \mathsf{Sel}_\tau}
d_P(u, v)$ from a labeling $u$ to the admissible core. -/
noncomputable def distToCore {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) (u : X → Y) : ℝ :=
  sInf ((fun v : X → Y ↦ disagreement P u v) '' admissibleCore P π τ)

/-- Definitional unfolding of `distToCore`. -/
lemma distToCore_def {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) (u : X → Y) :
    distToCore P π τ u =
      sInf ((fun v : X → Y ↦ disagreement P u v) '' admissibleCore P π τ) := rfl

/-- Distance to the admissible core is nonnegative. -/
lemma distToCore_nonneg {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) (u : X → Y) :
    0 ≤ distToCore P π τ u := by
  rw [distToCore_def]
  exact Real.sInf_nonneg fun _ ⟨v, _, hv⟩ ↦ hv ▸ disagreement_nonneg P u v

end ClassAndCore

/-! ### Maximal-spread pair -/

section MaximalSpread

/-- The ranking relation at input $x$ placing $y_1$ before $y_2$ when $\pi(y_1, x) > \pi(y_2, x)$,
breaking ties by the total order $\le$ on $\mathcal{Y}$. -/
def rankRel {X Y : Type*} [LinearOrder Y] (π : Y → X → ℝ) (x : X) (y₁ y₂ : Y) : Prop :=
  π y₂ x < π y₁ x ∨ (π y₁ x = π y₂ x ∧ y₁ ≤ y₂)

/-- Definitional unfolding of `rankRel`. -/
lemma rankRel_def {X Y : Type*} [LinearOrder Y] (π : Y → X → ℝ) (x : X) (y₁ y₂ : Y) :
    rankRel π x y₁ y₂ = (π y₂ x < π y₁ x ∨ (π y₁ x = π y₂ x ∧ y₁ ≤ y₂)) := rfl

noncomputable instance instDecidableRelRankRel {X Y : Type*} [LinearOrder Y]
    (π : Y → X → ℝ) (x : X) : DecidableRel (rankRel π x) :=
  fun y₁ y₂ ↦ inferInstanceAs (Decidable (π y₂ x < π y₁ x ∨ (π y₁ x = π y₂ x ∧ y₁ ≤ y₂)))

instance instIsTransRankRel {X Y : Type*} [LinearOrder Y]
    (π : Y → X → ℝ) (x : X) : IsTrans Y (rankRel π x) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, hle1⟩ <;> rcases hbc with h2 | ⟨h2, hle2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, hle1.trans hle2⟩

instance instAntisymmRankRel {X Y : Type*} [LinearOrder Y]
    (π : Y → X → ℝ) (x : X) : Std.Antisymm (rankRel π x) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, hle1⟩ <;> rcases hba with h2 | ⟨_, hle2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (by linarith)
    · exact absurd h2 (by linarith)
    · exact le_antisymm hle1 hle2

instance instTotalRankRel {X Y : Type*} [LinearOrder Y]
    (π : Y → X → ℝ) (x : X) : Std.Total (rankRel π x) where
  total a b := by
    rcases lt_trichotomy (π a x) (π b x) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total a b with hle | hle
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
    · exact Or.inl (Or.inl hgt)

/-- The top-ranked admissible selector $f_\tau^+(x) = y_{(1)}(x)$ (defaulting to
$\min \mathcal{Y}$ when $A_\tau(x) = \emptyset$). -/
noncomputable def maximalSpreadPlus {X Y : Type*} [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) : Y :=
  (((admissibleSet π τ x).sort (rankRel π x))[0]?).getD
    (Finset.univ.min' Finset.univ_nonempty)

/-- Definitional unfolding of `maximalSpreadPlus`. -/
lemma maximalSpreadPlus_def {X Y : Type*} [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    maximalSpreadPlus π τ x =
      (((admissibleSet π τ x).sort (rankRel π x))[0]?).getD
        (Finset.univ.min' Finset.univ_nonempty) := rfl

/-- The second-ranked admissible selector $f_\tau^-(x) = y_{(\min\{2, |A_\tau(x)|\})}(x)$
(defaulting to $\min \mathcal{Y}$ when $A_\tau(x) = \emptyset$). -/
noncomputable def maximalSpreadMinus {X Y : Type*} [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) : Y :=
  let L := (admissibleSet π τ x).sort (rankRel π x)
  (L[min 1 (L.length - 1)]?).getD (Finset.univ.min' Finset.univ_nonempty)

/-- Definitional unfolding of `maximalSpreadMinus`. -/
lemma maximalSpreadMinus_def {X Y : Type*} [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    maximalSpreadMinus π τ x =
      let L := (admissibleSet π τ x).sort (rankRel π x)
      (L[min 1 (L.length - 1)]?).getD (Finset.univ.min' Finset.univ_nonempty) := rfl

private noncomputable def thresholdSignature {X Y : Type*} (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    (Y → Bool) × (Y × Y → Bool) :=
  (fun y ↦ decide (τ ≤ π y x), fun p ↦ decide (π p.1 x ≤ π p.2 x))

private lemma measurableSet_decide_eq {X : Type*} [MeasurableSpace X]
    {P : X → Prop} [DecidablePred P] (hP : MeasurableSet {x : X | P x}) (b : Bool) :
    MeasurableSet {x : X | decide (P x) = b} := by
  cases b
  · simpa only [decide_eq_false_iff_not, Set.compl_ofPred] using hP.compl
  · simpa only [decide_eq_true_iff] using hP

private lemma rankedAdmissibleList_eq_of_signature_eq {X Y : Type*} [LinearOrder Y] [Fintype Y]
    (π : Y → X → ℝ) (τ : ℝ) {x₁ x₂ : X}
    (hsig : thresholdSignature π τ x₁ = thresholdSignature π τ x₂) :
    (admissibleSet π τ x₁).sort (rankRel π x₁) =
      (admissibleSet π τ x₂).sort (rankRel π x₂) := by
  have h1 : ∀ y, decide (τ ≤ π y x₁) = decide (τ ≤ π y x₂) :=
    fun y ↦ congr_fun (congr_arg Prod.fst hsig) y
  have h2 : ∀ a b, decide (π a x₁ ≤ π b x₁) = decide (π a x₂ ≤ π b x₂) :=
    fun a b ↦ congr_fun (congr_arg Prod.snd hsig) (a, b)
  have hA : admissibleSet π τ x₁ = admissibleSet π τ x₂ := by
    ext y
    simp only [mem_admissibleSet]
    exact decide_eq_decide.mp (h1 y)
  have hR : rankRel π x₁ = rankRel π x₂ := by
    ext a b
    simp only [rankRel_def]
    have hlt : π b x₁ < π a x₁ ↔ π b x₂ < π a x₂ := by
      simp only [← not_le, not_iff_not]
      exact decide_eq_decide.mp (h2 a b)
    have heq : π a x₁ = π b x₁ ↔ π a x₂ = π b x₂ := by
      rw [le_antisymm_iff, le_antisymm_iff]
      exact and_congr (decide_eq_decide.mp (h2 a b)) (decide_eq_decide.mp (h2 b a))
    rw [hlt, heq]
  rw [hA]
  congr 1

private lemma measurable_of_factors_rankedList {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y] [Fintype Y] [Nonempty Y]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) (f : X → Y)
    (hf : ∀ x₁ x₂,
      (admissibleSet π τ x₁).sort (rankRel π x₁) =
        (admissibleSet π τ x₂).sort (rankRel π x₂) → f x₁ = f x₂) :
    Measurable f := by
  classical
  let Sig := (Y → Bool) × (Y × Y → Bool)
  let msSig : MeasurableSpace Sig := ⊤
  have hsig_meas : @Measurable X Sig ‹_› msSig (thresholdSignature π τ) := by
    intro s _
    have hpre_sing : ∀ a : Sig, MeasurableSet (thresholdSignature π τ ⁻¹' {a}) := by
      intro a
      have heq : thresholdSignature π τ ⁻¹' {a} =
          (⋂ y : Y, {x : X | decide (τ ≤ π y x) = a.1 y}) ∩
            (⋂ p : Y × Y, {x : X | decide (π p.1 x ≤ π p.2 x) = a.2 p}) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_ofPred_eq]
        rw [Prod.ext_iff, funext_iff, funext_iff]
        rfl
      rw [heq]
      refine (MeasurableSet.iInter fun y ↦ ?_).inter (MeasurableSet.iInter fun p ↦ ?_)
      · exact measurableSet_decide_eq
          (measurableSet_le measurable_const ((isAdmissibilityMeasurable_iff.mp hπ) y)) (a.1 y)
      · exact measurableSet_decide_eq
          (measurableSet_le ((isAdmissibilityMeasurable_iff.mp hπ) p.1)
            ((isAdmissibilityMeasurable_iff.mp hπ) p.2)) (a.2 p)
    have hunion : thresholdSignature π τ ⁻¹' s =
        ⋃ a ∈ s.toFinite.toFinset, thresholdSignature π τ ⁻¹' {a} := by
      ext x
      simp
    rw [hunion]
    exact Finset.measurableSet_biUnion _ fun a _ ↦ hpre_sing a
  let g : Sig → Y := fun s ↦
    if h : ∃ x : X, thresholdSignature π τ x = s then
      f h.choose
    else
      Finset.univ.min' Finset.univ_nonempty
  have hg_meas : @Measurable Sig Y msSig ‹_› g := fun _ _ ↦ trivial
  have hcomp : f = g ∘ thresholdSignature π τ := by
    ext x
    have hex : ∃ x' : X, thresholdSignature π τ x' = thresholdSignature π τ x := ⟨x, rfl⟩
    simp only [g, Function.comp_apply, dite_eq_left hex]
    exact (hf hex.choose x (rankedAdmissibleList_eq_of_signature_eq π τ hex.choose_spec)).symm
  rw [hcomp]
  exact hg_meas.comp hsig_meas

/-- The top-ranked admissible selector $f_\tau^+$ is $\mathscr{F}_{\mathcal{X}}$-measurable under
`IsAdmissibilityMeasurable π`. -/
lemma measurable_maximalSpreadPlus {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y] [Fintype Y] [Nonempty Y]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) :
    Measurable (maximalSpreadPlus π τ) := by
  refine measurable_of_factors_rankedList hπ τ (maximalSpreadPlus π τ) fun x₁ x₂ hL ↦ ?_
  rw [maximalSpreadPlus_def, maximalSpreadPlus_def, hL]

/-- The second-ranked admissible selector $f_\tau^-$ is $\mathscr{F}_{\mathcal{X}}$-measurable under
`IsAdmissibilityMeasurable π`. -/
lemma measurable_maximalSpreadMinus {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y] [Fintype Y] [Nonempty Y]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) :
    Measurable (maximalSpreadMinus π τ) := by
  refine measurable_of_factors_rankedList hπ τ (maximalSpreadMinus π τ) fun x₁ x₂ hL ↦ ?_
  rw [maximalSpreadMinus_def, maximalSpreadMinus_def]
  dsimp only
  rw [hL]

/-- Whenever $A_\tau(x)$ is nonempty, $f_\tau^+(x) \in A_\tau(x)$. -/
lemma maximalSpreadPlus_mem_admissibleSet {X Y : Type*}
    [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (π : Y → X → ℝ) (τ : ℝ) {x : X} (hne : (admissibleSet π τ x).Nonempty) :
    maximalSpreadPlus π τ x ∈ admissibleSet π τ x := by
  let L := (admissibleSet π τ x).sort (rankRel π x)
  have hlen : 0 < L.length := by
    simpa [L, Finset.length_sort] using hne.card_pos
  have hget : L[0]? = some L[0] := List.getElem?_eq_getElem hlen
  have hmemL : L[0] ∈ L := List.getElem_mem hlen
  rw [maximalSpreadPlus_def]
  change (L[0]?).getD (Finset.univ.min' Finset.univ_nonempty) ∈ admissibleSet π τ x
  rw [hget, Option.getD_some]
  exact (Finset.mem_sort (rankRel π x)).mp hmemL

/-- Whenever $A_\tau(x)$ is nonempty, $f_\tau^-(x) \in A_\tau(x)$. -/
lemma maximalSpreadMinus_mem_admissibleSet {X Y : Type*}
    [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (π : Y → X → ℝ) (τ : ℝ) {x : X} (hne : (admissibleSet π τ x).Nonempty) :
    maximalSpreadMinus π τ x ∈ admissibleSet π τ x := by
  let L := (admissibleSet π τ x).sort (rankRel π x)
  have hlen : 0 < L.length := by
    simpa [L, Finset.length_sort] using hne.card_pos
  have hidx : min 1 (L.length - 1) < L.length :=
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hlen zero_lt_one)
  have hget : L[min 1 (L.length - 1)]? = some L[min 1 (L.length - 1)] :=
    List.getElem?_eq_getElem hidx
  have hmemL : L[min 1 (L.length - 1)] ∈ L := List.getElem_mem hidx
  rw [maximalSpreadMinus_def]
  change (L[min 1 (L.length - 1)]?).getD
    (Finset.univ.min' Finset.univ_nonempty) ∈ admissibleSet π τ x
  rw [hget, Option.getD_some]
  exact (Finset.mem_sort (rankRel π x)).mp hmemL

/-- The maximal-spread pair disagrees at $x$ if and only if $|A_\tau(x)| \ge 2$. -/
lemma maximalSpreadPlus_ne_maximalSpreadMinus_iff {X Y : Type*}
    [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    maximalSpreadPlus π τ x ≠ maximalSpreadMinus π τ x ↔ 2 ≤ (admissibleSet π τ x).card := by
  let L := (admissibleSet π τ x).sort (rankRel π x)
  have hlen_eq : L.length = (admissibleSet π τ x).card := Finset.length_sort (rankRel π x)
  by_cases hcard : 2 ≤ (admissibleSet π τ x).card
  · have hlen2 : 2 ≤ L.length := hlen_eq ▸ hcard
    have h0 : 0 < L.length := lt_of_lt_of_le Nat.zero_lt_two hlen2
    have h1 : 1 < L.length := lt_of_lt_of_le Nat.one_lt_two hlen2
    have hmin : min 1 (L.length - 1) = 1 := min_eq_left (Nat.le_sub_of_add_le hlen2)
    rw [maximalSpreadPlus_def, maximalSpreadMinus_def]
    change (L[0]?).getD (Finset.univ.min' Finset.univ_nonempty) ≠
      (L[min 1 (L.length - 1)]?).getD (Finset.univ.min' Finset.univ_nonempty) ↔ _
    rw [hmin, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      Option.getD_some, Option.getD_some]
    have hne : L[0] ≠ L[1] :=
      (List.pairwise_iff_getElem.mp ((admissibleSet π τ x).sort_nodup (rankRel π x)))
        0 1 h0 h1 Nat.zero_lt_one
    exact iff_of_true hne hcard
  · have hnot : ¬ (2 ≤ (admissibleSet π τ x).card) := hcard
    have hle1 : L.length ≤ 1 := by omega
    have hmin : min 1 (L.length - 1) = 0 := by omega
    rw [maximalSpreadPlus_def, maximalSpreadMinus_def]
    change (L[0]?).getD (Finset.univ.min' Finset.univ_nonempty) ≠
      (L[min 1 (L.length - 1)]?).getD (Finset.univ.min' Finset.univ_nonempty) ↔ _
    rw [hmin]
    exact iff_of_false (fun h ↦ h rfl) hnot

/-- **Maximal-spread core membership**: under `IsAdmissibilityMeasurable π` and
`IsAdmissibleNonemptyAE P π τ`, both $f_\tau^+$ and $f_\tau^-$ belong to the admissible core
$\mathsf{Sel}_\tau$. -/
theorem maximalSpread_mem_core {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) :
    maximalSpreadPlus π τ ∈ admissibleCore P π τ ∧
      maximalSpreadMinus π τ ∈ admissibleCore P π τ := by
  refine ⟨⟨measurable_maximalSpreadPlus hπ τ, ?_⟩, ⟨measurable_maximalSpreadMinus hπ τ, ?_⟩⟩
  · filter_upwards [isAdmissibleNonemptyAE_iff.mp hne] with x hx
    exact maximalSpreadPlus_mem_admissibleSet π τ hx
  · filter_upwards [isAdmissibleNonemptyAE_iff.mp hne] with x hx
    exact maximalSpreadMinus_mem_admissibleSet π τ hx

/-- **Maximal-spread disagreement identity**: the disagreement set of $(f_\tau^+, f_\tau^-)$
coincides pointwise with $\{x : |A_\tau(x)| \ge 2\}$, and hence
$d_P(f_\tau^+, f_\tau^-) = D^\star_\tau$. -/
theorem disagreement_maximalSpread_eq {X Y : Type*}
    [MeasurableSpace X] [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) :
    {x : X | maximalSpreadPlus π τ x ≠ maximalSpreadMinus π τ x} =
        {x : X | 2 ≤ (admissibleSet π τ x).card} ∧
      disagreement P (maximalSpreadPlus π τ) (maximalSpreadMinus π τ) = overlapMass P π τ := by
  have hset : {x : X | maximalSpreadPlus π τ x ≠ maximalSpreadMinus π τ x} =
      {x : X | 2 ≤ (admissibleSet π τ x).card} := by
    ext x
    exact maximalSpreadPlus_ne_maximalSpreadMinus_iff π τ x
  refine ⟨hset, ?_⟩
  rw [disagreement_def, overlapMass_def, hset]

end MaximalSpread

/-! ### Representation theorem and bracket tightness -/

section RepresentationAndTightness

private noncomputable def coreProjection {X Y : Type*} [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (π : Y → X → ℝ) (τ : ℝ) (u : X → Y) (x : X) : Y :=
  if u x ∈ admissibleSet π τ x then u x else maximalSpreadPlus π τ x

private lemma measurable_coreProjection {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] [Nonempty Y]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ)
    {u : X → Y} (hu : Measurable u) :
    Measurable (coreProjection π τ u) := by
  have hS : MeasurableSet {x : X | u x ∈ admissibleSet π τ x} :=
    measurableSet_mem_admissibleSet_comp hπ τ hu
  exact Measurable.ite hS hu (measurable_maximalSpreadPlus hπ τ)

private lemma coreProjection_mem_core {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] [Nonempty Y]
    (P : Measure X) {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ)
    {u : X → Y} (hu : Measurable u) :
    coreProjection π τ u ∈ admissibleCore P π τ := by
  refine ⟨measurable_coreProjection hπ τ hu, ?_⟩
  filter_upwards [isAdmissibleNonemptyAE_iff.mp hne] with x hx
  by_cases hmem : u x ∈ admissibleSet π τ x
  · simp [coreProjection, hmem]
  · simp [coreProjection, hmem, maximalSpreadPlus_mem_admissibleSet π τ hx]

private lemma disagreement_coreProjection_le {X Y : Type*}
    [MeasurableSpace X] [LinearOrder Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsFiniteMeasure P] (π : Y → X → ℝ) (τ : ℝ) (u : X → Y) :
    disagreement P u (coreProjection π τ u) ≤
      P.real {x : X | u x ∉ admissibleSet π τ x} := by
  have hsub : {x : X | u x ≠ coreProjection π τ u x} ⊆
      {x : X | u x ∉ admissibleSet π τ x} := by
    intro x hx hmem
    apply hx
    simp [coreProjection, hmem]
  rw [disagreement_def]
  exact measureReal_mono hsub

private lemma disagreement_coreProjection_lt_of_mem {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [LinearOrder Y]
    [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ ζ : ℝ} {u : X → Y} (hu : u ∈ admissibilityClass P π τ ζ) :
    disagreement P u (coreProjection π τ u) < ζ := by
  obtain ⟨hum, hcov⟩ := mem_admissibilityClass_iff.mp hu
  have hS : MeasurableSet {x : X | u x ∈ admissibleSet π τ x} :=
    measurableSet_mem_admissibleSet_comp hπ τ hum
  have hadd := measureReal_add_measureReal_compl hS (μ := P)
  rw [probReal_univ] at hadd
  have hcomp : {x : X | u x ∈ admissibleSet π τ x}ᶜ =
      {x : X | u x ∉ admissibleSet π τ x} := rfl
  rw [hcomp] at hadd
  have hle := disagreement_coreProjection_le P π τ u
  linarith

/-- **Core projection lemma**: every member $u \in \mathcal{F}_{\tau,\zeta}$ admits an
almost-everywhere admissible core selection $v \in \mathsf{Sel}_\tau$ within disagreement distance
$d_P(u, v) < \zeta$. -/
theorem exists_admissibleCore_disagreement_lt {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ ζ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ)
    {u : X → Y} (hu : u ∈ admissibilityClass P π τ ζ) :
    ∃ v ∈ admissibleCore P π τ, disagreement P u v < ζ := by
  let linY : LinearOrder Y := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective
  have hm := (mem_admissibilityClass_iff.mp hu).1
  exact ⟨coreProjection π τ u, coreProjection_mem_core P hπ hne hm,
    disagreement_coreProjection_lt_of_mem P hπ hu⟩

/-- **Representation of the tolerance class**: under `IsAdmissibilityMeasurable π` and
`IsAdmissibleNonemptyAE P π τ`, $\mathcal{F}_{\tau,\zeta}$ equals the open $\zeta$-neighborhood
$\{u \text{ measurable} : d_P(u, \mathsf{Sel}_\tau) < \zeta\}$. -/
theorem admissibilityClass_eq_distToCore_lt {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) (ζ : ℝ) :
    admissibilityClass P π τ ζ = {u : X → Y | Measurable u ∧ distToCore P π τ u < ζ} := by
  let linY : LinearOrder Y := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective
  ext u
  simp only [mem_admissibilityClass_iff, mem_ofPred_eq]
  refine and_congr_right fun hu ↦ ?_
  constructor
  · intro hcov
    have hv : coreProjection π τ u ∈ admissibleCore P π τ :=
      coreProjection_mem_core P hπ hne hu
    have hle : distToCore P π τ u ≤ disagreement P u (coreProjection π τ u) := by
      rw [distToCore_def]
      exact csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ disagreement_nonneg P u w⟩
        ⟨coreProjection π τ u, hv, rfl⟩
    exact hle.trans_lt (disagreement_coreProjection_lt_of_mem P hπ ⟨hu, hcov⟩)
  · intro hdist
    have hneCore : ((fun v : X → Y ↦ disagreement P u v) '' admissibleCore P π τ).Nonempty :=
      ⟨disagreement P u (maximalSpreadPlus π τ), maximalSpreadPlus π τ,
        (maximalSpread_mem_core P hπ hne).1, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, huv⟩ := exists_lt_of_csInf_lt hneCore hdist
    obtain ⟨hvm, hvae⟩ := mem_admissibleCore_iff.mp hv
    have hEq : MeasurableSet {x : X | u x = v x} := measurableSet_eq_fun_discrete hu hvm
    have hsub : {x : X | u x = v x} \ {x : X | v x ∉ admissibleSet π τ x} ⊆
        {x : X | u x ∈ admissibleSet π τ x} := by
      rintro x ⟨huvx, hvmem⟩
      rw [mem_ofPred_eq, not_not] at hvmem
      rw [mem_ofPred_eq, huvx]
      exact hvmem
    have hnull : P {x : X | v x ∉ admissibleSet π τ x} = 0 := ae_iff.mp hvae
    have hreal_null : P.real {x : X | v x ∉ admissibleSet π τ x} = 0 := by
      rw [Measure.real_def, hnull, ENNReal.toReal_zero]
    have hsdiff : P.real {x : X | u x = v x} ≤
        P.real ({x : X | u x = v x} \ {x : X | v x ∉ admissibleSet π τ x}) := by
      have hle := measureReal_sub_le_diff P {x : X | u x = v x} {x : X | v x ∉ admissibleSet π τ x}
      linarith
    have hcov_ge : P.real {x : X | u x = v x} ≤ P.real {x : X | u x ∈ admissibleSet π τ x} :=
      hsdiff.trans (measureReal_mono hsub)
    have hadd := measureReal_add_measureReal_compl hEq (μ := P)
    rw [probReal_univ] at hadd
    have hcomp : {x : X | u x = v x}ᶜ = {x : X | u x ≠ v x} := rfl
    rw [hcomp, ← disagreement_def] at hadd
    linarith

/-- **Core diameter identity**: under `IsAdmissibilityMeasurable π` and
`IsAdmissibleNonemptyAE P π τ`, $\mathrm{diam}_P(\mathsf{Sel}_\tau) = D^\star_\tau$. -/
theorem classDiameter_admissibleCore_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) :
    classDiameter P (admissibleCore P π τ) = overlapMass P π τ := by
  let linY : LinearOrder Y := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective
  refine le_antisymm ?_ ?_
  · refine classDiameter_le P (overlapMass_nonneg P π τ) fun u hu v hv ↦ ?_
    obtain ⟨_, huae⟩ := mem_admissibleCore_iff.mp hu
    obtain ⟨_, hvae⟩ := mem_admissibleCore_iff.mp hv
    let N := {x : X | u x ∉ admissibleSet π τ x} ∪ {x : X | v x ∉ admissibleSet π τ x}
    have hN_null : P N = 0 :=
      measure_union_null (ae_iff.mp huae) (ae_iff.mp hvae)
    have hN_real : P.real N = 0 := by rw [Measure.real_def, hN_null, ENNReal.toReal_zero]
    have hsub : {x : X | u x ≠ v x} \ N ⊆ {x : X | 2 ≤ (admissibleSet π τ x).card} := by
      rintro x ⟨huv, hxN⟩
      rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_not, not_not] at hxN
      exact Finset.one_lt_card.mpr ⟨u x, hxN.1, v x, hxN.2, huv⟩
    have hsdiff : P.real {x : X | u x ≠ v x} ≤ P.real ({x : X | u x ≠ v x} \ N) := by
      have hle := measureReal_sub_le_diff P {x : X | u x ≠ v x} N
      linarith
    rw [disagreement_def, overlapMass_def]
    exact hsdiff.trans (measureReal_mono hsub)
  · obtain ⟨hp, hm⟩ := maximalSpread_mem_core P hπ hne
    rw [← (disagreement_maximalSpread_eq P π τ).2]
    exact disagreement_le_classDiameter P hp hm

/-- **Model-admissible diameter bracket**: under `IsAdmissibilityMeasurable π` and
`IsAdmissibleNonemptyAE P π τ`, for every $\zeta > 0$,
$D^\star_\tau \le \mathrm{diam}_{\tau,\zeta}(P) \le D^\star_\tau + 2\zeta$. -/
theorem admissibilityDiameter_bracket {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ) :
    overlapMass P π τ ≤ admissibilityDiameter P π τ ζ ∧
      admissibilityDiameter P π τ ζ ≤ overlapMass P π τ + 2 * ζ := by
  have hcore := classDiameter_admissibleCore_eq P hπ hne
  refine ⟨?_, ?_⟩
  · rw [← hcore, admissibilityDiameter_def]
    exact classDiameter_mono P (admissibleCore_subset_admissibilityClass P hπ τ hζ)
  · rw [admissibilityDiameter_def]
    refine classDiameter_le P (by linarith [overlapMass_nonneg P π τ]) fun u hu v hv ↦ ?_
    obtain ⟨u₀, hu₀, du⟩ := exists_admissibleCore_disagreement_lt P hπ hne hu
    obtain ⟨v₀, hv₀, dv⟩ := exists_admissibleCore_disagreement_lt P hπ hne hv
    have huv₀ : disagreement P u₀ v₀ ≤ overlapMass P π τ := by
      rw [← hcore]
      exact disagreement_le_classDiameter P hu₀ hv₀
    have htri1 : disagreement P u v ≤ disagreement P u u₀ + disagreement P u₀ v :=
      disagreement_triangle P u u₀ v
    have htri2 : disagreement P u₀ v ≤ disagreement P u₀ v₀ + disagreement P v₀ v :=
      disagreement_triangle P u₀ v₀ v
    rw [disagreement_comm P v₀ v] at htri2
    linarith

/-- **Upper bracket tightness**: if $P$ restricted to the singleton-admissible region
$S_1 = \{x : |A_\tau(x)| = 1\}$ is atomless and $P(S_1) \ge 2\zeta$, then
$\mathrm{diam}_{\tau,\zeta}(P) = D^\star_\tau + 2\zeta$. -/
theorem admissibilityDiameter_eq_upper_of_isAtomless {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (hY : 2 ≤ Fintype.card Y)
    (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hAtomless : IsAtomless (P.restrict {x : X | (admissibleSet π τ x).card = 1}))
    (hmass : 2 * ζ ≤ P.real {x : X | (admissibleSet π τ x).card = 1}) :
    admissibilityDiameter P π τ ζ = overlapMass P π τ + 2 * ζ := by
  classical
  have hneY : Nonempty Y := Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two hY)
  let linY : LinearOrder Y := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective
  refine le_antisymm (admissibilityDiameter_bracket P hπ hne hζ).2 ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' := min (ε / 3) (ζ / 2)
  have hε' : 0 < ε' := lt_min (by linarith) (by linarith)
  have hε'ζ : ε' < ζ := (min_le_right _ _).trans_lt (by linarith)
  have hsub : 0 < ζ - ε' := sub_pos.mpr hε'ζ
  have h2ε' : 2 * ε' ≤ ε := by linarith [min_le_left (ε / 3) (ζ / 2)]
  let S₁ : Set X := {x : X | (admissibleSet π τ x).card = 1}
  let BStar : Set X := {x : X | 2 ≤ (admissibleSet π τ x).card}
  have hS₁m : MeasurableSet S₁ := measurableSet_admissibleSet_prop hπ τ fun A ↦ A.card = 1
  have hBm : MeasurableSet BStar := measurableSet_admissibleSet_prop hπ τ fun A ↦ 2 ≤ A.card
  have hdisjSB : Disjoint S₁ BStar := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : (admissibleSet π τ x).card = 1 := hx1
    have h2 : 2 ≤ (admissibleSet π τ x).card := hx2
    omega
  have ht1_le : ENNReal.ofReal (ζ - ε') ≤ (P.restrict S₁) S₁ := by
    rw [Measure.restrict_apply hS₁m, Set.inter_self,
      ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P S₁)]
    change ζ - ε' ≤ P.real S₁
    linarith
  obtain ⟨T₁, hT₁m, hT₁S, hT₁eq⟩ :=
    IsAtomless.exists_subset_measure_eq (μ := P.restrict S₁) hS₁m ht1_le
  have hPT₁ : P T₁ = ENNReal.ofReal (ζ - ε') := by
    rwa [Measure.restrict_apply hT₁m, inter_eq_left.mpr hT₁S] at hT₁eq
  have hPT₁_real : P.real T₁ = ζ - ε' := by
    rw [Measure.real_def, hPT₁, ENNReal.toReal_ofReal hsub.le]
  have hSdiff_m : MeasurableSet (S₁ \ T₁) := hS₁m.diff hT₁m
  have hPT₁_le_S₁ : P T₁ ≤ P S₁ := measure_mono hT₁S
  have hPSdiff_real : P.real (S₁ \ T₁) = P.real S₁ - P.real T₁ := by
    rw [Measure.real_def, Measure.real_def, Measure.real_def,
      measure_sdiff hT₁S hT₁m.nullMeasurableSet (measure_ne_top P T₁),
      ENNReal.toReal_sub_of_le hPT₁_le_S₁ (measure_ne_top P S₁)]
  have ht2_le : ENNReal.ofReal (ζ - ε') ≤ (P.restrict S₁) (S₁ \ T₁) := by
    rw [Measure.restrict_apply hSdiff_m, inter_eq_left.mpr Set.sdiff_subset,
      ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P (S₁ \ T₁))]
    change ζ - ε' ≤ P.real (S₁ \ T₁)
    linarith
  obtain ⟨T₂, hT₂m, hT₂Sdiff, hT₂eq⟩ :=
    IsAtomless.exists_subset_measure_eq (μ := P.restrict S₁) hSdiff_m ht2_le
  have hT₂S : T₂ ⊆ S₁ := hT₂Sdiff.trans Set.sdiff_subset
  have hPT₂ : P T₂ = ENNReal.ofReal (ζ - ε') := by
    rwa [Measure.restrict_apply hT₂m, inter_eq_left.mpr hT₂S] at hT₂eq
  have hPT₂_real : P.real T₂ = ζ - ε' := by
    rw [Measure.real_def, hPT₂, ENNReal.toReal_ofReal hsub.le]
  have hdisj12 : Disjoint T₁ T₂ :=
    disjoint_sdiff_self_right.mono_right hT₂Sdiff
  have hdisjB1 : Disjoint BStar T₁ := hdisjSB.symm.mono_right hT₁S
  have hdisjB2 : Disjoint BStar T₂ := hdisjSB.symm.mono_right hT₂S
  have huniv_nt : (Finset.univ : Finset Y).Nontrivial :=
    Finset.one_lt_card.mp (by simpa using lt_of_lt_of_le Nat.one_lt_two hY)
  let altLabel : Y → Y := fun y ↦
    (Finset.univ.erase y).min' ((Finset.erase_nonempty (Finset.mem_univ y)).mpr huniv_nt)
  have halt_ne : ∀ y : Y, altLabel y ≠ y :=
    fun y ↦ Finset.ne_of_mem_erase (Finset.min'_mem _ _)
  let fPlus := maximalSpreadPlus π τ
  let fMinus := maximalSpreadMinus π τ
  let f₁ : X → Y := fun x ↦ if x ∈ T₁ then altLabel (fPlus x) else fPlus x
  let f₂ : X → Y := fun x ↦ if x ∈ T₂ then altLabel (fMinus x) else fMinus x
  have hf₁m : Measurable f₁ :=
    Measurable.ite hT₁m
      ((Measurable.of_discrete (f := altLabel)).comp (measurable_maximalSpreadPlus hπ τ))
      (measurable_maximalSpreadPlus hπ τ)
  have hf₂m : Measurable f₂ :=
    Measurable.ite hT₂m
      ((Measurable.of_discrete (f := altLabel)).comp (measurable_maximalSpreadMinus hπ τ))
      (measurable_maximalSpreadMinus hπ τ)
  have hne_real : P.real {x : X | (admissibleSet π τ x).Nonempty} = 1 := by
    have hnull : P {x : X | ¬ (admissibleSet π τ x).Nonempty} = 0 := ae_iff.mp hne
    have hcomp_eq : {x : X | (admissibleSet π τ x).Nonempty}ᶜ =
        {x : X | ¬ (admissibleSet π τ x).Nonempty} := rfl
    have hadd := measureReal_add_measureReal_compl
      (measurableSet_admissibleSet_prop hπ τ Finset.Nonempty) (μ := P)
    rw [hcomp_eq, Measure.real_def P {x : X | ¬ (admissibleSet π τ x).Nonempty}, hnull,
      ENNReal.toReal_zero, add_zero, probReal_univ] at hadd
    exact hadd
  have hf₁_mem : f₁ ∈ admissibilityClass P π τ ζ := by
    refine ⟨hf₁m, ?_⟩
    let E := {x : X | (admissibleSet π τ x).Nonempty} \ T₁
    have hEsub : E ⊆ {x : X | f₁ x ∈ admissibleSet π τ x} := by
      rintro x ⟨hxne, hxT₁⟩
      change (if x ∈ T₁ then altLabel (fPlus x) else fPlus x) ∈ admissibleSet π τ x
      rw [ite_eq_right hxT₁]
      exact maximalSpreadPlus_mem_admissibleSet π τ hxne
    have hE_ge : P.real {x : X | (admissibleSet π τ x).Nonempty} - P.real T₁ ≤ P.real E :=
      measureReal_sub_le_diff P _ T₁
    have hcov_ge : P.real E ≤ P.real {x : X | f₁ x ∈ admissibleSet π τ x} :=
      measureReal_mono hEsub
    linarith
  have hf₂_mem : f₂ ∈ admissibilityClass P π τ ζ := by
    refine ⟨hf₂m, ?_⟩
    let E := {x : X | (admissibleSet π τ x).Nonempty} \ T₂
    have hEsub : E ⊆ {x : X | f₂ x ∈ admissibleSet π τ x} := by
      rintro x ⟨hxne, hxT₂⟩
      change (if x ∈ T₂ then altLabel (fMinus x) else fMinus x) ∈ admissibleSet π τ x
      rw [ite_eq_right hxT₂]
      exact maximalSpreadMinus_mem_admissibleSet π τ hxne
    have hE_ge : P.real {x : X | (admissibleSet π τ x).Nonempty} - P.real T₂ ≤ P.real E :=
      measureReal_sub_le_diff P _ T₂
    have hcov_ge : P.real E ≤ P.real {x : X | f₂ x ∈ admissibleSet π τ x} :=
      measureReal_mono hEsub
    linarith
  have hdisjB12 : Disjoint (BStar ∪ T₁) T₂ :=
    disjoint_union_left.mpr ⟨hdisjB2, hdisj12⟩
  have hunion_sub : BStar ∪ T₁ ∪ T₂ ⊆ {x : X | f₁ x ≠ f₂ x} := by
    intro x hx
    rcases hx with (hxB | hx1) | hx2
    · have hxT₁ : x ∉ T₁ := Set.disjoint_left.mp hdisjB1 hxB
      have hxT₂ : x ∉ T₂ := Set.disjoint_left.mp hdisjB2 hxB
      change (if x ∈ T₁ then altLabel (fPlus x) else fPlus x) ≠
        (if x ∈ T₂ then altLabel (fMinus x) else fMinus x)
      rw [ite_eq_right hxT₁, ite_eq_right hxT₂]
      exact (maximalSpreadPlus_ne_maximalSpreadMinus_iff π τ x).mpr hxB
    · have hxT₂ : x ∉ T₂ := Set.disjoint_left.mp hdisj12 hx1
      have hxS₁ : x ∈ S₁ := hT₁S hx1
      have heq_pm : fPlus x = fMinus x := by
        by_contra hne_pm
        have h2 : 2 ≤ (admissibleSet π τ x).card :=
          (maximalSpreadPlus_ne_maximalSpreadMinus_iff π τ x).mp hne_pm
        have h1 : (admissibleSet π τ x).card = 1 := hxS₁
        omega
      change (if x ∈ T₁ then altLabel (fPlus x) else fPlus x) ≠
        (if x ∈ T₂ then altLabel (fMinus x) else fMinus x)
      rw [ite_eq_left hx1, ite_eq_right hxT₂, ← heq_pm]
      exact halt_ne (fPlus x)
    · have hxT₁ : x ∉ T₁ := Set.disjoint_right.mp hdisj12 hx2
      have hxS₁ : x ∈ S₁ := hT₂S hx2
      have heq_pm : fPlus x = fMinus x := by
        by_contra hne_pm
        have h2 : 2 ≤ (admissibleSet π τ x).card :=
          (maximalSpreadPlus_ne_maximalSpreadMinus_iff π τ x).mp hne_pm
        have h1 : (admissibleSet π τ x).card = 1 := hxS₁
        omega
      change (if x ∈ T₁ then altLabel (fPlus x) else fPlus x) ≠
        (if x ∈ T₂ then altLabel (fMinus x) else fMinus x)
      rw [ite_eq_right hxT₁, ite_eq_left hx2, heq_pm]
      exact (halt_ne (fMinus x)).symm
  have hunion_eq : P.real (BStar ∪ T₁ ∪ T₂) = P.real BStar + P.real T₁ + P.real T₂ := by
    rw [measureReal_union hdisjB12 hT₂m, measureReal_union hdisjB1 hT₁m]
  have hdis_ge : overlapMass P π τ + 2 * (ζ - ε') ≤ disagreement P f₁ f₂ := by
    rw [overlapMass_def, disagreement_def]
    change P.real BStar + 2 * (ζ - ε') ≤ P.real {x : X | f₁ x ≠ f₂ x}
    linarith [measureReal_mono hunion_sub (measure_ne_top P {x : X | f₁ x ≠ f₂ x})]
  have hdiam_ge : disagreement P f₁ f₂ ≤ admissibilityDiameter P π τ ζ := by
    rw [admissibilityDiameter_def]
    exact disagreement_le_classDiameter P hf₁_mem hf₂_mem
  linarith

/-- **Lower bracket tightness**: if $P$ is purely atomic and every $P$-atom has probability at
least $\zeta > 0$, then $\mathrm{diam}_{\tau,\zeta}(P) = D^\star_\tau$. -/
theorem admissibilityDiameter_eq_lower_of_isPurelyAtomic {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P] [IsPurelyAtomic P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hAtom : ∀ A : Set X, P.IsAtom A → ζ ≤ P.real A) :
    admissibilityDiameter P π τ ζ = overlapMass P π τ := by
  have hclass_eq : admissibilityClass P π τ ζ = admissibleCore P π τ := by
    refine le_antisymm ?_ (admissibleCore_subset_admissibilityClass P hπ τ hζ)
    intro f hf
    obtain ⟨hfm, hcov⟩ := mem_admissibilityClass_iff.mp hf
    refine ⟨hfm, ?_⟩
    let N : Set X := {x : X | f x ∉ admissibleSet π τ x}
    have hSm : MeasurableSet {x : X | f x ∈ admissibleSet π τ x} :=
      measurableSet_mem_admissibleSet_comp hπ τ hfm
    have hNm : MeasurableSet N := hSm.compl
    have hadd := measureReal_add_measureReal_compl hSm (μ := P)
    rw [probReal_univ] at hadd
    have hN_lt : P.real N < ζ := by
      change P.real {x : X | f x ∈ admissibleSet π τ x}ᶜ < ζ
      linarith
    have hPzero : P N = 0 := by
      by_contra hne0
      obtain ⟨B, hBN, hBatom⟩ := IsPurelyAtomic.exists_isAtom_subset hNm (pos_iff_ne_zero.mpr hne0)
      have hB_ge : ζ ≤ P.real B := hAtom B hBatom
      have hB_le : P.real B ≤ P.real N := measureReal_mono hBN
      linarith
    exact ae_iff.mpr hPzero
  rw [admissibilityDiameter_def, hclass_eq, classDiameter_admissibleCore_eq P hπ hne]

end RepresentationAndTightness

end Papers.arxiv_2607_08961

end
