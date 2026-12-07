module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Petkus, "MultiTable: A Faster Hash
   Table at any Physical Load Factor up to and Including One", arXiv:2609.39233 (v1),
   https://arxiv.org/abs/2609.39233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Bucket Occupancy, Collision Counts, and Improved Multicollision Bound

Formalizes single-level random-oracle bucket placement, Proposition 1,
the binomial occupancy CDF, Lemma 1, the companion
count identity, and Appendix C Proposition 5
of Maksym Petkus, *MultiTable: A Faster Hash Table at any Physical Load Factor up to and Including
One* (`arXiv:2609.39233v1`).

## Main declarations

- `posPart`, `invProb`, `uniformSimplex`
- `IsUniformHashFamily`, `CanonicalSingleLevelSpace`, `canonicalSingleLevelMeasure`,
  `isUniformHashFamily_canonical`, `isUniformHashFamily_canonical_restrict`,
  `IsUniformHashFamily.map_eq_canonical`, `IsUniformHashFamily.restrict_finset`
- `bucketOccupancy`, `hasLaw_bucketOccupancy_multinomial`, `hasLaw_bucketOccupancy_binomial`,
  `binomOccupancyCdf`, `binomOccupancyTail`, `binomOccupancyCdf_eq_sum`, `integral_count_ge_eq`,
  `integral_count_ge_eq_companion`, `integral_count_le_eq`
- `multicollisionEvent`, `integral_choose_binomial_eq`, `multicollisionEvent_subset_chain`

## Source correspondence

- `Multitable.tex` (`arXiv:2609.39233v1`):
  - : `posPart`, `invProb`, `uniformSimplex`, `IsUniformHashFamily`,
    `bucketOccupancy`.
  - : `integral_count_ge_eq_companion`.
  - , :
    `hasLaw_bucketOccupancy_multinomial`, `hasLaw_bucketOccupancy_binomial`.
  - : `binomOccupancyCdf`, `binomOccupancyTail`, `binomOccupancyCdf_eq_sum`,
    `binomOccupancyTail_eq_one_sub_cdf`.
  - , , : `integral_count_ge_eq`,
    `integral_count_le_eq`.
  - , , ,
    : `multicollisionEvent`, `integral_choose_binomial_eq`,
    `multicollisionEvent_subset_chain`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39233

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval

private lemma probReal_le_one' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (A : Set α) : μ.real A ≤ 1 :=
  (measureReal_mono (Set.subset_univ A)).trans (by simp [measureReal_def])

/-! ### 1. Positive Part and Uniform Probability Parameters -/

/-- Positive part $(x)_+ := \max(x, 0)$ of a real number. -/
def posPart (x : ℝ) : ℝ := max x 0
theorem posPart_def (x : ℝ) : posPart x = max x 0 := (rfl)
@[simp] theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0
theorem le_posPart_self (x : ℝ) : x ≤ posPart x := le_max_left x 0
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx
@[simp] theorem posPart_zero : posPart 0 = 0 := max_self 0

@[simp]
theorem posPart_sub_natCast (a b : ℕ) : posPart ((a : ℝ) - (b : ℝ)) = ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [posPart_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), Nat.cast_sub h]
  · have hle : (a : ℝ) - (b : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr (Nat.le_of_not_ge h))
    rw [posPart_of_nonpos hle, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), Nat.cast_zero]

/-- Uniform per-bucket probability $1/n \in [0, 1]$ for $n \ge 1$ (and $0$ at $n = 0$). -/
def invProb (n : ℕ) : unitInterval :=
  if hn : 1 ≤ n then
    ⟨(n : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg n), inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩
  else 0

theorem invProb_def (n : ℕ) : invProb n = if hn : 1 ≤ n then
    ⟨(n : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg n), inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩
    else 0 := (rfl)

/-- For $n \ge 1$, `invProb n` coerces to $(n : \mathbb{R})^{-1}$. -/
theorem coe_invProb {n : ℕ} (hn : 1 ≤ n) : (invProb n : ℝ) = (n : ℝ)⁻¹ := by
  rw [invProb_def]; simp [hn]

@[simp] theorem invProb_zero : invProb 0 = 0 := by rw [invProb_def]; simp
@[simp] theorem invProb_one : invProb 1 = 1 := by ext; rw [coe_invProb (le_refl 1)]; simp

/-- The uniform probability vector $(1/n, \dots, 1/n)$ on `Fin n` for $n \neq 0$. -/
def uniformSimplex (n : ℕ) [NeZero n] : StdSimplex ℝ≥0 (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ (n : ℝ≥0)⁻¹
  nonneg _ := bot_le
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simp [NeZero.ne n]

@[simp]
theorem uniformSimplex_weights (n : ℕ) [NeZero n] (b : Fin n) :
    (uniformSimplex n).weights b = (n : ℝ≥0)⁻¹ := by
  change (Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ (n : ℝ≥0)⁻¹) b = (n : ℝ≥0)⁻¹; simp

@[simp]
theorem uniformSimplex_multinomialCellProbability (n : ℕ) [NeZero n] (b : Fin n) :
    (uniformSimplex n).multinomialCellProbability b = invProb n := by
  ext; rw [StdSimplex.coe_multinomialCellProbability, uniformSimplex_weights,
    coe_invProb (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)), NNReal.coe_inv, NNReal.coe_natCast]

/-! ### 2. Single-Level Random-Oracle Placement and Canonical Product Realization -/

/-- Random-oracle placement of $q$ keys independently and uniformly into $n \ge 1$ buckets. -/
def IsUniformHashFamily {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ}
    (h : Fin q → Ω → Fin n) (P : Measure Ω) : Prop :=
  1 ≤ n ∧ IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun h P ∧
    (∀ j : Fin q, AEMeasurable (h j) P) ∧
    (∀ (j : Fin q) (b : Fin n), P.real {ω | h j ω = b} = (n : ℝ)⁻¹)

theorem isUniformHashFamily_def {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ}
    (h : Fin q → Ω → Fin n) (P : Measure Ω) :
    IsUniformHashFamily h P = (1 ≤ n ∧ IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun h P ∧
      (∀ j : Fin q, AEMeasurable (h j) P) ∧
      (∀ (j : Fin q) (b : Fin n), P.real {ω | h j ω = b} = (n : ℝ)⁻¹)) := (rfl)

theorem isUniformHashFamily_iff {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ}
    (h : Fin q → Ω → Fin n) (P : Measure Ω) :
    IsUniformHashFamily h P ↔ 1 ≤ n ∧ IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun h P ∧
      (∀ j : Fin q, AEMeasurable (h j) P) ∧
      (∀ (j : Fin q) (b : Fin n), P.real {ω | h j ω = b} = (n : ℝ)⁻¹) := Iff.rfl

namespace IsUniformHashFamily

variable {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ} {h : Fin q → Ω → Fin n} {P : Measure Ω}

theorem one_le (hh : IsUniformHashFamily h P) : 1 ≤ n := hh.1
theorem neZero (hh : IsUniformHashFamily h P) : NeZero n := ⟨Nat.ne_of_gt hh.one_le⟩
theorem isProbabilityMeasure (hh : IsUniformHashFamily h P) : IsProbabilityMeasure P := hh.2.1
theorem iIndepFun (hh : IsUniformHashFamily h P) : ProbabilityTheory.iIndepFun h P := hh.2.2.1
theorem aemeasurable (hh : IsUniformHashFamily h P) (j : Fin q) : AEMeasurable (h j) P :=
  hh.2.2.2.1 j
theorem measureReal_eq (hh : IsUniformHashFamily h P) (j : Fin q) (b : Fin n) :
    P.real {ω | h j ω = b} = (n : ℝ)⁻¹ := hh.2.2.2.2 j b

/-- Each coordinate $h_j$ of a uniform hash family has the uniform categorical law on `Fin n`. -/
theorem hasLaw_categorical [NeZero n] (hh : IsUniformHashFamily h P) (j : Fin q) :
    HasLaw (h j) (categoricalMeasure (uniformSimplex n)) P := by
  have : IsProbabilityMeasure P := hh.isProbabilityMeasure
  refine ⟨hh.aemeasurable j, Measure.ext_of_singleton fun b ↦ ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def,
    map_measureReal_apply_of_aemeasurable (hh.aemeasurable j) (MeasurableSet.singleton b),
    categoricalMeasure_real_singleton, uniformSimplex_weights, NNReal.coe_inv, NNReal.coe_natCast]
  exact hh.measureReal_eq j b

/-- Restricting along any injective reindexing preserves uniformity and mutual independence. -/
theorem comp_injective {r : ℕ} {f : Fin r → Fin q} (hh : IsUniformHashFamily h P)
    (hf : Function.Injective f) : IsUniformHashFamily (fun j ω ↦ h (f j) ω) P :=
  ⟨hh.one_le, hh.isProbabilityMeasure, hh.iIndepFun.precomp hf,
    fun j ↦ hh.aemeasurable (f j), fun j b ↦ hh.measureReal_eq (f j) b⟩

/-- Restricting a uniform hash family to any subset $S \subseteq \mathrm{Fin}\,q$ via an
enumeration $e : \mathrm{Fin}\,|S| \simeq S$ yields a uniform hash family on $|S|$ keys. -/
theorem restrict_finset (hh : IsUniformHashFamily h P) (S : Finset (Fin q)) (e : Fin S.card ≃ S) :
    IsUniformHashFamily (fun j ω ↦ h (e j).1 ω) P :=
  hh.comp_injective (Subtype.val_injective.comp e.injective)

end IsUniformHashFamily

/-- Characterization of `IsUniformHashFamily` via coordinatewise `HasLaw` against
`categoricalMeasure (uniformSimplex n)`. -/
theorem isUniformHashFamily_iff_hasLaw_categorical {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ}
    [NeZero n] (h : Fin q → Ω → Fin n) (P : Measure Ω) :
    IsUniformHashFamily h P ↔ IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun h P ∧
      ∀ j : Fin q, HasLaw (h j) (categoricalMeasure (uniformSimplex n)) P := by
  refine ⟨fun hh ↦ ⟨hh.isProbabilityMeasure, hh.iIndepFun, hh.hasLaw_categorical⟩, ?_⟩
  rintro ⟨hP, hind, hlaw⟩
  refine (isUniformHashFamily_iff h P).mpr
    ⟨Nat.one_le_iff_ne_zero.mpr (NeZero.ne n), hP, hind,
      fun j ↦ (hlaw j).aemeasurable, fun j b ↦ ?_⟩
  simpa [categoricalMeasure_real_singleton] using
    (hlaw j).measureReal_eq (p := (· = b)) (MeasurableSet.singleton b)

/-- Canonical sample space `Fin q → Fin n` of single-level bucket placements. -/
abbrev CanonicalSingleLevelSpace (q n : ℕ) : Type := Fin q → Fin n

/-- Canonical product probability measure on `Fin q → Fin n` when $1 \le n$ (and $0$ at $n = 0$). -/
def canonicalSingleLevelMeasure (q n : ℕ) : Measure (CanonicalSingleLevelSpace q n) :=
  if hn : 1 ≤ n then
    let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    Measure.pi fun _ : Fin q ↦ categoricalMeasure (uniformSimplex n)
  else 0

theorem canonicalSingleLevelMeasure_def (q n : ℕ) :
    canonicalSingleLevelMeasure q n = if hn : 1 ≤ n then
      let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
      Measure.pi fun _ : Fin q ↦ categoricalMeasure (uniformSimplex n) else 0 := (rfl)

theorem canonicalSingleLevelMeasure_of_neZero (q n : ℕ) [NeZero n] :
    canonicalSingleLevelMeasure q n =
      Measure.pi fun _ : Fin q ↦ categoricalMeasure (uniformSimplex n) := by
  simp only [canonicalSingleLevelMeasure_def, Nat.one_le_iff_ne_zero.mpr (NeZero.ne n), ↓reduceDIte]

theorem isProbabilityMeasure_canonicalSingleLevelMeasure (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (canonicalSingleLevelMeasure q n) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩; rw [canonicalSingleLevelMeasure_of_neZero]; infer_instance

instance instIsProbabilityMeasureCanonicalSingleLevel (q n : ℕ) [NeZero n] :
    IsProbabilityMeasure (canonicalSingleLevelMeasure q n) :=
  isProbabilityMeasure_canonicalSingleLevelMeasure q (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))

/-- Coordinate projections on `CanonicalSingleLevelSpace q n` form a uniform hash family. -/
theorem isUniformHashFamily_canonical (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsUniformHashFamily (fun (j : Fin q) (x : CanonicalSingleLevelSpace q n) ↦ x j)
      (canonicalSingleLevelMeasure q n) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [isUniformHashFamily_iff_hasLaw_categorical, canonicalSingleLevelMeasure_of_neZero]
  refine ⟨inferInstance, ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id), fun j ↦ ?_⟩
  simpa using (MeasureTheory.measurePreserving_eval
    (fun _ : Fin q ↦ categoricalMeasure (uniformSimplex n)) j).hasLaw

/-- Subset restriction of `canonicalSingleLevelMeasure q n` along `e : Fin S.card ≃ S`. -/
theorem isUniformHashFamily_canonical_restrict {q n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin q))
    (e : Fin S.card ≃ S) :
    IsUniformHashFamily (fun (j : Fin S.card) (x : CanonicalSingleLevelSpace q n) ↦ x (e j).1)
      (canonicalSingleLevelMeasure q n) :=
  (isUniformHashFamily_canonical q hn).restrict_finset S e

/-- The joint placement tuple `ω ↦ (fun j ↦ h j ω)` under `IsUniformHashFamily h P` pushes `P`
forward to `canonicalSingleLevelMeasure q n`. -/
theorem IsUniformHashFamily.map_eq_canonical {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P) :
    P.map (fun ω j ↦ h j ω) = canonicalSingleLevelMeasure q n := by
  let _ : NeZero n := hh.neZero; have : IsProbabilityMeasure P := hh.isProbabilityMeasure
  rw [hh.iIndepFun.map_fun_eq_pi_map hh.aemeasurable, canonicalSingleLevelMeasure_of_neZero]
  congr; funext j; exact (hh.hasLaw_categorical j).map_eq

/-- `HasLaw` form of `IsUniformHashFamily.map_eq_canonical`. -/
theorem IsUniformHashFamily.hasLaw_canonical {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P) :
    HasLaw (fun ω j ↦ h j ω) (canonicalSingleLevelMeasure q n) P :=
  ⟨.of_eval hh.aemeasurable, hh.map_eq_canonical⟩

/-! ### 3. Bucket Occupancy, Binomial CDF, and Collision Counts -/

/-- Number of keys $X_b(\omega) = |\{j \in \mathrm{Fin}\,q : h_j(\omega) = b\}|$ landing in $b$. -/
def bucketOccupancy {Ω : Type*} {q n : ℕ} (h : Fin q → Ω → Fin n) (b : Fin n) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun j : Fin q ↦ h j ω = b).card

theorem bucketOccupancy_def {Ω : Type*} {q n : ℕ} (h : Fin q → Ω → Fin n) (b : Fin n) (ω : Ω) :
    bucketOccupancy h b ω = (Finset.univ.filter fun j : Fin q ↦ h j ω = b).card := (rfl)

/-- Bucket occupancy written as a sum of Bernoulli $\{0, 1\}$ indicators across keys. -/
theorem bucketOccupancy_eq_sum_ite {Ω : Type*} {q n : ℕ}
    (h : Fin q → Ω → Fin n) (b : Fin n) (ω : Ω) :
    bucketOccupancy h b ω = ∑ j : Fin q, if h j ω = b then 1 else 0 := by
  rw [bucketOccupancy_def, Finset.card_filter]

@[simp]
theorem sum_bucketOccupancy_eq {Ω : Type*} {q n : ℕ} (h : Fin q → Ω → Fin n) (ω : Ω) :
    ∑ b : Fin n, bucketOccupancy h b ω = q := by
  simp_rw [bucketOccupancy_def]
  simpa using (Finset.card_eq_sum_card_fiberwise
    (f := fun j : Fin q ↦ h j ω) (s := Finset.univ) (t := Finset.univ)
    (fun j _ ↦ Finset.mem_univ (h j ω))).symm

section SingleLevelOccupancy

variable {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ} {h : Fin q → Ω → Fin n} {P : Measure Ω}

theorem measurable_bucketOccupancy (hm : ∀ j : Fin q, Measurable (h j)) (b : Fin n) :
    Measurable (bucketOccupancy h b) :=
  (Measurable.of_discrete
    (f := fun x : Fin q → Fin n ↦ (Finset.univ.filter fun j ↦ x j = b).card)).comp
    (Measurable.of_eval hm)

theorem aemeasurable_bucketOccupancy (hm : ∀ j : Fin q, AEMeasurable (h j) P) (b : Fin n) :
    AEMeasurable (bucketOccupancy h b) P :=
  (Measurable.of_discrete
    (f := fun x : Fin q → Fin n ↦ (Finset.univ.filter fun j ↦ x j = b).card)).comp_aemeasurable
    (.of_eval hm)

/-- **Joint multinomial bucket occupancy law**: under independent uniform placement of $q$ keys
into $n \ge 1$ buckets, $(X_1, \dots, X_n)$ follows the multinomial distribution with $q$ trials
and uniform cell probabilities. -/
theorem hasLaw_bucketOccupancy_multinomial [NeZero n] (hh : IsUniformHashFamily h P) :
    HasLaw (fun ω b ↦ bucketOccupancy h b ω) (multinomialMeasure q (uniformSimplex n)) P := by
  simpa only [bucketOccupancy_def, Finset.card_univ, Fintype.card_fin] using
    hh.iIndepFun.hasLaw_card_filter_multinomialMeasure hh.hasLaw_categorical
      (Finset.univ : Finset (Fin q))

/-- **Marginal binomial bucket occupancy law**: under independent uniform placement of $q$ keys
into $n$ buckets, each bucket load $X_b$ has marginal distribution $\mathrm{Bin}(q, 1/n)$. -/
theorem hasLaw_bucketOccupancy_binomial (hh : IsUniformHashFamily h P) (b : Fin n) :
    HasLaw (bucketOccupancy h b) Bin(q, invProb n) P := by
  let _ : NeZero n := hh.neZero
  have heval : HasLaw (fun k : Fin n → ℕ ↦ k b) Bin(q, invProb n)
      (multinomialMeasure q (uniformSimplex n)) := by
    refine ⟨(measurable_pi_apply b).aemeasurable, ?_⟩
    simpa only [uniformSimplex_multinomialCellProbability] using
      map_eval_multinomialMeasure q (uniformSimplex n) b
  exact heval.comp (hasLaw_bucketOccupancy_multinomial hh)

end SingleLevelOccupancy

/-- Binomial occupancy CDF $F(k; q, 1/n) := \mathbb{P}[\mathrm{Bin}(q, 1/n) \le k]$. -/
def binomOccupancyCdf (k q n : ℕ) : ℝ := Bin(q, invProb n).real {m : ℕ | m ≤ k}
theorem binomOccupancyCdf_def (k q n : ℕ) :
    binomOccupancyCdf k q n = Bin(q, invProb n).real {m : ℕ | m ≤ k} := (rfl)

/-- Binomial occupancy upper tail $\mathbb{P}[\mathrm{Bin}(q, 1/n) \ge s]$. -/
def binomOccupancyTail (s q n : ℕ) : ℝ := Bin(q, invProb n).real {m : ℕ | s ≤ m}
theorem binomOccupancyTail_def (s q n : ℕ) :
    binomOccupancyTail s q n = Bin(q, invProb n).real {m : ℕ | s ≤ m} := (rfl)

/-- Explicit sum expansion of $F(k; q, 1/n)$ for $n \ge 1$. -/
theorem binomOccupancyCdf_eq_sum (k q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    binomOccupancyCdf k q n = ∑ j ∈ Finset.range (k + 1),
      (q.choose j : ℝ) * ((n : ℝ)⁻¹) ^ j * (1 - (n : ℝ)⁻¹) ^ (q - j) := by
  change Bin(q, invProb n).real (Set.Iic k) = _
  rw [ProbabilityTheory.binomial_real_Iic_eq_sum, coe_invProb hn]

/-- Complementary relation $\mathbb{P}[\mathrm{Bin}(q, 1/n) \ge s] = 1 - F(s - 1; q, 1/n)$
($s \ge 1$). -/
theorem binomOccupancyTail_eq_one_sub_cdf {s : ℕ} (hs : 1 ≤ s) (q n : ℕ) :
    binomOccupancyTail s q n = 1 - binomOccupancyCdf (s - 1) q n := by
  rw [binomOccupancyTail_def, binomOccupancyCdf_def]
  have hunion : {m : ℕ | m ≤ s - 1} ∪ {m : ℕ | s ≤ m} = Set.univ := by ext m; simp; omega
  have hdisj : Disjoint {m : ℕ | m ≤ s - 1} {m : ℕ | s ≤ m} := by
    rw [Set.disjoint_iff]; intro m hm; simp at hm; omega
  have hprob : Bin(q, invProb n).real ({m : ℕ | m ≤ s - 1} ∪ {m : ℕ | s ≤ m}) = 1 := by
    rw [hunion]; simp [measureReal_def]
  rw [measureReal_union hdisj MeasurableSet.of_discrete] at hprob; linarith

/-- Deterministic single-bucket occupancy CDF: for $n = 1$ and $1 \le s \le q$,
$F(s - 1; q, 1) = 0$. -/
theorem binomOccupancyCdf_one_eq_zero {s q : ℕ} (hs : 1 ≤ s) (hsq : s ≤ q) :
    binomOccupancyCdf (s - 1) q 1 = 0 := by
  rw [binomOccupancyCdf_eq_sum (s - 1) q (le_refl 1)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; simp [zero_pow (show q - j ≠ 0 by omega)]

@[simp]
theorem binomOccupancyTail_one_eq_one {s q : ℕ} (hs : 1 ≤ s) (hsq : s ≤ q) :
    binomOccupancyTail s q 1 = 1 := by
  rw [binomOccupancyTail_eq_one_sub_cdf hs q 1, binomOccupancyCdf_one_eq_zero hs hsq, sub_zero]

@[simp]
theorem binomOccupancyTail_zero_left (q n : ℕ) : binomOccupancyTail 0 q n = 1 := by
  simp [binomOccupancyTail_def, measureReal_def]

/-- When $q < s$, no bucket can receive $s$ keys out of $q$ trials, so the binomial tail is $0$. -/
theorem binomOccupancyTail_eq_zero_of_gt {s q : ℕ} (hsq : q < s) (n : ℕ) :
    binomOccupancyTail s q n = 0 := by
  have hae : ∀ᵐ m ∂Bin(q, invProb n), m < s := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(q, invProb n)))] with m hm
    change m ≤ q at hm; omega
  have hzero : Bin(q, invProb n) {m : ℕ | s ≤ m} = 0 := by simpa only [not_lt] using ae_iff.mp hae
  simp [binomOccupancyTail_def, measureReal_def, hzero]

theorem binomOccupancyCdf_nonneg (k q n : ℕ) : 0 ≤ binomOccupancyCdf k q n := measureReal_nonneg
theorem binomOccupancyCdf_le_one (k q n : ℕ) : binomOccupancyCdf k q n ≤ 1 := probReal_le_one' _ _
theorem binomOccupancyTail_nonneg (s q n : ℕ) : 0 ≤ binomOccupancyTail s q n := measureReal_nonneg
theorem binomOccupancyTail_le_one (s q n : ℕ) : binomOccupancyTail s q n ≤ 1 := probReal_le_one' _ _

section CollisionCounts

variable {Ω : Type*} [MeasurableSpace Ω] {q n s : ℕ} {h : Fin q → Ω → Fin n} {P : Measure Ω}

private lemma integral_ite_bucketOccupancy_eq (hh : IsUniformHashFamily h P)
    (p : ℕ → Prop) [DecidablePred p] (b : Fin n) :
    ∫ ω, (if p (bucketOccupancy h b ω) then (1 : ℝ) else 0) ∂P =
      Bin(q, invProb n).real {m : ℕ | p m} := by
  have hlaw := hasLaw_bucketOccupancy_binomial hh b
  let g : ℕ → ℝ := fun m ↦ if p m then 1 else 0
  have hmap : ∫ ω, g (bucketOccupancy h b ω) ∂P = ∫ m, g m ∂Bin(q, invProb n) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hind : g = ({m : ℕ | p m}).indicator (1 : ℕ → ℝ) := by ext m; simp [g, Set.indicator]
  rw [hmap, hind, integral_indicator_one MeasurableSet.of_discrete]

private lemma integrable_ite_bucketOccupancy (hh : IsUniformHashFamily h P)
    (p : ℕ → Prop) [DecidablePred p] (b : Fin n) :
    Integrable (fun ω ↦ if p (bucketOccupancy h b ω) then (1 : ℝ) else 0) P := by
  have hlaw := hasLaw_bucketOccupancy_binomial hh b
  let g : ℕ → ℝ := fun m ↦ if p m then 1 else 0
  have hg : Integrable g (P.map (bucketOccupancy h b)) := hlaw.map_eq ▸ integrable_binomial g
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hlaw.aemeasurable).mp hg

/-- **Expected overloaded bucket count**: under independent uniform placement of $q$ keys into $n$
buckets, for every $s \ge 1$,
$\mathbb{E}[\sum_b \mathbf{1}\{X_b \ge s\}] = n\,\mathbb{P}[\mathrm{Bin}(q, 1/n) \ge s]
= n(1 - F(s - 1; q, 1/n))$. -/
theorem integral_count_ge_eq (hh : IsUniformHashFamily h P) (hs : 1 ≤ s) :
    ∫ ω, (∑ b : Fin n, if s ≤ bucketOccupancy h b ω then (1 : ℝ) else 0) ∂P =
      (n : ℝ) * binomOccupancyTail s q n ∧
    ∫ ω, (∑ b : Fin n, if s ≤ bucketOccupancy h b ω then (1 : ℝ) else 0) ∂P =
      (n : ℝ) * (1 - binomOccupancyCdf (s - 1) q n) := by
  have htail : ∫ ω, (∑ b : Fin n, if s ≤ bucketOccupancy h b ω then (1 : ℝ) else 0) ∂P =
      (n : ℝ) * binomOccupancyTail s q n := by
    rw [integral_finsetSum Finset.univ (fun b _ ↦ integrable_ite_bucketOccupancy hh (s ≤ ·) b)]
    simp_rw [integral_ite_bucketOccupancy_eq hh (s ≤ ·), ← binomOccupancyTail_def]; simp
  exact ⟨htail, htail.trans (by rw [binomOccupancyTail_eq_one_sub_cdf hs])⟩

/-- Companion sum form of the expected number of buckets receiving at least $s$ keys ($s \ge 1$). -/
theorem integral_count_ge_eq_companion (hh : IsUniformHashFamily h P) (hs : 1 ≤ s) :
    ∫ ω, (∑ b : Fin n, if s ≤ bucketOccupancy h b ω then (1 : ℝ) else 0) ∂P =
      (n : ℝ) - ∑ j ∈ Finset.range s,
        (n : ℝ) * ((n : ℝ)⁻¹) ^ j * (q.choose j : ℝ) * (1 - (n : ℝ)⁻¹) ^ (q - j) := by
  rw [(integral_count_ge_eq hh hs).2, binomOccupancyCdf_eq_sum (s - 1) q hh.one_le,
    Nat.sub_add_cancel hs, mul_sub, mul_one, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Expected underfull bucket count**: under independent uniform placement of $q$ keys into $n$
buckets, for every $s \ge 1$,
$\mathbb{E}[\sum_b \mathbf{1}\{X_b \le s - 1\}] = n\,F(s - 1; q, 1/n)$. -/
theorem integral_count_le_eq (hh : IsUniformHashFamily h P) (_hs : 1 ≤ s) :
    ∫ ω, (∑ b : Fin n, if bucketOccupancy h b ω ≤ s - 1 then (1 : ℝ) else 0) ∂P =
      (n : ℝ) * binomOccupancyCdf (s - 1) q n := by
  rw [integral_finsetSum Finset.univ (fun b _ ↦ integrable_ite_bucketOccupancy hh (· ≤ s - 1) b)]
  simp_rw [integral_ite_bucketOccupancy_eq hh (· ≤ s - 1), ← binomOccupancyCdf_def]; simp

end CollisionCounts

/-! ### 4. Appendix C: Improved Multicollision Bound -/

/-- The $s$-multicollision event $E_s := \{\omega : \exists b,\; X_b(\omega) \ge s\}$. -/
def multicollisionEvent {Ω : Type*} {q n : ℕ} (h : Fin q → Ω → Fin n) (s : ℕ) : Set Ω :=
  {ω | ∃ b : Fin n, s ≤ bucketOccupancy h b ω}

theorem multicollisionEvent_def {Ω : Type*} {q n : ℕ} (h : Fin q → Ω → Fin n) (s : ℕ) :
    multicollisionEvent h s = {ω | ∃ b : Fin n, s ≤ bucketOccupancy h b ω} := (rfl)

@[simp]
theorem mem_multicollisionEvent {Ω : Type*} {q n : ℕ} {h : Fin q → Ω → Fin n} {s : ℕ} {ω : Ω} :
    ω ∈ multicollisionEvent h s ↔ ∃ b : Fin n, s ≤ bucketOccupancy h b ω := Iff.rfl

/-- **Binomial factorial-moment identity**: for $1 \le n$ and $s \le q$,
$\mathbb{E}_{X \sim \mathrm{Bin}(q, 1/n)}\bigl[\binom{X}{s}\bigr] = \binom{q}{s} n^{-s}$. -/
theorem integral_choose_binomial_eq {q n s : ℕ} (hn : 1 ≤ n) (hsq : s ≤ q) :
    ∫ m : ℕ, (m.choose s : ℝ) ∂Bin(q, invProb n) = (q.choose s : ℝ) * ((n : ℝ) ^ s)⁻¹ := by
  let p : ℝ := (n : ℝ)⁻¹
  rw [integral_binomial, ← Nat.range_succ_eq_Iic, coe_invProb hn]; simp only [smul_eq_mul]
  rw [show q + 1 = s + (q - s + 1) by omega, Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range s,
      (q.choose x : ℝ) * p ^ x * (1 - p) ^ (q - x) * (x.choose s : ℝ) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hx)]
  rw [hzero, zero_add]
  calc
    ∑ y ∈ Finset.range (q - s + 1),
        (q.choose (s + y) : ℝ) * p ^ (s + y) * (1 - p) ^ (q - (s + y)) * ((s + y).choose s : ℝ)
      = (q.choose s : ℝ) * p ^ s * ∑ y ∈ Finset.range (q - s + 1),
          ((q - s).choose y : ℝ) * p ^ y * (1 - p) ^ (q - s - y) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hcmul : (q.choose (s + y) : ℝ) * ((s + y).choose s : ℝ) =
            (q.choose s : ℝ) * ((q - s).choose y : ℝ) := by
          have hnat := Nat.choose_mul (n := q) (k := s + y) (s := s) (Nat.le_add_right s y)
          rw [Nat.add_sub_cancel_left] at hnat; exact_mod_cast hnat
        rw [pow_add, show q - (s + y) = q - s - y by omega]
        linear_combination (p ^ s * p ^ y * (1 - p) ^ (q - s - y)) * hcmul
    _ = (q.choose s : ℝ) * p ^ s * (p + (1 - p)) ^ (q - s) := by
        congr 1; simpa only [Nat.cast_choose, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
          using (add_pow p (1 - p) (q - s)).symm
    _ = (q.choose s : ℝ) * ((n : ℝ) ^ s)⁻¹ := by rw [add_sub_cancel, one_pow, mul_one, inv_pow]

/-- **Improved multicollision bound**: for $1 \le s \le q$ and any uniform hash family into
$n \ge 1$ buckets,
$\mathbb{P}[E_s] \le n\,\mathbb{P}[\mathrm{Bin}(q, 1/n) \ge s] \le \binom{q}{s} n^{1 - s}$. -/
theorem multicollisionEvent_subset_chain {Ω : Type*} [MeasurableSpace Ω] {q n s : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P)
    (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    P.real (multicollisionEvent h s) ≤ (n : ℝ) * binomOccupancyTail s q n ∧
      (n : ℝ) * binomOccupancyTail s q n ≤ (q.choose s : ℝ) * (n : ℝ) ^ (1 - (s : ℤ)) := by
  constructor
  · let hc : Fin q → CanonicalSingleLevelSpace q n → Fin n := fun j x ↦ x j
    have hhc := isUniformHashFamily_canonical q hh.one_le
    let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure q n) := hhc.isProbabilityMeasure
    have hpre : P.real (multicollisionEvent h s) =
        (canonicalSingleLevelMeasure q n).real (multicollisionEvent hc s) :=
      hh.hasLaw_canonical.measureReal_eq
        (p := (· ∈ multicollisionEvent hc s)) MeasurableSet.of_discrete
    rw [hpre]
    let Ns : CanonicalSingleLevelSpace q n → ℝ :=
      fun x ↦ ∑ b : Fin n, if s ≤ bucketOccupancy hc b x then (1 : ℝ) else 0
    have hpt : ∀ x, (multicollisionEvent hc s).indicator
        (1 : CanonicalSingleLevelSpace q n → ℝ) x ≤ Ns x := fun x ↦ by
      by_cases hx : x ∈ multicollisionEvent hc s
      · rw [Set.indicator_of_mem hx, Pi.one_apply]; rcases hx with ⟨b₀, hb₀⟩
        have hle := Finset.single_le_sum
          (f := fun b : Fin n ↦ if s ≤ bucketOccupancy hc b x then (1 : ℝ) else 0)
          (fun _ _ ↦ by positivity) (Finset.mem_univ b₀)
        simp only [hb₀, ↓reduceIte] at hle; exact hle
      · rw [Set.indicator_of_notMem hx]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    exact (integral_indicator_one MeasurableSet.of_discrete).symm.trans_le
      ((integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq
        (integral_count_ge_eq hhc hs1).1)
  · have htail_le : binomOccupancyTail s q n ≤ ∫ m : ℕ, (m.choose s : ℝ) ∂Bin(q, invProb n) := by
      rw [binomOccupancyTail_def, ← integral_indicator_one MeasurableSet.of_discrete]
      refine integral_mono (integrable_binomial _) (integrable_binomial _) fun m ↦ ?_
      by_cases hm : s ≤ m
      · rw [Set.indicator_of_mem hm, Pi.one_apply]; exact_mod_cast Nat.choose_pos hm
      · rw [Set.indicator_of_notMem hm]; exact Nat.cast_nonneg _
    rw [integral_choose_binomial_eq hh.one_le hsq] at htail_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hh.one_le
    calc (n : ℝ) * binomOccupancyTail s q n
      _ ≤ (n : ℝ) * ((q.choose s : ℝ) * ((n : ℝ) ^ s)⁻¹) :=
          mul_le_mul_of_nonneg_left htail_le hn_pos.le
      _ = (q.choose s : ℝ) * ((n : ℝ) / (n : ℝ) ^ s) := by ring
      _ = (q.choose s : ℝ) * (n : ℝ) ^ (1 - (s : ℤ)) := by
          rw [zpow_sub₀ hn_pos.ne' 1 (s : ℤ), zpow_one, zpow_natCast]


end Papers.arxiv_2609_39233

end
