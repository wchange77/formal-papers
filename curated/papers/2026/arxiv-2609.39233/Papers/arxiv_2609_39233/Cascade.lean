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

public import Papers.arxiv_2609_39233.Occupancy

import Mathlib.Data.Finset.Max

/-!
# Multilevel Hash Table Cascade Dynamics

Formalizes the multilevel random-oracle table model (, `Model [Multilevel
table]`, ) of Maksym Petkus, *MultiTable: A Faster Hash Table at any
Physical Load Factor up to and Including One* (`arXiv:2609.39233v1`): multi-level random-oracle hash
families, canonical finite product realizations, deterministic single-bucket and single-level
storage/overflow splittings, and multi-level incoming, stored, overflow, saturation, and terminal
overflow predicates.

## Main declarations

- `IsRandomOracleHash`, `CanonicalCascadeSpace`, `canonicalCascadeMeasure`,
  `isRandomOracleHash_canonical`, `IsRandomOracleHash.map_eq_canonical`
- `bucketStoredKeys`, `bucketCascadedKeys`, `stepStoredKeys`, `stepCascadedKeys`
- `cascadeIncoming`, `levelBucketLoad`, `levelStoredKeys`, `levelStoredCount`, `levelOverflow`,
  `IsLevelSaturated`, `AllLevelsSaturated`, `TerminalOverflow`, `totalStoredCount`

## Source correspondence

- `Multitable.tex` (`arXiv:2609.39233v1`):
  - , Model `[Multilevel table]`, :
    `IsRandomOracleHash`, `bucketStoredKeys`, `bucketCascadedKeys`, `stepStoredKeys`,
    `stepCascadedKeys`, `cascadeIncoming`, `levelBucketLoad`, `levelStoredKeys`,
    `levelStoredCount`, `levelOverflow`, `IsLevelSaturated`, `AllLevelsSaturated`,
    `TerminalOverflow`, `totalStoredCount`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39233

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-- Random-oracle hash assignments across $L$ levels and $q$ keys, mutually independent and
marginally uniform on `Fin (n i)` at each level $i$. -/
def IsRandomOracleHash {Ω : Type*} [MeasurableSpace Ω] {q L : ℕ} (n : Fin L → ℕ)
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (P : Measure Ω) : Prop :=
  (∀ i : Fin L, 1 ≤ n i) ∧ IsProbabilityMeasure P ∧
    ProbabilityTheory.iIndepFun (fun (p : Fin L × Fin q) ω ↦ h p.1 p.2 ω) P ∧
    (∀ (i : Fin L) (k : Fin q), AEMeasurable (h i k) P) ∧
    (∀ (i : Fin L) (k : Fin q) (b : Fin (n i)), P.real {ω | h i k ω = b} = (n i : ℝ)⁻¹)

theorem isRandomOracleHash_def {Ω : Type*} [MeasurableSpace Ω] {q L : ℕ} (n : Fin L → ℕ)
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (P : Measure Ω) :
    IsRandomOracleHash n h P = ((∀ i : Fin L, 1 ≤ n i) ∧ IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun (fun (p : Fin L × Fin q) ω ↦ h p.1 p.2 ω) P ∧
      (∀ (i : Fin L) (k : Fin q), AEMeasurable (h i k) P) ∧
      (∀ (i : Fin L) (k : Fin q) (b : Fin (n i)), P.real {ω | h i k ω = b} = (n i : ℝ)⁻¹)) := (rfl)

theorem isRandomOracleHash_iff {Ω : Type*} [MeasurableSpace Ω] {q L : ℕ} (n : Fin L → ℕ)
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (P : Measure Ω) :
    IsRandomOracleHash n h P ↔ (∀ i : Fin L, 1 ≤ n i) ∧ IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun (fun (p : Fin L × Fin q) ω ↦ h p.1 p.2 ω) P ∧
      (∀ (i : Fin L) (k : Fin q), AEMeasurable (h i k) P) ∧
      (∀ (i : Fin L) (k : Fin q) (b : Fin (n i)), P.real {ω | h i k ω = b} = (n i : ℝ)⁻¹) := Iff.rfl

namespace IsRandomOracleHash

variable {Ω : Type*} [MeasurableSpace Ω] {q L : ℕ} {n : Fin L → ℕ}
  {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {P : Measure Ω}

theorem one_le (hh : IsRandomOracleHash n h P) (i : Fin L) : 1 ≤ n i := hh.1 i
theorem neZero (hh : IsRandomOracleHash n h P) (i : Fin L) : NeZero (n i) :=
  ⟨Nat.ne_of_gt (hh.one_le i)⟩
theorem isProbabilityMeasure (hh : IsRandomOracleHash n h P) : IsProbabilityMeasure P := hh.2.1
theorem iIndepFun (hh : IsRandomOracleHash n h P) :
    ProbabilityTheory.iIndepFun (fun (p : Fin L × Fin q) ω ↦ h p.1 p.2 ω) P := hh.2.2.1
theorem aemeasurable (hh : IsRandomOracleHash n h P) (i : Fin L) (k : Fin q) :
    AEMeasurable (h i k) P := hh.2.2.2.1 i k
theorem measureReal_eq (hh : IsRandomOracleHash n h P) (i : Fin L) (k : Fin q) (b : Fin (n i)) :
    P.real {ω | h i k ω = b} = (n i : ℝ)⁻¹ := hh.2.2.2.2 i k b

/-- Each single level $i$ of a random-oracle multilevel hash family is a uniform hash family. -/
theorem level_isUniformHashFamily (hh : IsRandomOracleHash n h P) (i : Fin L) :
    IsUniformHashFamily (h i) P :=
  (isUniformHashFamily_iff _ _).mpr ⟨hh.one_le i, hh.isProbabilityMeasure,
    hh.iIndepFun.precomp (g := fun k : Fin q ↦ (i, k)) (Prod.mk_right_injective i),
    hh.aemeasurable i, hh.measureReal_eq i⟩

end IsRandomOracleHash

/-- Canonical sample space `∀ i : Fin L, Fin q → Fin (n i)` of multi-level hash placements. -/
abbrev CanonicalCascadeSpace (q : ℕ) {L : ℕ} (n : Fin L → ℕ) : Type :=
  ∀ i : Fin L, Fin q → Fin (n i)

/-- Canonical product probability measure across levels `i : Fin L` when `∀ i, 1 ≤ n i`. -/
def canonicalCascadeMeasure (q : ℕ) {L : ℕ} (n : Fin L → ℕ) :
    Measure (CanonicalCascadeSpace q n) :=
  if ∀ i : Fin L, 1 ≤ n i then Measure.pi fun i : Fin L ↦ canonicalSingleLevelMeasure q (n i) else 0

theorem canonicalCascadeMeasure_def (q : ℕ) {L : ℕ} (n : Fin L → ℕ) :
    canonicalCascadeMeasure q n = if ∀ i : Fin L, 1 ≤ n i then
      Measure.pi fun i : Fin L ↦ canonicalSingleLevelMeasure q (n i) else 0 := (rfl)

theorem canonicalCascadeMeasure_of_forall_one_le (q : ℕ) {L : ℕ} {n : Fin L → ℕ}
    (hn : ∀ i : Fin L, 1 ≤ n i) :
    canonicalCascadeMeasure q n =
      Measure.pi fun i : Fin L ↦ canonicalSingleLevelMeasure q (n i) := by
  rw [canonicalCascadeMeasure_def]; split_ifs; rfl

theorem isProbabilityMeasure_canonicalCascadeMeasure (q : ℕ) {L : ℕ} {n : Fin L → ℕ}
    (hn : ∀ i : Fin L, 1 ≤ n i) : IsProbabilityMeasure (canonicalCascadeMeasure q n) := by
  have _ : ∀ i : Fin L, IsProbabilityMeasure (canonicalSingleLevelMeasure q (n i)) :=
    fun i ↦ isProbabilityMeasure_canonicalSingleLevelMeasure q (hn i)
  rw [canonicalCascadeMeasure_of_forall_one_le q hn]; infer_instance

private lemma canonicalCascadeMeasure_singleton {q L : ℕ} {n : Fin L → ℕ}
    (hn : ∀ i : Fin L, 1 ≤ n i) (y : CanonicalCascadeSpace q n) :
    canonicalCascadeMeasure q n {y} =
      ∏ i : Fin L, ∏ _k : Fin q, ENNReal.ofReal ((n i : ℝ)⁻¹) := by
  have _ : ∀ i : Fin L, IsProbabilityMeasure (canonicalSingleLevelMeasure q (n i)) :=
    fun i ↦ isProbabilityMeasure_canonicalSingleLevelMeasure q (hn i)
  have hpi : ({y} : Set (CanonicalCascadeSpace q n)) = Set.univ.pi (fun i ↦ {y i}) := by
    ext z; simp [funext_iff]
  rw [canonicalCascadeMeasure_of_forall_one_le q hn, hpi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let _ : NeZero (n i) := ⟨Nat.ne_of_gt (hn i)⟩
  have hx : ({y i} : Set (Fin q → Fin (n i))) = Set.univ.pi (fun k ↦ {y i k}) := by
    ext w; simp [funext_iff]
  rw [canonicalSingleLevelMeasure_of_neZero, hx, Measure.pi_pi]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [categoricalMeasure_singleton, uniformSimplex_weights,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, NNReal.coe_natCast]

/-- The joint multi-level placement `ω ↦ (fun i k ↦ h i k ω)` under `IsRandomOracleHash n h P`
pushes `P` forward to `canonicalCascadeMeasure q n`. -/
theorem IsRandomOracleHash.map_eq_canonical {Ω : Type*} [MeasurableSpace Ω] {q L : ℕ}
    {n : Fin L → ℕ} {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {P : Measure Ω}
    (hh : IsRandomOracleHash n h P) :
    P.map (fun ω i k ↦ h i k ω) = canonicalCascadeMeasure q n := by
  have : IsProbabilityMeasure P := hh.isProbabilityMeasure
  have hae : AEMeasurable (fun ω i k ↦ h i k ω) P :=
    .of_eval fun i ↦ .of_eval fun k ↦ hh.aemeasurable i k
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hae (MeasurableSet.singleton y),
    canonicalCascadeMeasure_singleton hh.one_le y]
  have hset : ((fun ω i k ↦ h i k ω) ⁻¹' {y}) = ⋂ p ∈ (Finset.univ : Finset (Fin L × Fin q)),
      (fun ω ↦ h p.1 p.2 ω) ⁻¹' {b | b = y p.1 p.2} := by ext ω; simp [funext_iff, Prod.forall]
  rw [hset, (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hh.iIndepFun)
    Finset.univ (fun _ _ ↦ MeasurableSet.of_discrete), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  exact congrArg ENNReal.ofReal (hh.measureReal_eq i k (y i k))

/-- `HasLaw` form of `IsRandomOracleHash.map_eq_canonical`. -/
theorem IsRandomOracleHash.hasLaw_canonical {Ω : Type*} [MeasurableSpace Ω] {q L : ℕ}
    {n : Fin L → ℕ} {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {P : Measure Ω}
    (hh : IsRandomOracleHash n h P) :
    HasLaw (fun ω i k ↦ h i k ω) (canonicalCascadeMeasure q n) P :=
  ⟨.of_eval fun i ↦ .of_eval fun k ↦ hh.aemeasurable i k, hh.map_eq_canonical⟩

/-- Coordinate evaluations `(i, k) ↦ y i k` on `CanonicalCascadeSpace q n` satisfy
`IsRandomOracleHash` when `∀ i, 1 ≤ n i`. -/
theorem isRandomOracleHash_canonical (q : ℕ) {L : ℕ} {n : Fin L → ℕ} (hn : ∀ i : Fin L, 1 ≤ n i) :
    IsRandomOracleHash n (fun (i : Fin L) (k : Fin q) (y : CanonicalCascadeSpace q n) ↦ y i k)
      (canonicalCascadeMeasure q n) := by
  have hP := isProbabilityMeasure_canonicalCascadeMeasure q hn
  let ν : (p : Fin L × Fin q) → Measure (Fin (n p.1)) := fun p ↦
    let _ : NeZero (n p.1) := ⟨Nat.ne_of_gt (hn p.1)⟩
    categoricalMeasure (uniformSimplex (n p.1))
  have _ : ∀ p : Fin L × Fin q, IsProbabilityMeasure (ν p) := fun p ↦ by
    let _ : NeZero (n p.1) := ⟨Nat.ne_of_gt (hn p.1)⟩
    exact isProbabilityMeasure_categoricalMeasure (uniformSimplex (n p.1))
  have hmap_pi : (canonicalCascadeMeasure q n).map
      (fun (y : CanonicalCascadeSpace q n) (p : Fin L × Fin q) ↦ y p.1 p.2) = Measure.pi ν := by
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton z)]
    have hz_pi : ({z} : Set (∀ p : Fin L × Fin q, Fin (n p.1))) = Set.univ.pi (fun p ↦ {z p}) := by
      ext w; simp [funext_iff]
    let y₀ : CanonicalCascadeSpace q n := fun i k ↦ z (i, k)
    have hpre : ((fun (y : CanonicalCascadeSpace q n) (p : Fin L × Fin q) ↦ y p.1 p.2) ⁻¹'
        Set.univ.pi (fun p ↦ {z p})) = {y₀} := by ext y; simp [y₀, funext_iff, Prod.forall]
    rw [hz_pi, Measure.pi_pi, Fintype.prod_prod_type, hpre, canonicalCascadeMeasure_singleton hn y₀]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun _ _ ↦ ?_
    let _ : NeZero (n i) := ⟨Nat.ne_of_gt (hn i)⟩
    simp [ν, categoricalMeasure_singleton, uniformSimplex_weights, ← ENNReal.ofReal_coe_nnreal]
  have hmarg : ∀ p : Fin L × Fin q,
      (canonicalCascadeMeasure q n).map (fun y ↦ y p.1 p.2) = ν p := fun p ↦ by
    have heval := (MeasureTheory.measurePreserving_eval ν p).map_eq
    rwa [← hmap_pi, Measure.map_map (measurable_pi_apply p) Measurable.of_discrete] at heval
  have hind : ProbabilityTheory.iIndepFun
      (fun (p : Fin L × Fin q) (y : CanonicalCascadeSpace q n) ↦ y p.1 p.2)
      (canonicalCascadeMeasure q n) := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun _ ↦ Measurable.of_discrete.aemeasurable), hmap_pi]
    congr; funext p; exact (hmarg p).symm
  refine (isRandomOracleHash_iff n _ _).mpr
    ⟨hn, hP, hind, fun _ _ ↦ Measurable.of_discrete.aemeasurable, fun i k b ↦ ?_⟩
  let _ : NeZero (n i) := ⟨Nat.ne_of_gt (hn i)⟩
  have hl : HasLaw (fun y : CanonicalCascadeSpace q n ↦ y i k)
      (categoricalMeasure (uniformSimplex (n i))) (canonicalCascadeMeasure q n) :=
    ⟨Measurable.of_discrete.aemeasurable, hmarg (i, k)⟩
  simpa [categoricalMeasure_real_singleton] using
    hl.measureReal_eq (p := (· = b)) (MeasurableSet.singleton b)

/-! #### Deterministic single-bucket and single-level cascade steps -/

section DeterministicCascadeStep

variable {q : ℕ}

/-- The $\min(|A|, s)$ lowest-indexed keys of $A$ retained by a bucket of capacity $s$. -/
def bucketStoredKeys (s : ℕ) (A : Finset (Fin q)) : Finset (Fin q) :=
  A.filter fun k ↦ (A.filter (· < k)).card < s

/-- The $(|A| - s)_+$ remaining keys of $A$ cascading to the next level. -/
def bucketCascadedKeys (s : ℕ) (A : Finset (Fin q)) : Finset (Fin q) :=
  A.filter fun k ↦ s ≤ (A.filter (· < k)).card

theorem bucketStoredKeys_def (s : ℕ) (A : Finset (Fin q)) :
    bucketStoredKeys s A = A.filter fun k ↦ (A.filter (· < k)).card < s := (rfl)
theorem bucketCascadedKeys_def (s : ℕ) (A : Finset (Fin q)) :
    bucketCascadedKeys s A = A.filter fun k ↦ s ≤ (A.filter (· < k)).card := (rfl)
@[simp] theorem mem_bucketStoredKeys {s : ℕ} {A : Finset (Fin q)} {k : Fin q} :
    k ∈ bucketStoredKeys s A ↔ k ∈ A ∧ (A.filter (· < k)).card < s := Finset.mem_filter
@[simp] theorem mem_bucketCascadedKeys {s : ℕ} {A : Finset (Fin q)} {k : Fin q} :
    k ∈ bucketCascadedKeys s A ↔ k ∈ A ∧ s ≤ (A.filter (· < k)).card := Finset.mem_filter
theorem bucketStoredKeys_subset (s : ℕ) (A : Finset (Fin q)) : bucketStoredKeys s A ⊆ A :=
  Finset.filter_subset _ A
theorem bucketCascadedKeys_subset (s : ℕ) (A : Finset (Fin q)) : bucketCascadedKeys s A ⊆ A :=
  Finset.filter_subset _ A

theorem disjoint_bucketStoredKeys_bucketCascadedKeys (s : ℕ) (A : Finset (Fin q)) :
    Disjoint (bucketStoredKeys s A) (bucketCascadedKeys s A) :=
  Finset.disjoint_filter.mpr fun _ _ hlt hge ↦ not_le_of_gt hlt hge

@[simp]
theorem bucketStoredKeys_union_bucketCascadedKeys (s : ℕ) (A : Finset (Fin q)) :
    bucketStoredKeys s A ∪ bucketCascadedKeys s A = A := by
  ext k; by_cases hk : k ∈ A <;> simp [hk]; omega

@[simp]
theorem card_bucketStoredKeys (s : ℕ) (A : Finset (Fin q)) :
    (bucketStoredKeys s A).card = min A.card s := by
  induction A using Finset.induction_on_max with
  | empty => simp [bucketStoredKeys_def]
  | insert m B hmax ih =>
    have hmB : m ∉ B := fun hm ↦ lt_irrefl m (hmax m hm)
    have hfm : ((insert m B).filter (· < m)) = B := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hlt⟩ ↦ hx.resolve_left (ne_of_lt hlt), fun hx ↦ ⟨Or.inr hx, hmax x hx⟩⟩
    have hfB : ∀ k ∈ B, ((insert m B).filter (· < k)) = B.filter (· < k) := fun k hk ↦ by
      have _ := hmax k hk; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left (by omega), hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩
    have hmem : ∀ k, k ∈ bucketStoredKeys s (insert m B) ↔
        (k = m ∧ B.card < s) ∨ k ∈ bucketStoredKeys s B := fun k ↦ by
      rcases eq_or_ne k m with rfl | hne
      · simp [hfm, hmB]
      · simp only [mem_bucketStoredKeys, Finset.mem_insert, hne, false_or, false_and]
        exact ⟨fun ⟨hk, hlt⟩ ↦ ⟨hk, by rwa [hfB k hk] at hlt⟩,
          fun ⟨hk, hlt⟩ ↦ ⟨hk, by rwa [hfB k hk]⟩⟩
    by_cases hBs : B.card < s
    · have heq : bucketStoredKeys s (insert m B) = insert m (bucketStoredKeys s B) := by
        ext k; simp [hmem k, hBs]
      have hmS : m ∉ bucketStoredKeys s B := fun hm ↦ hmB (bucketStoredKeys_subset s B hm)
      rw [heq, Finset.card_insert_of_notMem hmS, Finset.card_insert_of_notMem hmB, ih]; omega
    · have heq : bucketStoredKeys s (insert m B) = bucketStoredKeys s B := by
        ext k; simp [hmem k, hBs]
      rw [heq, Finset.card_insert_of_notMem hmB, ih]; omega

@[simp]
theorem card_bucketCascadedKeys (s : ℕ) (A : Finset (Fin q)) :
    (bucketCascadedKeys s A).card = A.card - s := by
  have hunion := Finset.card_union_of_disjoint (disjoint_bucketStoredKeys_bucketCascadedKeys s A)
  rw [bucketStoredKeys_union_bucketCascadedKeys, card_bucketStoredKeys] at hunion; omega

theorem le_card_of_mem_bucketCascadedKeys {s : ℕ} {A : Finset (Fin q)} {k : Fin q}
    (hk : k ∈ bucketCascadedKeys s A) : s ≤ A.card :=
  (mem_bucketCascadedKeys.mp hk).2.trans (Finset.card_le_card (Finset.filter_subset _ A))

/-- Keys from $S$ cascading out of a level with $m$ buckets of capacity $s$ under placement $x$. -/
def stepCascadedKeys (s m : ℕ) (S : Finset (Fin q)) (x : Fin q → Fin m) : Finset (Fin q) :=
  Finset.univ.biUnion fun b : Fin m ↦ bucketCascadedKeys s (S.filter (x · = b))

/-- Keys from $S$ stored in a level with $m$ buckets of capacity $s$ under placement $x$. -/
def stepStoredKeys (s m : ℕ) (S : Finset (Fin q)) (x : Fin q → Fin m) : Finset (Fin q) :=
  Finset.univ.biUnion fun b : Fin m ↦ bucketStoredKeys s (S.filter (x · = b))

theorem stepCascadedKeys_def (s m : ℕ) (S : Finset (Fin q)) (x : Fin q → Fin m) :
    stepCascadedKeys s m S x =
      Finset.univ.biUnion fun b : Fin m ↦ bucketCascadedKeys s (S.filter (x · = b)) := (rfl)
theorem stepStoredKeys_def (s m : ℕ) (S : Finset (Fin q)) (x : Fin q → Fin m) :
    stepStoredKeys s m S x =
      Finset.univ.biUnion fun b : Fin m ↦ bucketStoredKeys s (S.filter (x · = b)) := (rfl)

@[simp]
theorem mem_stepStoredKeys {s m : ℕ} {S : Finset (Fin q)} {x : Fin q → Fin m} {k : Fin q} :
    k ∈ stepStoredKeys s m S x ↔ k ∈ bucketStoredKeys s (S.filter (x · = x k)) := by
  rw [stepStoredKeys_def, Finset.mem_biUnion]
  refine ⟨fun ⟨b, _, hb⟩ ↦ ?_, fun hk ↦ ⟨x k, Finset.mem_univ _, hk⟩⟩
  rwa [(Finset.mem_filter.mp (bucketStoredKeys_subset s _ hb)).2]

@[simp]
theorem mem_stepCascadedKeys {s m : ℕ} {S : Finset (Fin q)} {x : Fin q → Fin m} {k : Fin q} :
    k ∈ stepCascadedKeys s m S x ↔ k ∈ bucketCascadedKeys s (S.filter (x · = x k)) := by
  rw [stepCascadedKeys_def, Finset.mem_biUnion]
  refine ⟨fun ⟨b, _, hb⟩ ↦ ?_, fun hk ↦ ⟨x k, Finset.mem_univ _, hk⟩⟩
  rwa [(Finset.mem_filter.mp (bucketCascadedKeys_subset s _ hb)).2]

theorem disjoint_stepStoredKeys_stepCascadedKeys (s m : ℕ) (S : Finset (Fin q))
    (x : Fin q → Fin m) : Disjoint (stepStoredKeys s m S x) (stepCascadedKeys s m S x) :=
  Finset.disjoint_left.mpr fun k hk1 hk2 ↦ Finset.disjoint_left.mp
    (disjoint_bucketStoredKeys_bucketCascadedKeys s (S.filter (x · = x k)))
    (mem_stepStoredKeys.mp hk1) (mem_stepCascadedKeys.mp hk2)

@[simp]
theorem stepStoredKeys_union_stepCascadedKeys (s m : ℕ) (S : Finset (Fin q)) (x : Fin q → Fin m) :
    stepStoredKeys s m S x ∪ stepCascadedKeys s m S x = S := by
  ext k
  rw [Finset.mem_union, mem_stepStoredKeys, mem_stepCascadedKeys, ← Finset.mem_union,
    bucketStoredKeys_union_bucketCascadedKeys, Finset.mem_filter]
  exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, rfl⟩⟩

theorem stepStoredKeys_subset (s m : ℕ) (S : Finset (Fin q)) (x : Fin q → Fin m) :
    stepStoredKeys s m S x ⊆ S :=
  Finset.biUnion_subset.mpr fun _ _ ↦ (bucketStoredKeys_subset s _).trans (Finset.filter_subset _ S)

theorem stepCascadedKeys_subset (s m : ℕ) (S : Finset (Fin q)) (x : Fin q → Fin m) :
    stepCascadedKeys s m S x ⊆ S :=
  Finset.biUnion_subset.mpr fun _ _ ↦
    (bucketCascadedKeys_subset s _).trans (Finset.filter_subset _ S)

@[simp]
theorem stepStoredKeys_filter_eq_bucketStoredKeys (s m : ℕ) (S : Finset (Fin q))
    (x : Fin q → Fin m) (b : Fin m) :
    (stepStoredKeys s m S x).filter (x · = b) = bucketStoredKeys s (S.filter (x · = b)) := by
  ext k; by_cases hk : k ∈ S <;> by_cases hxb : x k = b <;>
    simp [hk, hxb, mem_stepStoredKeys, mem_bucketStoredKeys]

@[simp]
theorem card_stepStoredKeys (s m : ℕ) (S : Finset (Fin q)) (x : Fin q → Fin m) :
    (stepStoredKeys s m S x).card = ∑ b : Fin m, min (S.filter (x · = b)).card s := by
  rw [stepStoredKeys_def, Finset.card_biUnion]
  · simp_rw [card_bucketStoredKeys]
  · intro b₁ _ b₂ _ hne; refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
    exact (Finset.mem_filter.mp (bucketStoredKeys_subset s (S.filter (x · = b₁)) hk₁)).2.symm.trans
      (Finset.mem_filter.mp (bucketStoredKeys_subset s (S.filter (x · = b₂)) hk₂)).2

@[simp]
theorem card_stepCascadedKeys (s m : ℕ) (S : Finset (Fin q)) (x : Fin q → Fin m) :
    (stepCascadedKeys s m S x).card = ∑ b : Fin m, ((S.filter (x · = b)).card - s) := by
  rw [stepCascadedKeys_def, Finset.card_biUnion]
  · simp_rw [card_bucketCascadedKeys]
  · intro b₁ _ b₂ _ hne; refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
    exact (Finset.mem_filter.mp
      (bucketCascadedKeys_subset s (S.filter (x · = b₁)) hk₁)).2.symm.trans
      (Finset.mem_filter.mp (bucketCascadedKeys_subset s (S.filter (x · = b₂)) hk₂)).2

/-- Reindexing $S \subseteq \mathrm{Fin}\,q$ via $e : \mathrm{Fin}\,|S| \simeq S$ identifies
$|S \cap x^{-1}(b)|$ with `bucketOccupancy`. -/
theorem card_filter_eq_bucketOccupancy_restrict {m : ℕ} (S : Finset (Fin q))
    (e : Fin S.card ≃ S) (x : Fin q → Fin m) (b : Fin m) :
    (S.filter (x · = b)).card =
      bucketOccupancy (fun (j : Fin S.card) (y : Fin q → Fin m) ↦ y (e j).1) b x := by
  rw [bucketOccupancy_def]
  refine Finset.card_bij (fun k hk ↦ e.symm ⟨k, (Finset.mem_filter.mp hk).1⟩)
    (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])
    (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.symm.injective heq))
    (fun j hj ↦ ⟨(e j).1, Finset.mem_filter.mpr ⟨(e j).2, (Finset.mem_filter.mp hj).2⟩, by simp⟩)

end DeterministicCascadeStep

/-! #### Multi-level trajectory, saturation, overflow, and lookup probe counts -/

section CascadeTrajectory

variable {Ω : Type*} {q L : ℕ} (s : ℕ) (n : Fin L → ℕ) (h : (i : Fin L) → Fin q → Ω → Fin (n i))
  (ω : Ω)

/-- Incoming key set reaching level `idx` (`0 ≤ idx ≤ L`), starting from `Finset.univ` at `0`. -/
def cascadeIncoming : ℕ → Finset (Fin q)
  | 0 => Finset.univ
  | idx + 1 =>
    if hlt : idx < L then
      stepCascadedKeys s (n ⟨idx, hlt⟩) (cascadeIncoming idx) (fun k ↦ h ⟨idx, hlt⟩ k ω)
    else cascadeIncoming idx

@[simp] theorem cascadeIncoming_zero : cascadeIncoming s n h ω 0 = Finset.univ := (rfl)

theorem cascadeIncoming_succ_of_lt {idx : ℕ} (hlt : idx < L) :
    cascadeIncoming s n h ω (idx + 1) =
      stepCascadedKeys s (n ⟨idx, hlt⟩) (cascadeIncoming s n h ω idx)
        (fun k ↦ h ⟨idx, hlt⟩ k ω) := by simp only [cascadeIncoming, hlt, ↓reduceDIte]

theorem cascadeIncoming_succ_of_ge {idx : ℕ} (hge : L ≤ idx) :
    cascadeIncoming s n h ω (idx + 1) = cascadeIncoming s n h ω idx := by
  simp only [cascadeIncoming, not_lt_of_ge hge, ↓reduceDIte]

theorem cascadeIncoming_succ_fin (i : Fin L) :
    cascadeIncoming s n h ω (i.1 + 1) =
      stepCascadedKeys s (n i) (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω) :=
  cascadeIncoming_succ_of_lt s n h ω i.2

theorem cascadeIncoming_antitone : Antitone (cascadeIncoming s n h ω) := by
  refine antitone_nat_of_succ_le fun idx ↦ ?_
  by_cases hlt : idx < L
  · rw [cascadeIncoming_succ_of_lt s n h ω hlt]; exact stepCascadedKeys_subset _ _ _ _
  · rw [cascadeIncoming_succ_of_ge s n h ω (Nat.le_of_not_lt hlt)]

/-- Number of incoming keys mapping to bucket `b` at level `i`. -/
def levelBucketLoad (i : Fin L) (b : Fin (n i)) : ℕ :=
  ((cascadeIncoming s n h ω i.1).filter (fun k ↦ h i k ω = b)).card
theorem levelBucketLoad_def (i : Fin L) (b : Fin (n i)) :
    levelBucketLoad s n h ω i b =
      ((cascadeIncoming s n h ω i.1).filter (fun k ↦ h i k ω = b)).card := (rfl)

@[simp]
theorem sum_levelBucketLoad_eq (i : Fin L) :
    ∑ b : Fin (n i), levelBucketLoad s n h ω i b = (cascadeIncoming s n h ω i.1).card := by
  simp_rw [levelBucketLoad_def]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun k : Fin q ↦ h i k ω) (s := cascadeIncoming s n h ω i.1) (t := Finset.univ)
    (fun k _ ↦ Finset.mem_univ (h i k ω))).symm

/-- Keys stored in level `i` of the multilevel table. -/
def levelStoredKeys (i : Fin L) : Finset (Fin q) :=
  stepStoredKeys s (n i) (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)
theorem levelStoredKeys_def (i : Fin L) :
    levelStoredKeys s n h ω i =
      stepStoredKeys s (n i) (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω) := (rfl)

theorem disjoint_levelStoredKeys_cascadeIncoming_succ (i : Fin L) :
    Disjoint (levelStoredKeys s n h ω i) (cascadeIncoming s n h ω (i.1 + 1)) := by
  rw [levelStoredKeys_def, cascadeIncoming_succ_fin]
  exact disjoint_stepStoredKeys_stepCascadedKeys _ _ _ _

@[simp]
theorem levelStoredKeys_union_cascadeIncoming_succ (i : Fin L) :
    levelStoredKeys s n h ω i ∪ cascadeIncoming s n h ω (i.1 + 1) =
      cascadeIncoming s n h ω i.1 := by
  rw [levelStoredKeys_def, cascadeIncoming_succ_fin, stepStoredKeys_union_stepCascadedKeys]

theorem levelStoredKeys_subset_cascadeIncoming (i : Fin L) :
    levelStoredKeys s n h ω i ⊆ cascadeIncoming s n h ω i.1 := by
  rw [levelStoredKeys_def]; exact stepStoredKeys_subset _ _ _ _

theorem pairwiseDisjoint_levelStoredKeys :
    (Set.univ : Set (Fin L)).PairwiseDisjoint (levelStoredKeys s n h ω) := by
  have hlt : ∀ {i j : Fin L}, i < j →
      Disjoint (levelStoredKeys s n h ω i) (levelStoredKeys s n h ω j) := fun hij ↦
    Disjoint.mono_right ((levelStoredKeys_subset_cascadeIncoming s n h ω _).trans
      (cascadeIncoming_antitone s n h ω (Nat.succ_le_of_lt hij)))
      (disjoint_levelStoredKeys_cascadeIncoming_succ s n h ω _)
  exact fun _ _ _ _ hne ↦ (lt_or_gt_of_ne hne).elim hlt fun hji ↦ (hlt hji).symm

theorem disjoint_levelStoredKeys_terminal (i : Fin L) :
    Disjoint (levelStoredKeys s n h ω i) (cascadeIncoming s n h ω L) :=
  Disjoint.mono_right (cascadeIncoming_antitone s n h ω (Nat.succ_le_of_lt i.2))
    (disjoint_levelStoredKeys_cascadeIncoming_succ s n h ω i)

private lemma biUnion_levelStoredKeys_lt_union_cascadeIncoming :
    ∀ idx ≤ L,
      ((Finset.univ.filter fun i : Fin L ↦ i.1 < idx).biUnion (levelStoredKeys s n h ω)) ∪
        cascadeIncoming s n h ω idx = Finset.univ
  | 0, _ => by simp
  | idx + 1, hle => by
    have hlt : idx < L := Nat.lt_of_succ_le hle
    let i₀ : Fin L := ⟨idx, hlt⟩
    have hfilt : (Finset.univ.filter fun i : Fin L ↦ i.1 < idx + 1) =
        insert i₀ (Finset.univ.filter fun i : Fin L ↦ i.1 < idx) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]; omega
    rw [hfilt, Finset.biUnion_insert, Finset.union_assoc,
      Finset.union_comm (levelStoredKeys s n h ω i₀), Finset.union_assoc,
      Finset.union_comm _ (levelStoredKeys s n h ω i₀),
      levelStoredKeys_union_cascadeIncoming_succ s n h ω i₀]
    exact biUnion_levelStoredKeys_lt_union_cascadeIncoming idx (Nat.le_of_lt hlt)

theorem biUnion_levelStoredKeys_union_terminal :
    (Finset.univ.biUnion (levelStoredKeys s n h ω)) ∪ cascadeIncoming s n h ω L = Finset.univ := by
  have hfilt : (Finset.univ.filter fun i : Fin L ↦ i.1 < L) = Finset.univ := by ext i; simp
  simpa [hfilt] using biUnion_levelStoredKeys_lt_union_cascadeIncoming s n h ω L (le_refl L)

/-- Total number of keys stored in level `i`. -/
def levelStoredCount (i : Fin L) : ℕ := (levelStoredKeys s n h ω i).card
theorem levelStoredCount_def (i : Fin L) :
    levelStoredCount s n h ω i = (levelStoredKeys s n h ω i).card := (rfl)

theorem levelStoredCount_eq_sum_min (i : Fin L) :
    levelStoredCount s n h ω i = ∑ b : Fin (n i), min (levelBucketLoad s n h ω i b) s := by
  rw [levelStoredCount_def, levelStoredKeys_def, card_stepStoredKeys]; rfl

theorem levelStoredCount_add_card_cascadeIncoming_succ (i : Fin L) :
    levelStoredCount s n h ω i + (cascadeIncoming s n h ω (i.1 + 1)).card =
      (cascadeIncoming s n h ω i.1).card := by
  rw [levelStoredCount_def, ← Finset.card_union_of_disjoint
    (disjoint_levelStoredKeys_cascadeIncoming_succ s n h ω i),
    levelStoredKeys_union_cascadeIncoming_succ]

theorem levelStoredCount_eq_sub (i : Fin L) :
    levelStoredCount s n h ω i =
      (cascadeIncoming s n h ω i.1).card - (cascadeIncoming s n h ω (i.1 + 1)).card := by
  have h1 := levelStoredCount_add_card_cascadeIncoming_succ s n h ω i; omega

/-- Overflow $O_i = \sum_{b=1}^{n_i} (X_b - s)_+$ of level $i$. -/
def levelOverflow (i : Fin L) : ℕ := ∑ b : Fin (n i), (levelBucketLoad s n h ω i b - s)
theorem levelOverflow_def (i : Fin L) :
    levelOverflow s n h ω i = ∑ b : Fin (n i), (levelBucketLoad s n h ω i b - s) := (rfl)

@[simp]
theorem levelOverflow_eq_card_cascadeIncoming_succ (i : Fin L) :
    levelOverflow s n h ω i = (cascadeIncoming s n h ω (i.1 + 1)).card := by
  rw [levelOverflow_def, cascadeIncoming_succ_fin, card_stepCascadedKeys]; rfl

theorem cast_levelOverflow_eq_sum_posPart (i : Fin L) :
    (levelOverflow s n h ω i : ℝ) =
      ∑ b : Fin (n i), posPart ((levelBucketLoad s n h ω i b : ℝ) - (s : ℝ)) := by
  rw [levelOverflow_def, Nat.cast_sum]; simp_rw [posPart_sub_natCast]

/-- Saturation of level `i`: every bucket receives at least `s` incoming keys. -/
def IsLevelSaturated (i : Fin L) : Prop := ∀ b : Fin (n i), s ≤ levelBucketLoad s n h ω i b
theorem isLevelSaturated_def (i : Fin L) :
    IsLevelSaturated s n h ω i = ∀ b : Fin (n i), s ≤ levelBucketLoad s n h ω i b := (rfl)
theorem isLevelSaturated_iff (i : Fin L) :
    IsLevelSaturated s n h ω i ↔ ∀ b : Fin (n i), s ≤ levelBucketLoad s n h ω i b := Iff.rfl

/-- Saturation of every level $1, \dots, L$ in the multilevel table. -/
def AllLevelsSaturated : Prop := ∀ i : Fin L, IsLevelSaturated s n h ω i
theorem allLevelsSaturated_def :
    AllLevelsSaturated s n h ω = ∀ i : Fin L, IsLevelSaturated s n h ω i := (rfl)
theorem allLevelsSaturated_iff :
    AllLevelsSaturated s n h ω ↔ ∀ i : Fin L, IsLevelSaturated s n h ω i := Iff.rfl

/-- Terminal overflow: at least one key cascades past the final level $L$. -/
def TerminalOverflow : Prop := (cascadeIncoming s n h ω L).Nonempty
theorem terminalOverflow_def :
    TerminalOverflow s n h ω = (cascadeIncoming s n h ω L).Nonempty := (rfl)

/-- Total number of keys stored across all $L$ levels. -/
def totalStoredCount : ℕ := ∑ i : Fin L, levelStoredCount s n h ω i
theorem totalStoredCount_def :
    totalStoredCount s n h ω = ∑ i : Fin L, levelStoredCount s n h ω i := (rfl)

theorem totalStoredCount_add_terminal :
    totalStoredCount s n h ω + (cascadeIncoming s n h ω L).card = q := by
  have hpart := congrArg Finset.card (biUnion_levelStoredKeys_union_terminal s n h ω)
  have hdisj : Disjoint (Finset.univ.biUnion (levelStoredKeys s n h ω))
      (cascadeIncoming s n h ω L) := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
    rcases Finset.mem_biUnion.mp hk₁ with ⟨i, _, hi⟩
    exact Finset.disjoint_left.mp (disjoint_levelStoredKeys_terminal s n h ω i) hi hk₂
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion
    (fun i _ j _ hne ↦ pairwiseDisjoint_levelStoredKeys s n h ω (Set.mem_univ i)
      (Set.mem_univ j) hne), Finset.card_univ, Fintype.card_fin] at hpart

theorem totalStoredCount_eq_sub :
    totalStoredCount s n h ω = q - (cascadeIncoming s n h ω L).card := by
  have h1 := totalStoredCount_add_terminal s n h ω; omega

end CascadeTrajectory

end Papers.arxiv_2609_39233

end
