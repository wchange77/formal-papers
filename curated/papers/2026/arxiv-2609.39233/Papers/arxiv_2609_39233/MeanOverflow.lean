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

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2609_39233.Cascade

import PaperLib.Probability.Distributions.BinomialSampling

/-!
# Single-Level Mean Overflow, Monotonicity, and Bounded-Differences Concentration

Formalizes single-level overflow and unused-slot observables, the
truncated binomial mean identity, the exact mean
overflow formula and its large-table decay, deterministic overflow caps and
stochastic monotonicity in the number of keys, and McDiarmid
bounded-differences concentration of Maksym
Petkus, *MultiTable: A Faster Hash Table at any Physical Load Factor up to and Including One*
(`arXiv:2609.39233v1`).

## Main declarations

- `singleLevelOverflow`, `cast_singleLevelOverflow_eq_sum_posPart`,
  `card_stepCascadedKeys_eq_singleLevelOverflow`, `levelOverflow_eq_singleLevelOverflow_restrict`
- `singleLevelUnusedSlots`, `cast_singleLevelUnusedSlots_eq_sum_posPart`
- `integral_mul_ite_ge_binomial`, `integral_bucketOccupancy_mul_ite_ge`
- `expectedOverflow`, `integral_posPart_sub_binomial`, `integral_singleLevelOverflow_of_one_le`,
  `integral_singleLevelOverflow_eq`, `expectedOverflow_nonneg`,
  `expectedOverflow_le_mul_choose_inv_pow`, `tendsto_expectedOverflow_atTop`
- `singleLevelOverflow_le_sub`, `cast_singleLevelOverflow_le_posPart_sub`,
  `expectedOverflow_le_posPart_sub`, `singleLevelOverflow_one_bucket`,
  `expectedOverflow_one_bucket`, `measureReal_gt_singleLevelOverflow_le_of_le`,
  `measureReal_ge_singleLevelOverflow_le_of_le`
- `hasBoundedDifferences_singleLevelOverflow`,
  `measureReal_singleLevelOverflow_ge_integral_add_le`,
  `measureReal_singleLevelOverflow_ge_expectedOverflow_add_le`

## Source correspondence

- `Multitable.tex` (`arXiv:2609.39233v1`):
  - , : `singleLevelOverflow`,
    `cast_singleLevelOverflow_eq_sum_posPart`, `card_stepCascadedKeys_eq_singleLevelOverflow`,
    `levelOverflow_eq_singleLevelOverflow_restrict`, `singleLevelUnusedSlots`,
    `cast_singleLevelUnusedSlots_eq_sum_posPart`.
  - , , :
    `integral_mul_ite_ge_binomial`, `integral_bucketOccupancy_mul_ite_ge`.
  - , , ,
    : `expectedOverflow`, `integral_posPart_sub_binomial`,
    `integral_singleLevelOverflow_of_one_le`, `integral_singleLevelOverflow_eq`,
    `expectedOverflow_nonneg`, `expectedOverflow_le_mul_choose_inv_pow`,
    `tendsto_expectedOverflow_atTop`.
  - , : `singleLevelOverflow_le_sub`,
    `cast_singleLevelOverflow_le_posPart_sub`, `expectedOverflow_le_posPart_sub`,
    `singleLevelOverflow_one_bucket`, `cast_singleLevelOverflow_one_bucket`,
    `expectedOverflow_one_bucket`, `measureReal_gt_singleLevelOverflow_le_of_le`,
    `measureReal_ge_singleLevelOverflow_le_of_le`.
  - , :
    `hasBoundedDifferences_singleLevelOverflow`,
    `measureReal_singleLevelOverflow_ge_integral_add_le`,
    `measureReal_singleLevelOverflow_ge_expectedOverflow_add_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39233

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Single-Level Overflow and Unused-Slot Observables -/

/-- Total overflow $O(\omega) = \sum_{b=1}^{n} (X_b(\omega) - s)_+$ when $q$ keys are placed into
$n$ buckets of slot capacity $s$ by `h`. -/
def singleLevelOverflow {Ω : Type*} {q n : ℕ} (s : ℕ) (h : Fin q → Ω → Fin n) (ω : Ω) : ℕ :=
  ∑ b : Fin n, (bucketOccupancy h b ω - s)

theorem singleLevelOverflow_def {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    singleLevelOverflow s h ω = ∑ b : Fin n, (bucketOccupancy h b ω - s) := (rfl)

/-- Real-cast single-level overflow written as the sum of positive parts $\sum_b (X_b - s)_+$. -/
theorem cast_singleLevelOverflow_eq_sum_posPart {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    (singleLevelOverflow s h ω : ℝ) =
      ∑ b : Fin n, posPart ((bucketOccupancy h b ω : ℝ) - (s : ℝ)) := by
  rw [singleLevelOverflow_def, Nat.cast_sum]; simp_rw [posPart_sub_natCast]

@[simp]
theorem singleLevelOverflow_zero_keys {Ω : Type*} {n : ℕ} (s : ℕ)
    (h : Fin 0 → Ω → Fin n) (ω : Ω) :
    singleLevelOverflow s h ω = 0 := by
  simp [singleLevelOverflow_def, bucketOccupancy_def]

/-- Total unused slot count $W(\omega) = \sum_{b=1}^{n} (s - X_b(\omega))_+$ across $n$ buckets of
capacity $s$. -/
def singleLevelUnusedSlots {Ω : Type*} {q n : ℕ} (s : ℕ) (h : Fin q → Ω → Fin n) (ω : Ω) : ℕ :=
  ∑ b : Fin n, (s - bucketOccupancy h b ω)

theorem singleLevelUnusedSlots_def {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    singleLevelUnusedSlots s h ω = ∑ b : Fin n, (s - bucketOccupancy h b ω) := (rfl)

/-- Real-cast unused slot count written as the sum of positive parts $\sum_b (s - X_b)_+$. -/
theorem cast_singleLevelUnusedSlots_eq_sum_posPart {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    (singleLevelUnusedSlots s h ω : ℝ) =
      ∑ b : Fin n, posPart ((s : ℝ) - (bucketOccupancy h b ω : ℝ)) := by
  rw [singleLevelUnusedSlots_def, Nat.cast_sum]; simp_rw [posPart_sub_natCast]

/-- Pointwise factoring of `bucketOccupancy` through the canonical placement space. -/
theorem bucketOccupancy_eq_canonical {Ω : Type*} {q n : ℕ}
    (h : Fin q → Ω → Fin n) (b : Fin n) (ω : Ω) :
    bucketOccupancy h b ω =
      bucketOccupancy (fun (j : Fin q) (y : CanonicalSingleLevelSpace q n) ↦ y j) b
        (fun j ↦ h j ω) := by
  rw [bucketOccupancy_def, bucketOccupancy_def]

/-- Pointwise factoring of `singleLevelOverflow` through the canonical placement space. -/
theorem singleLevelOverflow_eq_canonical {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    singleLevelOverflow s h ω =
      singleLevelOverflow s (fun (j : Fin q) (y : CanonicalSingleLevelSpace q n) ↦ y j)
        (fun j ↦ h j ω) := by
  simp_rw [singleLevelOverflow_def, bucketOccupancy_eq_canonical]

/-- Pointwise factoring of `singleLevelUnusedSlots` through the canonical placement space. -/
theorem singleLevelUnusedSlots_eq_canonical {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    singleLevelUnusedSlots s h ω =
      singleLevelUnusedSlots s (fun (j : Fin q) (y : CanonicalSingleLevelSpace q n) ↦ y j)
        (fun j ↦ h j ω) := by
  simp_rw [singleLevelUnusedSlots_def, bucketOccupancy_eq_canonical]

section MeasurabilityAndCascadeBridge

variable {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ} {h : Fin q → Ω → Fin n} {P : Measure Ω}

/-- Measurability of `singleLevelOverflow` when each key's bucket assignment is measurable. -/
theorem measurable_singleLevelOverflow (s : ℕ) (hm : ∀ j : Fin q, Measurable (h j)) :
    Measurable (singleLevelOverflow s h) := by
  have heq : singleLevelOverflow s h =
      (fun x : CanonicalSingleLevelSpace q n ↦ singleLevelOverflow s (fun j y ↦ y j) x) ∘
        (fun ω j ↦ h j ω) := funext (singleLevelOverflow_eq_canonical s h)
  rw [heq]
  exact Measurable.of_discrete.comp (Measurable.of_eval hm)

/-- Almost-everywhere measurability of `singleLevelOverflow`. -/
theorem aemeasurable_singleLevelOverflow (s : ℕ) (hm : ∀ j : Fin q, AEMeasurable (h j) P) :
    AEMeasurable (singleLevelOverflow s h) P := by
  have heq : singleLevelOverflow s h =
      (fun x : CanonicalSingleLevelSpace q n ↦ singleLevelOverflow s (fun j y ↦ y j) x) ∘
        (fun ω j ↦ h j ω) := funext (singleLevelOverflow_eq_canonical s h)
  rw [heq]
  exact Measurable.of_discrete.comp_aemeasurable (.of_eval hm)

/-- Measurability of `singleLevelUnusedSlots` when each key's bucket assignment is measurable. -/
theorem measurable_singleLevelUnusedSlots (s : ℕ) (hm : ∀ j : Fin q, Measurable (h j)) :
    Measurable (singleLevelUnusedSlots s h) := by
  have heq : singleLevelUnusedSlots s h =
      (fun x : CanonicalSingleLevelSpace q n ↦ singleLevelUnusedSlots s (fun j y ↦ y j) x) ∘
        (fun ω j ↦ h j ω) := funext (singleLevelUnusedSlots_eq_canonical s h)
  rw [heq]
  exact Measurable.of_discrete.comp (Measurable.of_eval hm)

/-- Almost-everywhere measurability of `singleLevelUnusedSlots`. -/
theorem aemeasurable_singleLevelUnusedSlots (s : ℕ) (hm : ∀ j : Fin q, AEMeasurable (h j) P) :
    AEMeasurable (singleLevelUnusedSlots s h) P := by
  have heq : singleLevelUnusedSlots s h =
      (fun x : CanonicalSingleLevelSpace q n ↦ singleLevelUnusedSlots s (fun j y ↦ y j) x) ∘
        (fun ω j ↦ h j ω) := funext (singleLevelUnusedSlots_eq_canonical s h)
  rw [heq]
  exact Measurable.of_discrete.comp_aemeasurable (.of_eval hm)

end MeasurabilityAndCascadeBridge

/-- For any incoming subset $S \subseteq \mathrm{Fin}\,q$ enumerated by $e : \mathrm{Fin}\,|S|
\simeq S$, the number of keys cascading out of a single level equals `singleLevelOverflow` of the
restricted hash family. -/
theorem card_stepCascadedKeys_eq_singleLevelOverflow {q : ℕ} (s m : ℕ) (S : Finset (Fin q))
    (e : Fin S.card ≃ S) (x : Fin q → Fin m) :
    (stepCascadedKeys s m S x).card =
      singleLevelOverflow s (fun (j : Fin S.card) (y : Fin q → Fin m) ↦ y (e j).1) x := by
  rw [card_stepCascadedKeys, singleLevelOverflow_def]
  simp_rw [card_filter_eq_bucketOccupancy_restrict S e x]

/-- At level $i$ of a multilevel cascade, `levelOverflow` coincides with `singleLevelOverflow`
of the level-$i$ hash family restricted to any enumeration of `cascadeIncoming`. -/
theorem levelOverflow_eq_singleLevelOverflow_restrict {Ω : Type*} {q L : ℕ} (s : ℕ)
    (n : Fin L → ℕ) (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (ω : Ω) (i : Fin L)
    (e : Fin (cascadeIncoming s n h ω i.1).card ≃ cascadeIncoming s n h ω i.1) :
    levelOverflow s n h ω i =
      singleLevelOverflow s (fun j ω' ↦ h i (e j).1 ω') ω := by
  rw [levelOverflow_eq_card_cascadeIncoming_succ, cascadeIncoming_succ_fin,
    card_stepCascadedKeys_eq_singleLevelOverflow s (n i) _ e (fun k ↦ h i k ω)]
  simp_rw [singleLevelOverflow_def, bucketOccupancy_def]

/-! ### 2. Truncated Binomial Mean Identity -/

/-- **Truncated binomial mean**: for $X \sim \mathrm{Bin}(q, 1/n)$ with $q \ge 1$ and $n \ge 1$,
$\mathbb{E}[X\,\mathbf{1}\{X \ge s + 1\}] = (q/n)\,\mathbb{P}[\mathrm{Bin}(q - 1, 1/n) \ge s]$. -/
theorem integral_mul_ite_ge_binomial {s q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    ∫ m : ℕ, (m : ℝ) * (if s + 1 ≤ m then 1 else 0) ∂Bin(q, invProb n) =
      ((q : ℝ) / (n : ℝ)) * binomOccupancyTail s (q - 1) n := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hfun : (fun m : ℕ ↦ (m : ℝ) * (if s + 1 ≤ m then (1 : ℝ) else 0)) =
      fun m : ℕ ↦ (m : ℝ) * (if (s : ℝ) < (m : ℝ) then 1 else 0) := by
    ext m
    have hiff : s + 1 ≤ m ↔ (s : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_le_iff
    simp [hiff]
  have hset : {k : ℕ | (s : ℝ) < 1 + (k : ℝ)} = {k : ℕ | s ≤ k} := by
    ext k
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    exact_mod_cast Nat.lt_succ_iff
  rw [hfun, ProbabilityTheory.integral_mul_indicator_gt_binomial q' (invProb n) (s : ℝ),
    coe_invProb hn, hset, ← binomOccupancyTail_def, div_eq_mul_inv]

/-- **Truncated bucket occupancy mean**: under independent uniform placement of $q \ge 1$ keys into
$n$ buckets, for each bucket $b$ and slot capacity $s$,
$\mathbb{E}[X_b\,\mathbf{1}\{X_b \ge s + 1\}] =
(q/n)\,\mathbb{P}[\mathrm{Bin}(q - 1, 1/n) \ge s]$. -/
theorem integral_bucketOccupancy_mul_ite_ge {Ω : Type*} [MeasurableSpace Ω] {s q n : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P) (hq : 1 ≤ q)
    (b : Fin n) :
    ∫ ω, (bucketOccupancy h b ω : ℝ) * (if s + 1 ≤ bucketOccupancy h b ω then 1 else 0) ∂P =
      ((q : ℝ) / (n : ℝ)) * binomOccupancyTail s (q - 1) n := by
  have hlaw := hasLaw_bucketOccupancy_binomial hh b
  let g : ℕ → ℝ := fun m ↦ (m : ℝ) * (if s + 1 ≤ m then 1 else 0)
  have hmap : ∫ ω, g (bucketOccupancy h b ω) ∂P = ∫ m, g m ∂Bin(q, invProb n) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  exact hmap.trans (integral_mul_ite_ge_binomial hq hh.one_le)

/-! ### 3. Exact Mean Overflow Formula and Large-Table Polynomial Decay -/

/-- Exact expected overflow of $q$ keys placed uniformly into $n$ buckets of capacity $s$:
$0$ for $q = 0$, and $q\,\mathbb{P}[\mathrm{Bin}(q - 1, 1/n) \ge s] -
s\,n\,\mathbb{P}[\mathrm{Bin}(q, 1/n) \ge s + 1]$ for $q \ge 1$. -/
def expectedOverflow (s q n : ℕ) : ℝ :=
  if q = 0 then 0
  else
    (q : ℝ) * binomOccupancyTail s (q - 1) n -
      (s : ℝ) * (n : ℝ) * binomOccupancyTail (s + 1) q n

theorem expectedOverflow_def (s q n : ℕ) :
    expectedOverflow s q n =
      if q = 0 then 0
      else
        (q : ℝ) * binomOccupancyTail s (q - 1) n -
          (s : ℝ) * (n : ℝ) * binomOccupancyTail (s + 1) q n := (rfl)

@[simp]
theorem expectedOverflow_zero (s n : ℕ) : expectedOverflow s 0 n = 0 := by
  simp [expectedOverflow_def]

/-- Closed-form expression for `expectedOverflow` when $q \ge 1$. -/
theorem expectedOverflow_of_one_le {s q n : ℕ} (hq : 1 ≤ q) :
    expectedOverflow s q n =
      (q : ℝ) * binomOccupancyTail s (q - 1) n -
        (s : ℝ) * (n : ℝ) * binomOccupancyTail (s + 1) q n := by
  simp [expectedOverflow_def, Nat.ne_of_gt hq]

private lemma posPart_sub_natCast_eq_ite (s m : ℕ) :
    posPart ((m : ℝ) - (s : ℝ)) =
      (m : ℝ) * (if s + 1 ≤ m then 1 else 0) - (s : ℝ) * (if s + 1 ≤ m then 1 else 0) := by
  rw [posPart_sub_natCast]
  by_cases hm : s + 1 ≤ m
  · simp [hm, Nat.cast_sub (by omega : s ≤ m)]
  · simp [hm, Nat.sub_eq_zero_of_le (by omega : m ≤ s)]

/-- **Per-bucket expected overflow decomposition**: for $X \sim \mathrm{Bin}(q, 1/n)$ with
$q \ge 1$ and $n \ge 1$,
$\mathbb{E}[(X - s)_+] = (q/n)\,\mathbb{P}[\mathrm{Bin}(q - 1, 1/n) \ge s] -
s\,\mathbb{P}[\mathrm{Bin}(q, 1/n) \ge s + 1]$. -/
theorem integral_posPart_sub_binomial {s q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    ∫ m : ℕ, posPart ((m : ℝ) - (s : ℝ)) ∂Bin(q, invProb n) =
      ((q : ℝ) / (n : ℝ)) * binomOccupancyTail s (q - 1) n -
        (s : ℝ) * binomOccupancyTail (s + 1) q n := by
  simp_rw [posPart_sub_natCast_eq_ite s]
  rw [integral_sub (integrable_binomial _) (integrable_binomial _),
    integral_mul_ite_ge_binomial hq hn, integral_const_mul]
  congr 2
  have hind : (fun m : ℕ ↦ if s + 1 ≤ m then (1 : ℝ) else 0) =
      ({m : ℕ | s + 1 ≤ m} : Set ℕ).indicator 1 := by
    ext m; simp [Set.indicator]
  rw [hind, integral_indicator_one MeasurableSet.of_discrete, binomOccupancyTail_def]

/-- **Exact mean single-level overflow** ($q \ge 1$): under independent uniform placement of
$q \ge 1$ keys into $n$ buckets of capacity $s$,
$\mathbb{E}[O] = q\,\mathbb{P}[\mathrm{Bin}(q - 1, 1/n) \ge s] -
s\,n\,\mathbb{P}[\mathrm{Bin}(q, 1/n) \ge s + 1]$. -/
theorem integral_singleLevelOverflow_of_one_le {Ω : Type*} [MeasurableSpace Ω] {s q n : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P) (hq : 1 ≤ q) :
    ∫ ω, (singleLevelOverflow s h ω : ℝ) ∂P =
      (q : ℝ) * binomOccupancyTail s (q - 1) n -
        (s : ℝ) * (n : ℝ) * binomOccupancyTail (s + 1) q n := by
  have hb_int (b : Fin n) :
      Integrable (fun ω ↦ posPart ((bucketOccupancy h b ω : ℝ) - (s : ℝ))) P := by
    have hlaw := hasLaw_bucketOccupancy_binomial hh b
    let g : ℕ → ℝ := fun m ↦ posPart ((m : ℝ) - (s : ℝ))
    have hg : Integrable g (P.map (bucketOccupancy h b)) := hlaw.map_eq ▸ integrable_binomial g
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      hlaw.aemeasurable).mp hg
  have hb_eq (b : Fin n) :
      ∫ ω, posPart ((bucketOccupancy h b ω : ℝ) - (s : ℝ)) ∂P =
        ((q : ℝ) / (n : ℝ)) * binomOccupancyTail s (q - 1) n -
          (s : ℝ) * binomOccupancyTail (s + 1) q n := by
    have hlaw := hasLaw_bucketOccupancy_binomial hh b
    let g : ℕ → ℝ := fun m ↦ posPart ((m : ℝ) - (s : ℝ))
    have hmap : ∫ ω, g (bucketOccupancy h b ω) ∂P = ∫ m, g m ∂Bin(q, invProb n) := by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    exact hmap.trans (integral_posPart_sub_binomial hq hh.one_le)
  simp_rw [cast_singleLevelOverflow_eq_sum_posPart]
  rw [integral_finsetSum Finset.univ (fun b _ ↦ hb_int b)]
  simp_rw [hb_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hh.one_le)
  field_simp [hn0]

/-- **Exact mean single-level overflow** for all $q, s \in \mathbb{N}$: under any uniform hash
family into $n$ buckets, $\mathbb{E}[O] = \mathrm{expectedOverflow}(s, q, n)$. -/
theorem integral_singleLevelOverflow_eq {Ω : Type*} [MeasurableSpace Ω] {s q n : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P) :
    ∫ ω, (singleLevelOverflow s h ω : ℝ) ∂P = expectedOverflow s q n := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [expectedOverflow_of_one_le hq]
    exact integral_singleLevelOverflow_of_one_le hh hq

/-- Nonnegativity of `expectedOverflow s q n` for $n \ge 1$. -/
theorem expectedOverflow_nonneg {s q n : ℕ} (hn : 1 ≤ n) : 0 ≤ expectedOverflow s q n := by
  rw [← integral_singleLevelOverflow_eq (isUniformHashFamily_canonical q hn)]
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Binomial upper-tail bound via factorial moments: for $n \ge 1$ and all $s, m \in \mathbb{N}$,
$\mathbb{P}[\mathrm{Bin}(m, 1/n) \ge s] \le \binom{m}{s} n^{-s}$. -/
theorem binomOccupancyTail_le_choose_mul_inv_pow {s m n : ℕ} (hn : 1 ≤ n) :
    binomOccupancyTail s m n ≤ (m.choose s : ℝ) * ((n : ℝ) ^ s)⁻¹ := by
  by_cases hsm : s ≤ m
  · rw [← integral_choose_binomial_eq hn hsm, binomOccupancyTail_def,
      ← integral_indicator_one MeasurableSet.of_discrete]
    refine integral_mono (integrable_binomial _) (integrable_binomial _) fun k ↦ ?_
    by_cases hk : s ≤ k
    · rw [Set.indicator_of_mem hk, Pi.one_apply]
      exact_mod_cast Nat.choose_pos hk
    · rw [Set.indicator_of_notMem hk]
      exact Nat.cast_nonneg _
  · rw [binomOccupancyTail_eq_zero_of_gt (Nat.lt_of_not_ge hsm),
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsm)]
    simp

/-- Polynomial upper bound on expected overflow for $n \ge 1$:
$\mathrm{expectedOverflow}(s, q, n) \le q \binom{q - 1}{s} n^{-s}$. -/
theorem expectedOverflow_le_mul_choose_inv_pow {s q n : ℕ} (hn : 1 ≤ n) :
    expectedOverflow s q n ≤ (q : ℝ) * ((q - 1).choose s : ℝ) * ((n : ℝ) ^ s)⁻¹ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [expectedOverflow_of_one_le hq]
    have hsub : (0 : ℝ) ≤ (s : ℝ) * (n : ℝ) * binomOccupancyTail (s + 1) q n :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (binomOccupancyTail_nonneg _ _ _)
    have htail := mul_le_mul_of_nonneg_left
      (binomOccupancyTail_le_choose_mul_inv_pow (s := s) (m := q - 1) hn) (Nat.cast_nonneg q)
    linarith

/-- For every positive slot capacity $s \ge 1$ and fixed key count $q$, the expected single-level
overflow vanishes as the number of buckets $n \to \infty$. -/
theorem tendsto_expectedOverflow_atTop {s : ℕ} (hs : 1 ≤ s) (q : ℕ) :
    Tendsto (fun n : ℕ ↦ expectedOverflow s q n) atTop (𝓝 0) := by
  let C : ℝ := (q : ℝ) * ((q - 1).choose s : ℝ)
  have hinv : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ s)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by omega : s ≠ 0)).comp tendsto_natCast_atTop_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ expectedOverflow_nonneg hn⟩)
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ expectedOverflow_le_mul_choose_inv_pow hn⟩)

/-! ### 4. Deterministic Overflow Cap and Stochastic Monotonicity in Key Count -/

private lemma sum_sub_const_le_sum_sub {ι : Type*} (S : Finset ι) (f : ι → ℕ) (s : ℕ) :
    ∑ b ∈ S, (f b - s) ≤ (∑ b ∈ S, f b) - s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T haT ih =>
    rw [Finset.sum_insert haT, Finset.sum_insert haT]
    omega

/-- **Deterministic single-level overflow cap**: for any placement of $q$ keys into $n$ buckets of
capacity $s$, the total overflow never exceeds $q - s$. -/
theorem singleLevelOverflow_le_sub {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    singleLevelOverflow s h ω ≤ q - s := by
  rw [singleLevelOverflow_def]
  exact (sum_sub_const_le_sum_sub Finset.univ (fun b ↦ bucketOccupancy h b ω) s).trans_eq
    (by rw [sum_bucketOccupancy_eq])

/-- Real-cast deterministic overflow cap: $(O(\omega) : \mathbb{R}) \le (q - s)_+$. -/
theorem cast_singleLevelOverflow_le_posPart_sub {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    (singleLevelOverflow s h ω : ℝ) ≤ posPart ((q : ℝ) - (s : ℝ)) := by
  rw [posPart_sub_natCast]
  exact_mod_cast singleLevelOverflow_le_sub s h ω

/-- Expected single-level overflow is bounded above by the deterministic cap $(q - s)_+$ ($n \ge
1$). -/
theorem expectedOverflow_le_posPart_sub {s q n : ℕ} (hn : 1 ≤ n) :
    expectedOverflow s q n ≤ posPart ((q : ℝ) - (s : ℝ)) := by
  have hhc := isUniformHashFamily_canonical q hn
  let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure q n) := hhc.isProbabilityMeasure
  rw [← integral_singleLevelOverflow_eq hhc]
  exact (integral_mono Integrable.of_finite (integrable_const _) fun x ↦
    cast_singleLevelOverflow_le_posPart_sub s _ x).trans_eq (by simp)

/-- **Single-bucket deterministic overflow**: when $n = 1$, all $q$ keys land in the sole bucket, so
the overflow equals $q - s$ pathwise. -/
theorem singleLevelOverflow_one_bucket {Ω : Type*} {q : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin 1) (ω : Ω) :
    singleLevelOverflow s h ω = q - s := by
  have hsum := sum_bucketOccupancy_eq h ω
  rw [Fin.sum_univ_one] at hsum
  rw [singleLevelOverflow_def, Fin.sum_univ_one, hsum]

/-- Real-cast single-bucket deterministic overflow identity: for $n = 1$,
$(O(\omega) : \mathbb{R}) = (q - s)_+$. -/
theorem cast_singleLevelOverflow_one_bucket {Ω : Type*} {q : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin 1) (ω : Ω) :
    (singleLevelOverflow s h ω : ℝ) = posPart ((q : ℝ) - (s : ℝ)) := by
  rw [singleLevelOverflow_one_bucket, posPart_sub_natCast]

/-- For a single bucket ($n = 1$), `expectedOverflow s q 1` equals $(q - s)_+$. -/
@[simp]
theorem expectedOverflow_one_bucket (s q : ℕ) :
    expectedOverflow s q 1 = posPart ((q : ℝ) - (s : ℝ)) := by
  have hhc := isUniformHashFamily_canonical q (le_refl 1)
  let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure q 1) := hhc.isProbabilityMeasure
  rw [← integral_singleLevelOverflow_eq hhc]
  simp_rw [cast_singleLevelOverflow_one_bucket]
  simp

/-- Pointwise monotonicity of canonical overflow under injective key reindexing: adding keys can
only increase each bucket occupancy and hence total overflow. -/
theorem singleLevelOverflow_comp_injective_le {q' q n : ℕ} (s : ℕ) {f : Fin q' → Fin q}
    (hf : Function.Injective f) (x : CanonicalSingleLevelSpace q n) :
    singleLevelOverflow s (fun j (y : CanonicalSingleLevelSpace q n) ↦ y (f j)) x ≤
      singleLevelOverflow s (fun j (y : CanonicalSingleLevelSpace q n) ↦ y j) x := by
  rw [singleLevelOverflow_def, singleLevelOverflow_def]
  refine Finset.sum_le_sum fun b _ ↦ Nat.sub_le_sub_right ?_ s
  rw [bucketOccupancy_def, bucketOccupancy_def, ← Finset.card_map ⟨f, hf⟩]
  refine Finset.card_le_card fun k hk ↦ ?_
  rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

private lemma measureReal_singleLevelOverflow_pred_eq_canonical {Ω : Type*} [MeasurableSpace Ω]
    {q n : ℕ} {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P)
    (s : ℕ) (p : ℕ → Prop) :
    P.real {ω | p (singleLevelOverflow s h ω)} =
      (canonicalSingleLevelMeasure q n).real
        {x | p (singleLevelOverflow s (fun j y ↦ y j) x)} := by
  simp_rw [singleLevelOverflow_eq_canonical s h]
  exact hh.hasLaw_canonical.measureReal_eq
    (p := fun x ↦ p (singleLevelOverflow s (fun j y ↦ y j) x)) MeasurableSet.of_discrete

/-- **Stochastic monotonicity of single-level overflow in the key count** (strict tail): if
$q' \le q$, then for any uniform hash families placing $q'$ and $q$ keys into $n$ buckets of
capacity $s$ and every threshold $t \in \mathbb{R}$,
$\mathbb{P}'[O^{(q', n)} > t] \le \mathbb{P}[O^{(q, n)} > t]$. -/
theorem measureReal_gt_singleLevelOverflow_le_of_le {Ω' Ω : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace Ω] {q' q n : ℕ} (s : ℕ)
    {h' : Fin q' → Ω' → Fin n} {P' : Measure Ω'}
    {h : Fin q → Ω → Fin n} {P : Measure Ω}
    (hh' : IsUniformHashFamily h' P') (hh : IsUniformHashFamily h P)
    (hq : q' ≤ q) (t : ℝ) :
    P'.real {ω' | t < (singleLevelOverflow s h' ω' : ℝ)} ≤
      P.real {ω | t < (singleLevelOverflow s h ω : ℝ)} := by
  let hpref : Fin q' → CanonicalSingleLevelSpace q n → Fin n := fun j x ↦ x (Fin.castLE hq j)
  have hhc_pref : IsUniformHashFamily hpref (canonicalSingleLevelMeasure q n) :=
    (isUniformHashFamily_canonical q hh.one_le).comp_injective (Fin.castLE_injective hq)
  let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure q n) := hhc_pref.isProbabilityMeasure
  rw [measureReal_singleLevelOverflow_pred_eq_canonical hh' s (fun m ↦ t < (m : ℝ)),
    ← measureReal_singleLevelOverflow_pred_eq_canonical hhc_pref s (fun m ↦ t < (m : ℝ)),
    measureReal_singleLevelOverflow_pred_eq_canonical hh s (fun m ↦ t < (m : ℝ))]
  refine measureReal_mono (Set.ofPred_subset_ofPred.mpr fun x hx ↦ lt_of_lt_of_le hx ?_)
  exact_mod_cast singleLevelOverflow_comp_injective_le s (Fin.castLE_injective hq) x

/-- Non-strict upper-tail stochastic monotonicity of single-level overflow in the key count
($q' \le q$): $\mathbb{P}'[O^{(q', n)} \ge t] \le \mathbb{P}[O^{(q, n)} \ge t]$. -/
theorem measureReal_ge_singleLevelOverflow_le_of_le {Ω' Ω : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace Ω] {q' q n : ℕ} (s : ℕ)
    {h' : Fin q' → Ω' → Fin n} {P' : Measure Ω'}
    {h : Fin q → Ω → Fin n} {P : Measure Ω}
    (hh' : IsUniformHashFamily h' P') (hh : IsUniformHashFamily h P)
    (hq : q' ≤ q) (t : ℝ) :
    P'.real {ω' | t ≤ (singleLevelOverflow s h' ω' : ℝ)} ≤
      P.real {ω | t ≤ (singleLevelOverflow s h ω : ℝ)} := by
  let hpref : Fin q' → CanonicalSingleLevelSpace q n → Fin n := fun j x ↦ x (Fin.castLE hq j)
  have hhc_pref : IsUniformHashFamily hpref (canonicalSingleLevelMeasure q n) :=
    (isUniformHashFamily_canonical q hh.one_le).comp_injective (Fin.castLE_injective hq)
  let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure q n) := hhc_pref.isProbabilityMeasure
  rw [measureReal_singleLevelOverflow_pred_eq_canonical hh' s (fun m ↦ t ≤ (m : ℝ)),
    ← measureReal_singleLevelOverflow_pred_eq_canonical hhc_pref s (fun m ↦ t ≤ (m : ℝ)),
    measureReal_singleLevelOverflow_pred_eq_canonical hh s (fun m ↦ t ≤ (m : ℝ))]
  refine measureReal_mono (Set.ofPred_subset_ofPred.mpr fun x hx ↦ hx.trans ?_)
  exact_mod_cast singleLevelOverflow_comp_injective_le s (Fin.castLE_injective hq) x

/-! ### 5. Bounded-Differences Property and McDiarmid Concentration -/

private lemma singleLevelOverflow_le_succ_of_eq_off {q n : ℕ} (s : ℕ) (i : Fin q)
    (x x' : CanonicalSingleLevelSpace q n) (hxx' : ∀ j : Fin q, j ≠ i → x j = x' j) :
    singleLevelOverflow s (fun j y ↦ y j) x ≤ singleLevelOverflow s (fun j y ↦ y j) x' + 1 := by
  classical
  let hc : Fin q → CanonicalSingleLevelSpace q n → Fin n := fun j y ↦ y j
  change singleLevelOverflow s hc x ≤ singleLevelOverflow s hc x' + 1
  have hother : ∀ b : Fin n, b ≠ x i →
      bucketOccupancy hc b x - s ≤ bucketOccupancy hc b x' - s := fun b hb ↦ by
    refine Nat.sub_le_sub_right ?_ s
    rw [bucketOccupancy_def, bucketOccupancy_def]
    refine Finset.card_le_card fun j hj ↦ ?_
    have hjx : x j = b := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i := fun h ↦ hb (h ▸ hjx).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hxx' j hji).symm.trans hjx⟩
  have hxi : bucketOccupancy hc (x i) x - s ≤ (bucketOccupancy hc (x i) x' - s) + 1 := by
    have hcard : bucketOccupancy hc (x i) x ≤ bucketOccupancy hc (x i) x' + 1 := by
      rw [bucketOccupancy_def, bucketOccupancy_def]
      refine (Finset.card_le_card (t := insert i (Finset.univ.filter fun j ↦ x' j = x i)) ?_).trans
        (Finset.card_insert_le _ _)
      intro j hj
      by_cases hji : j = i
      · exact Finset.mem_insert.mpr (Or.inl hji)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, (hxx' j hji).symm.trans (Finset.mem_filter.mp hj).2⟩))
    omega
  rw [singleLevelOverflow_def, singleLevelOverflow_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (x i)),
    ← Finset.add_sum_erase Finset.univ (fun b ↦ bucketOccupancy hc b x' - s)
      (Finset.mem_univ (x i))]
  have herase : ∑ b ∈ Finset.univ.erase (x i), (bucketOccupancy hc b x - s) ≤
      ∑ b ∈ Finset.univ.erase (x i), (bucketOccupancy hc b x' - s) :=
    Finset.sum_le_sum fun b hb ↦ hother b (Finset.ne_of_mem_erase hb)
  omega

/-- **Unit bounded-differences property of single-level overflow**: changing the bucket choice of a
single key moves at most one key between two buckets and alters total overflow by at most $1$. -/
theorem hasBoundedDifferences_singleLevelOverflow (s q n : ℕ) :
    HasBoundedDifferences
      (fun x : CanonicalSingleLevelSpace q n ↦
        (singleLevelOverflow s (fun j y ↦ y j) x : ℝ))
      (fun _ : Fin q ↦ (1 : ℝ)) := by
  rw [hasBoundedDifferences_iff]
  intro i x x' hxx'
  have h1 : (singleLevelOverflow s (fun j y ↦ y j) x : ℝ) ≤
      (singleLevelOverflow s (fun j y ↦ y j) x' : ℝ) + 1 := by
    exact_mod_cast singleLevelOverflow_le_succ_of_eq_off s i x x' hxx'
  have h2 : (singleLevelOverflow s (fun j y ↦ y j) x' : ℝ) ≤
      (singleLevelOverflow s (fun j y ↦ y j) x : ℝ) + 1 := by
    exact_mod_cast singleLevelOverflow_le_succ_of_eq_off s i x' x fun j hj ↦ (hxx' j hj).symm
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **McDiarmid upper-tail concentration for single-level overflow**: under independent uniform
placement of $q \ge 1$ keys into $n$ buckets of capacity $s$, for every $t \ge 0$,
$\mathbb{P}[O \ge \mathbb{E}[O] + t] \le \exp(-2 t^2 / q)$. -/
theorem measureReal_singleLevelOverflow_ge_integral_add_le {Ω : Type*} [MeasurableSpace Ω]
    {s q n : ℕ} {h : Fin q → Ω → Fin n} {P : Measure Ω}
    (hh : IsUniformHashFamily h P) (hq : 1 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∫ ω', (singleLevelOverflow s h ω' : ℝ) ∂P + t ≤ (singleLevelOverflow s h ω : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / (q : ℝ)) := by
  let _ : NeZero n := hh.neZero
  let μ : Fin q → Measure (Fin n) := fun _ ↦ categoricalMeasure (uniformSimplex n)
  let f : CanonicalSingleLevelSpace q n → ℝ :=
    fun x ↦ (singleLevelOverflow s (fun j y ↦ y j) x : ℝ)
  have hpi : canonicalSingleLevelMeasure q n = Measure.pi μ :=
    canonicalSingleLevelMeasure_of_neZero q n
  have hI : ∫ ω', (singleLevelOverflow s h ω' : ℝ) ∂P = ∫ y, f y ∂Measure.pi μ := by
    rw [← hpi, integral_singleLevelOverflow_eq hh,
      integral_singleLevelOverflow_eq (isUniformHashFamily_canonical q hh.one_le)]
  have hprob : P.real {ω | ∫ ω', (singleLevelOverflow s h ω' : ℝ) ∂P + t ≤
      (singleLevelOverflow s h ω : ℝ)} =
      (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} := by
    rw [hI, measureReal_singleLevelOverflow_pred_eq_canonical hh s
      (fun m ↦ (∫ y, f y ∂Measure.pi μ) + t ≤ (m : ℝ)), hpi]
    congr 1; ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ by dsimp [f] at hx ⊢; linarith, fun hx ↦ by dsimp [f] at hx ⊢; linarith⟩
  have _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [hprob]
  refine ((hasBoundedDifferences_singleLevelOverflow s q n).measureReal_sub_integral_ge_le μ
    Measurable.of_discrete ht).trans_eq ?_
  simp

/-- Closed-form expectation variant of McDiarmid's upper-tail bound for single-level overflow
($q \ge 1$, $t \ge 0$). -/
theorem measureReal_singleLevelOverflow_ge_expectedOverflow_add_le {Ω : Type*} [MeasurableSpace Ω]
    {s q n : ℕ} {h : Fin q → Ω → Fin n} {P : Measure Ω}
    (hh : IsUniformHashFamily h P) (hq : 1 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | expectedOverflow s q n + t ≤ (singleLevelOverflow s h ω : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / (q : ℝ)) := by
  rw [← integral_singleLevelOverflow_eq hh]
  exact measureReal_singleLevelOverflow_ge_integral_add_le hh hq ht

end Papers.arxiv_2609_39233

end
